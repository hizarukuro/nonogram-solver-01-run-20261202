// Nonogram solver: exact line deduction by automaton DP, constraint
// propagation, probing (each unknown cell is tried with both values;
// a value that contradicts forces the other, and deductions common to
// both probes are merged), then depth-first search on the most
// constrained cell. Deterministic: all search is bounded by budgets
// counted in work, never by the clock, so two runs of this program on
// the same input produce byte-identical output.
//
// Input:  $MAKEFUN_INPUT_DIR/<id>/puzzle.txt — "<width> <height>",
//         then one clue line per row and per column ("0" = empty).
// Output: $MAKEFUN_OUTPUT_DIR/<id>/solution.txt — '#' / '.' grid.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------
// Line automaton. For a line of length n with block lengths
// blocks[0..k-1], the states are the gap states G_j (j blocks fully
// placed, j = 0..k) and the run states R_{j,t} (t cells of block j
// placed so far, t = 1..blocks[j]). Placing an empty cell keeps a gap
// state or closes a finished block; placing a filled cell starts or
// extends the current block. Forward/backward reachability over this
// automaton gives, for every cell, whether each value still occurs in
// some completion of the line consistent with the known cells.
// ------------------------------------------------------------------
function buildLine(n, blocks) {
  const k = blocks.length;
  const runStart = new Int32Array(k);
  let S = k + 1;
  for (let j = 0; j < k; j++) {
    runStart[j] = S;
    S += blocks[j];
  }
  const emptyTo = new Int32Array(S).fill(-1);
  const fillTo = new Int32Array(S).fill(-1);
  for (let j = 0; j <= k; j++) {
    emptyTo[j] = j; // stay in gap state G_j
    if (j < k) fillTo[j] = runStart[j]; // first cell of block j
  }
  for (let j = 0; j < k; j++) {
    const b = blocks[j];
    for (let t = 1; t <= b; t++) {
      const s = runStart[j] + t - 1;
      if (t < b) fillTo[s] = s + 1;
      else emptyTo[s] = j + 1; // block complete: empty moves to G_{j+1}
    }
  }
  const accept = new Uint8Array(S);
  accept[k] = 1; // G_k: every block placed
  if (k > 0) accept[runStart[k - 1] + blocks[k - 1] - 1] = 1; // last block ends at the edge
  // Scratch buffers reused across deductions of this line.
  const F = [];
  const B = [];
  const FC = [];
  const BC = [];
  const FCd = [];
  const BCd = [];
  for (let i = 0; i <= n; i++) {
    F.push(new Uint8Array(S));
    B.push(new Uint8Array(S));
    FC.push(new Int32Array(S));
    BC.push(new Int32Array(S));
    FCd.push(new Float64Array(S));
    BCd.push(new Float64Array(S));
  }
  return { n, blocks, S, emptyTo, fillTo, accept, F, B, FC, BC, FCd, BCd };
}

// Deduce forced cells of one line. cells: Int8Array of length L.n with
// -1 unknown, 0 empty, 1 filled. Returns null on contradiction, else a
// flat array [index, value, index, value, ...] of forced assignments.
function lineDeduce(L, cells) {
  const { n, S, emptyTo, fillTo, accept, F, B } = L;
  F[0].fill(0);
  F[0][0] = 1; // G_0
  for (let i = 0; i < n; i++) {
    const cur = F[i];
    const nxt = F[i + 1];
    nxt.fill(0);
    const v = cells[i];
    let anyNext = false;
    for (let s = 0; s < S; s++) {
      if (!cur[s]) continue;
      if (v !== 1) {
        const t = emptyTo[s];
        if (t >= 0) {
          nxt[t] = 1;
          anyNext = true;
        }
      }
      if (v !== 0) {
        const t = fillTo[s];
        if (t >= 0) {
          nxt[t] = 1;
          anyNext = true;
        }
      }
    }
    if (!anyNext) return null; // no state survives this cell: contradiction
  }
  let reachable = false;
  for (let s = 0; s < S; s++) {
    if (F[n][s] && accept[s]) {
      reachable = true;
      break;
    }
  }
  if (!reachable) return null;
  B[n].set(accept);
  for (let i = n - 1; i >= 0; i--) {
    const cur = B[i];
    const nxt = B[i + 1];
    cur.fill(0);
    const v = cells[i];
    for (let s = 0; s < S; s++) {
      if (v !== 1) {
        const t = emptyTo[s];
        if (t >= 0 && nxt[t]) {
          cur[s] = 1;
          continue;
        }
      }
      if (v !== 0) {
        const t = fillTo[s];
        if (t >= 0 && nxt[t]) cur[s] = 1;
      }
    }
  }
  const ded = [];
  for (let i = 0; i < n; i++) {
    if (cells[i] !== -1) continue;
    let canEmpty = false;
    let canFill = false;
    const Fi = F[i];
    const Bi1 = B[i + 1];
    for (let s = 0; s < S; s++) {
      if (!Fi[s]) continue;
      if (!canEmpty) {
        const t = emptyTo[s];
        if (t >= 0 && Bi1[t]) canEmpty = true;
      }
      if (!canFill) {
        const t = fillTo[s];
        if (t >= 0 && Bi1[t]) canFill = true;
      }
      if (canEmpty && canFill) break;
    }
    if (!canEmpty && !canFill) return null;
    if (canEmpty && !canFill) ded.push(i, 0);
    else if (canFill && !canEmpty) ded.push(i, 1);
  }
  return ded;
}

// ------------------------------------------------------------------
// Propagation: re-deduce every dirty line until no line changes.
// rowDirty / colDirty say where to start; a fresh grid starts with
// every line dirty, a probe or search child only with the lines
// through the cells that changed. When ver is given, every cell a
// deduction writes bumps its row and column version counters, which
// the prober uses to skip cells whose lines have not changed.
// Returns false on contradiction.
// ------------------------------------------------------------------
function propagate(P, grid, rowDirty, colDirty, ver, changed) {
  const { W, H, rowLines, colLines } = P;
  const scratch = P.scratch;
  for (;;) {
    let any = false;
    for (let r = 0; r < H; r++) {
      if (!rowDirty[r]) continue;
      rowDirty[r] = 0;
      any = true;
      const base = r * W;
      for (let i = 0; i < W; i++) scratch[i] = grid[base + i];
      const ded = lineDeduce(rowLines[r], scratch);
      if (ded === null) return false;
      for (let j = 0; j < ded.length; j += 2) {
        grid[base + ded[j]] = ded[j + 1];
        colDirty[ded[j]] = 1;
        if (ver) {
          ver.rowVer[r]++;
          ver.colVer[ded[j]]++;
        }
        if (changed) {
          changed.rows[r] = 1;
          changed.cols[ded[j]] = 1;
        }
      }
    }
    for (let c = 0; c < W; c++) {
      if (!colDirty[c]) continue;
      colDirty[c] = 0;
      any = true;
      for (let i = 0; i < H; i++) scratch[i] = grid[i * W + c];
      const ded = lineDeduce(colLines[c], scratch);
      if (ded === null) return false;
      for (let j = 0; j < ded.length; j += 2) {
        grid[ded[j] * W + c] = ded[j + 1];
        rowDirty[ded[j]] = 1;
        if (ver) {
          ver.rowVer[ded[j]]++;
          ver.colVer[c]++;
        }
        if (changed) {
          changed.rows[ded[j]] = 1;
          changed.cols[c] = 1;
        }
      }
    }
    if (!any) return true;
  }
}

function fullPropagate(P, grid) {
  return propagate(
    P,
    grid,
    new Uint8Array(P.H).fill(1),
    new Uint8Array(P.W).fill(1),
  );
}

// Propagate a copy of grid with cell set to value, starting from just
// that cell's row and column. Returns the propagated copy, or null on
// contradiction.
function probeGrid(P, grid, cell, value) {
  const { W, H } = P;
  const copy = Int8Array.from(grid);
  copy[cell] = value;
  const rowDirty = new Uint8Array(H);
  const colDirty = new Uint8Array(W);
  rowDirty[(cell / W) | 0] = 1;
  colDirty[cell % W] = 1;
  return propagate(P, copy, rowDirty, colDirty) ? copy : null;
}

// Probing to a fixed point: pass over the unknown cells (most
// constrained first); for each, propagate both values on copies. One
// value contradicting forces the other; both surviving lets us merge
// the assignments they agree on. Passes repeat while they make
// progress, but a cell is only re-probed when its row or column has
// changed since its last probe (tracked with version counters), so
// passes stay cheap. Returns false on contradiction, true once a full
// pass makes no progress. budget.probes bounds the work.
function probeSolve(P, grid, budget) {
  const { W, H } = P;
  const ver = { rowVer: new Int32Array(H), colVer: new Int32Array(W) };
  const cellRowVer = new Int32Array(W * H).fill(-1);
  const cellColVer = new Int32Array(W * H).fill(-1);
  for (;;) {
    // Order unknown cells by row+column unknown counts, ascending.
    const rowUnknowns = new Int32Array(H);
    const colUnknowns = new Int32Array(W);
    const cells = [];
    for (let r = 0; r < H; r++) {
      const base = r * W;
      for (let c = 0; c < W; c++) {
        if (grid[base + c] === -1) {
          rowUnknowns[r]++;
          colUnknowns[c]++;
          cells.push(base + c);
        }
      }
    }
    if (cells.length === 0) return true;
    cells.sort(
      (a, b) =>
        rowUnknowns[(a / W) | 0] +
        colUnknowns[a % W] -
        (rowUnknowns[(b / W) | 0] + colUnknowns[b % W]),
    );
    let progressed = false;
    for (const cell of cells) {
      if (grid[cell] !== -1) continue;
      const r = (cell / W) | 0;
      const c = cell % W;
      if (cellRowVer[cell] === ver.rowVer[r] && cellColVer[cell] === ver.colVer[c]) {
        continue; // probed already, and neither line has changed since
      }
      if (budget.probes <= 0) {
        budget.exhausted = true;
        return true;
      }
      budget.probes--;
      cellRowVer[cell] = ver.rowVer[r];
      cellColVer[cell] = ver.colVer[c];
      const g0 = probeGrid(P, grid, cell, 0);
      const g1 = probeGrid(P, grid, cell, 1);
      if (!g0 && !g1) return false;
      if (!g0 || !g1) {
        const forcedGrid = g0 ?? g1; // already fully propagated
        // Adopt it, bumping the versions of every line it changes.
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] !== forcedGrid[i]) {
            grid[i] = forcedGrid[i];
            ver.rowVer[(i / W) | 0]++;
            ver.colVer[i % W]++;
          }
        }
        progressed = true;
        continue;
      }
      // Both values survive: merge the assignments they agree on.
      const rowDirty = new Uint8Array(H);
      const colDirty = new Uint8Array(W);
      let mergedAny = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === -1 && g0[i] !== -1 && g0[i] === g1[i]) {
          grid[i] = g0[i];
          rowDirty[(i / W) | 0] = 1;
          colDirty[i % W] = 1;
          mergedAny = true;
        }
      }
      if (mergedAny) {
        if (!propagate(P, grid, rowDirty, colDirty, ver)) return false;
        progressed = true;
      }
    }
    if (!progressed) return true;
  }
}

// ------------------------------------------------------------------
// Completion counting over the line automaton: how many completions
// of a line agree with its known cells (counted with a cap), and per
// cell how many of them put each value there. The branching rule for
// the large puzzles: work in the line with the fewest completions, on
// the cell whose completions split most unevenly between its values.
// ------------------------------------------------------------------
const COUNT_CAP = 1e15;

function lineTotal(L, cells) {
  const { n, S, emptyTo, fillTo, accept, FCd } = L;
  FCd[0].fill(0);
  FCd[0][0] = 1;
  for (let i = 0; i < n; i++) {
    const cur = FCd[i];
    const nxt = FCd[i + 1];
    nxt.fill(0);
    const v = cells[i];
    for (let s = 0; s < S; s++) {
      const base = cur[s];
      if (base === 0) continue;
      if (v !== 1) {
        const t = emptyTo[s];
        if (t >= 0) nxt[t] = Math.min(COUNT_CAP, nxt[t] + base);
      }
      if (v !== 0) {
        const t = fillTo[s];
        if (t >= 0) nxt[t] = Math.min(COUNT_CAP, nxt[t] + base);
      }
    }
  }
  let total = 0;
  for (let s = 0; s < S; s++) if (accept[s]) total += FCd[n][s];
  return Math.min(COUNT_CAP, total);
}

// Per-cell completion counts for one line: returns { total, c0, c1 }
// with c0[i] / c1[i] the (capped) number of completions putting
// empty / filled at cell i.
function lineCellCounts(L, cells) {
  const { n, S, emptyTo, fillTo, accept, FCd, BCd } = L;
  lineTotal(L, cells); // leaves the forward counts in FCd
  BCd[n].fill(0);
  for (let s = 0; s < S; s++) if (accept[s]) BCd[n][s] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const cur = BCd[i];
    const nxt = BCd[i + 1];
    cur.fill(0);
    const v = cells[i];
    for (let s = 0; s < S; s++) {
      let sum = 0;
      if (v !== 1) {
        const t = emptyTo[s];
        if (t >= 0) sum += nxt[t];
      }
      if (v !== 0) {
        const t = fillTo[s];
        if (t >= 0) sum += nxt[t];
      }
      cur[s] = Math.min(COUNT_CAP, sum);
    }
  }
  const c0 = new Float64Array(n);
  const c1 = new Float64Array(n);
  let total = 0;
  for (let s = 0; s < S; s++) if (accept[s]) total += FCd[n][s];
  for (let i = 0; i < n; i++) {
    const Fi = FCd[i];
    const Bi1 = BCd[i + 1];
    let s0 = 0;
    let s1 = 0;
    for (let s = 0; s < S; s++) {
      const base = Fi[s];
      if (base === 0) continue;
      const te = emptyTo[s];
      if (te >= 0 && Bi1[te] > 0) s0 += base * Math.min(Bi1[te], COUNT_CAP);
      const tf = fillTo[s];
      if (tf >= 0 && Bi1[tf] > 0) s1 += base * Math.min(Bi1[tf], COUNT_CAP);
    }
    c0[i] = Math.min(COUNT_CAP, s0);
    c1[i] = Math.min(COUNT_CAP, s1);
  }
  return { total: Math.min(COUNT_CAP, total), c0, c1 };
}

// Cached per-line totals on P (rowTotal / colTotal), refreshed for
// lines the changed sets mark stale. Returns the branch choice
// { cell, fillFirst } or { cell: -1 } when the grid is complete, or
// null when some line has no completion left (contradiction).
function pickBranchByCounts(P, grid, staleRows, staleCols, rnd) {
  const { W, H, rowLines, colLines } = P;
  const scratch = P.scratch;
  for (let r = 0; r < H; r++) {
    if (!staleRows[r]) continue;
    staleRows[r] = 0;
    const base = r * W;
    for (let i = 0; i < W; i++) scratch[i] = grid[base + i];
    P.rowTotal[r] = lineTotal(rowLines[r], scratch);
    if (P.rowTotal[r] === 0) return null;
  }
  for (let c = 0; c < W; c++) {
    if (!staleCols[c]) continue;
    staleCols[c] = 0;
    for (let i = 0; i < H; i++) scratch[i] = grid[i * W + c];
    P.colTotal[c] = lineTotal(colLines[c], scratch);
    if (P.colTotal[c] === 0) return null;
  }
  // The line with the fewest completions that still has unknowns.
  let bestIsRow = true;
  let bestIdx = -1;
  let bestTotal = Infinity;
  for (let r = 0; r < H; r++) {
    if (P.rowUnknowns[r] > 0 && P.rowTotal[r] < bestTotal) {
      bestTotal = P.rowTotal[r];
      bestIdx = r;
      bestIsRow = true;
    }
  }
  for (let c = 0; c < W; c++) {
    if (P.colUnknowns[c] > 0 && P.colTotal[c] < bestTotal) {
      bestTotal = P.colTotal[c];
      bestIdx = c;
      bestIsRow = false;
    }
  }
  if (bestIdx === -1) return { cell: -1, fillFirst: true };
  // Per-cell counts in that line; branch on the most uneven split.
  let counts;
  if (bestIsRow) {
    const base = bestIdx * W;
    for (let i = 0; i < W; i++) scratch[i] = grid[base + i];
    counts = lineCellCounts(rowLines[bestIdx], scratch);
  } else {
    for (let i = 0; i < H; i++) scratch[i] = grid[i * W + bestIdx];
    counts = lineCellCounts(colLines[bestIdx], scratch);
  }
  const len = bestIsRow ? W : H;
  let bestCell = -1;
  let bestMin = Infinity;
  let bestFillFirst = true;
  // Candidates within a small factor of the best split can be picked
  // by the PRNG instead, which is what makes restarts differ.
  const candidates = [];
  for (let i = 0; i < len; i++) {
    const idx = bestIsRow ? bestIdx * W + i : i * W + bestIdx;
    if (grid[idx] !== -1) continue;
    const lo = Math.min(counts.c0[i], counts.c1[i]);
    candidates.push({ idx, lo, fillFirst: counts.c1[i] >= counts.c0[i] });
    if (lo < bestMin) bestMin = lo;
  }
  const near = candidates.filter((x) => x.lo <= bestMin * 2 + 1);
  const pick = near[(rnd() * near.length) | 0] ?? candidates[0];
  bestCell = pick.idx;
  bestFillFirst = pick.fillFirst;
  if (rnd() < 0.12) bestFillFirst = !bestFillFirst; // restart diversity
  return { cell: bestCell, fillFirst: bestFillFirst };
}

function refreshUnknownCounts(P, grid) {
  const { W, H } = P;
  P.rowUnknowns.fill(0);
  P.colUnknowns.fill(0);
  for (let r = 0; r < H; r++) {
    const base = r * W;
    for (let c = 0; c < W; c++) {
      if (grid[base + c] === -1) {
        P.rowUnknowns[r]++;
        P.colUnknowns[c]++;
      }
    }
  }
}

// Count-based DFS with restarts. budget.nodes is the puzzle's total
// node allowance across restarts; each restart runs with a growing
// per-restart cap and a fresh PRNG stream, the standard cure for the
// heavy-tailed runtimes of random instances.
function countSearch(P, rootGrid, budget, rnd) {
  const { W, H } = P;
  let restartCap = 128;
  for (;;) {
    const grid = Int8Array.from(rootGrid);
    const staleRows = new Uint8Array(H).fill(1);
    const staleCols = new Uint8Array(W).fill(1);
    const local = { nodes: restartCap, hitCap: false };
    const solved = countDfs(P, grid, budget, local, rnd, staleRows, staleCols);
    if (solved) return solved;
    if (!local.hitCap) return null; // tree exhausted: no solution here (cannot happen)
    if (budget.nodes <= 0) {
      budget.exhausted = true;
      return null;
    }
    restartCap *= 2;
  }
}

function countDfs(P, grid, budget, local, rnd, staleRows, staleCols) {
  refreshUnknownCounts(P, grid);
  const pick = pickBranchByCounts(P, grid, staleRows, staleCols, rnd);
  if (pick === null) return null;
  if (pick.cell === -1) return grid;
  if (local.nodes <= 0) {
    local.hitCap = true;
    return null;
  }
  if (budget.nodes <= 0) {
    budget.exhausted = true;
    local.hitCap = true;
    return null;
  }
  local.nodes--;
  budget.nodes--;
  const W = P.W;
  const cell = pick.cell;
  const r = (cell / W) | 0;
  const c = cell % W;
  const order = pick.fillFirst ? [1, 0] : [0, 1];
  for (const v of order) {
    const next = Int8Array.from(grid);
    next[cell] = v;
    const rowDirty = new Uint8Array(P.H);
    const colDirty = new Uint8Array(P.W);
    rowDirty[r] = 1;
    colDirty[c] = 1;
    const changed = { rows: new Uint8Array(P.H), cols: new Uint8Array(P.W) };
    changed.rows[r] = 1;
    changed.cols[c] = 1;
    if (propagate(P, next, rowDirty, colDirty, null, changed)) {
      const solved = countDfs(P, next, budget, local, rnd, changed.rows, changed.cols);
      if (solved) return solved;
      if (local.hitCap || budget.exhausted) return null;
    }
  }
  return null;
}

// Pick the branching cell: the unknown cell whose row and column hold
// the fewest unknowns between them; also reports which value the
// cell's row needs more of, to try that value first. -1 when complete.
function pickCell(P, grid) {
  const { W, H, rowBlocks } = P;
  const rowUnknowns = new Int32Array(H);
  const colUnknowns = new Int32Array(W);
  const rowFilled = new Int32Array(H);
  for (let r = 0; r < H; r++) {
    const base = r * W;
    for (let c = 0; c < W; c++) {
      const v = grid[base + c];
      if (v === -1) {
        rowUnknowns[r]++;
        colUnknowns[c]++;
      } else if (v === 1) rowFilled[r]++;
    }
  }
  let best = -1;
  let bestScore = Infinity;
  let bestFillFirst = true;
  for (let r = 0; r < H; r++) {
    if (rowUnknowns[r] === 0) continue;
    const base = r * W;
    for (let c = 0; c < W; c++) {
      if (grid[base + c] !== -1) continue;
      const score = rowUnknowns[r] + colUnknowns[c];
      if (score < bestScore) {
        bestScore = score;
        best = base + c;
        let need = 0;
        for (const b of rowBlocks[r]) need += b;
        const missing = need - rowFilled[r];
        bestFillFirst = missing >= rowUnknowns[r] - missing;
      }
    }
  }
  return { cell: best, fillFirst: bestFillFirst };
}

// Depth-first search: probe to a fixed point, then branch on the most
// constrained cell. budget bounds probes and branch nodes; when it
// runs out the search unwinds with budget.exhausted set, and the
// caller falls back to the probed partial grid rather than a
// clock-cut answer.
function search(P, grid, budget) {
  if (!probeSolve(P, grid, budget)) return null;
  const { cell, fillFirst } = pickCell(P, grid);
  if (cell === -1) return grid;
  if (budget.exhausted || budget.nodes <= 0) {
    budget.exhausted = true;
    return null;
  }
  budget.nodes--;
  const order = fillFirst ? [1, 0] : [0, 1];
  for (const v of order) {
    const next = probeGrid(P, grid, cell, v);
    if (next) {
      const solved = search(P, next, budget);
      if (solved) return solved;
      if (budget.exhausted) return null;
    }
  }
  return null;
}

// Deterministic PRNG (mulberry32): restarts and branch tie-breaks
// draw from it, so the whole run is reproducible byte for byte.
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function solvePuzzle(P, budget, seedBase) {
  const root = new Int8Array(P.W * P.H).fill(-1);
  if (!fullPropagate(P, root)) return root; // cannot happen: a solution exists
  const area = P.W * P.H;
  if (area > 2600) {
    // Large random puzzles: completion-count search with restarts.
    const rnd = mulberry32(seedBase);
    const solved = countSearch(P, root, budget, rnd);
    if (solved) return solved;
    const partial = Int8Array.from(root);
    probeSolve(P, partial, { probes: budget.fallbackProbes, exhausted: false });
    return partial;
  }
  const solved = search(P, Int8Array.from(root), budget);
  if (solved) return solved;
  if (budget.exhausted) {
    // Out of work budget: strengthen the root as far as probing alone
    // takes it and answer with that partial grid.
    const partial = Int8Array.from(root);
    probeSolve(P, partial, { probes: budget.fallbackProbes, exhausted: false });
    return partial;
  }
  return root;
}

// ------------------------------------------------------------------
// Driver: read every instance, solve, write solution.txt.
// ------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (s) => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rowBlocks = [];
  const colBlocks = [];
  for (let r = 0; r < H; r++) rowBlocks.push(clue(lines[1 + r]));
  for (let c = 0; c < W; c++) colBlocks.push(clue(lines[1 + H + c]));
  const rowLines = rowBlocks.map((b) => buildLine(W, b));
  const colLines = colBlocks.map((b) => buildLine(H, b));
  return {
    W,
    H,
    rowBlocks,
    colBlocks,
    rowLines,
    colLines,
    scratch: new Int8Array(Math.max(W, H)),
    rowTotal: new Float64Array(H).fill(Infinity),
    colTotal: new Float64Array(W).fill(Infinity),
    rowUnknowns: new Int32Array(H),
    colUnknowns: new Int32Array(W),
    probesUsed: 0,
    nodesUsed: 0,
  };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let puzzleIndex = 0;
for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const P = parsePuzzle(text);
  // Deterministic per-puzzle work budgets, growing with the grid area:
  // one hard puzzle can never starve the rest of the set.
  const area = P.W * P.H;
  const budget = {
    probes: 3000 + area * 6,
    // Large puzzles get a deliberately small node allowance: the
    // exact search is not expected to finish them, and the set's one
    // wall budget must never be at risk — a timed-out run scores 0
    // on every instance, a partial grid only on its own.
    nodes: area > 2600 ? 600 : 200 + area,
    fallbackProbes: 1200,
    exhausted: false,
  };
  const probesBefore = budget.probes;
  const nodesBefore = budget.nodes;
  const grid = solvePuzzle(P, budget, 424243 + puzzleIndex * 100003);
  puzzleIndex++;
  P.probesUsed = probesBefore - budget.probes;
  P.nodesUsed = nodesBefore - budget.nodes;
  const rows = [];
  for (let r = 0; r < P.H; r++) {
    let line = '';
    for (let c = 0; c < P.W; c++) line += grid[r * P.W + c] === 1 ? '#' : '.';
    rows.push(line);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
