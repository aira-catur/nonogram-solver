// Nonogram solver core: exact per-line DP solving, queue propagation, and a
// work-budgeted depth-first search with pluggable deterministic strategies.
//
// A grid is an Int8Array of width*height cells, row-major: 0 unknown, 1 filled,
// 2 empty. All budgets are counted in work units (cells processed by the line
// DP), never in wall-clock time, so two runs of the program on the same input
// always produce the same bytes.

export const UNKNOWN = 0;
export const FILLED = 1;
export const EMPTY = 2;

/** Parse puzzle.txt text into {width, height, rows, cols} (clues as int arrays). */
export function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

/** solution.txt text for a complete grid (unknown cells written empty). */
export function gridText(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const out = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

/** The block lengths of one line of cells (FILLED runs). */
export function lineClueOf(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

/** True when a complete grid satisfies every row and column clue. */
export function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const buf = new Int8Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    const c = lineClueOf(grid.subarray(y * W, (y + 1) * W));
    if (c.length !== rows[y].length || !c.every((v, i) => v === rows[y][i])) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + x];
    const c = lineClueOf(buf.subarray(0, H));
    if (c.length !== cols[x].length || !c.every((v, i) => v === cols[x][i])) return false;
  }
  return true;
}

const COUNT_CAP = 1e12;

/**
 * Exact analysis of one line against its clue.
 *
 * Fills `res.canFill` / `res.canEmpty` (Uint8Array(L)) over all arrangements of
 * the clue blocks consistent with the current cells, and when `count` is set
 * also `res.fillWays` / `res.totalWays` (arrangement counts, capped).
 * Returns false when no arrangement fits (contradiction).
 *
 * Scratch buffers are owned by the caller-provided `S` object so the hot loop
 * allocates nothing.
 */
export function analyzeLine(cells, clue, S, count) {
  const L = cells.length;
  const k = clue.length;
  const { prefE, prefF, fwd, bwd, canFill, canEmpty, diff } = S;
  prefE[0] = 0; prefF[0] = 0;
  for (let i = 0; i < L; i++) {
    prefE[i + 1] = prefE[i] + (cells[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => prefE[b] - prefE[a] === 0;
  const noFilled = (a, b) => prefF[b] - prefF[a] === 0;
  const W1 = L + 1;
  // fwd[j*W1 + i]: blocks 0..j-1 arrange in [0, i) and cell i-1 (if any) is empty in the witness.
  fwd.fill(0, 0, (k + 1) * W1);
  fwd[0] = 1;
  for (let i = 0; i <= L; i++) {
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + i] !== 1) continue;
      if (i < L && cells[i] !== FILLED) fwd[j * W1 + i + 1] = 1;
      if (j < k) {
        const len = clue[j];
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (e === L) fwd[(j + 1) * W1 + L] = 1;
          else if (cells[e] !== FILLED) fwd[(j + 1) * W1 + e + 1] = 1;
        }
      }
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  // bwd[j*W1 + i]: blocks j..k-1 arrange in [i, L) with i a valid block start.
  bwd.fill(0, 0, (k + 1) * W1);
  for (let i = 0; i <= L; i++) bwd[k * W1 + i] = noFilled(i, L) ? 1 : 0;
  for (let i = L - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let ok = 0;
      if (cells[i] !== FILLED && bwd[j * W1 + i + 1] === 1) ok = 1;
      if (!ok) {
        const len = clue[j];
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (e === L) ok = bwd[(j + 1) * W1 + L];
          else if (cells[e] !== FILLED) ok = bwd[(j + 1) * W1 + e + 1];
        }
      }
      bwd[j * W1 + i] = ok;
    }
  }
  // canEmpty[c]: some state j reaches c forward and continues from c+1 backward.
  canEmpty.fill(0, 0, L);
  canFill.fill(0, 0, L);
  diff.fill(0, 0, L + 1);
  for (let c = 0; c < L; c++) {
    if (cells[c] === FILLED) { canFill[c] = 1; continue; }
    if (cells[c] === EMPTY) { canEmpty[c] = 1; continue; }
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W1 + c + 1] === 1) { canEmpty[c] = 1; break; }
    }
  }
  // Valid block placements: prefix state + block span + suffix state.
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (fwd[j * W1 + s] !== 1 || !noEmpty(s, s + len)) continue;
      const e = s + len;
      const ok = e === L ? bwd[(j + 1) * W1 + L] === 1
        : cells[e] !== FILLED && bwd[(j + 1) * W1 + e + 1] === 1;
      if (ok) {
        diff[s]++; diff[e]--;
        if (e < L) canEmpty[e] = 1; // the separator after this block is empty here
      }
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += diff[c];
    if (run > 0) canFill[c] = 1;
    if (cells[c] === UNKNOWN && canFill[c] === 0 && canEmpty[c] === 0) return false;
  }
  if (count) {
    // Arrangement counting with the same automaton (capped).
    const { cntF, cntB, fillWays } = S;
    cntF.fill(0, 0, (k + 1) * W1);
    cntB.fill(0, 0, (k + 1) * W1);
    cntF[0] = 1;
    for (let i = 0; i <= L; i++) {
      for (let j = 0; j <= k; j++) {
        const v = cntF[j * W1 + i];
        if (v === 0) continue;
        if (i < L && cells[i] !== FILLED) cntF[j * W1 + i + 1] = Math.min(COUNT_CAP, cntF[j * W1 + i + 1] + v);
        if (j < k) {
          const len = clue[j];
          const e = i + len;
          if (e <= L && noEmpty(i, e)) {
            if (e === L) cntF[(j + 1) * W1 + L] = Math.min(COUNT_CAP, cntF[(j + 1) * W1 + L] + v);
            else if (cells[e] !== FILLED) cntF[(j + 1) * W1 + e + 1] = Math.min(COUNT_CAP, cntF[(j + 1) * W1 + e + 1] + v);
          }
        }
      }
    }
    for (let i = 0; i <= L; i++) cntB[k * W1 + i] = noFilled(i, L) ? 1 : 0;
    for (let i = L - 1; i >= 0; i--) {
      for (let j = k - 1; j >= 0; j--) {
        let v = 0;
        if (cells[i] !== FILLED) v += cntB[j * W1 + i + 1];
        const len = clue[j];
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (e === L) v += cntB[(j + 1) * W1 + L];
          else if (cells[e] !== FILLED) v += cntB[(j + 1) * W1 + e + 1];
        }
        cntB[j * W1 + i] = Math.min(COUNT_CAP, v);
      }
    }
    fillWays.fill(0, 0, L);
    const { wdiff } = S;
    wdiff.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (fwd[j * W1 + s] !== 1 || !noEmpty(s, s + len)) continue;
        const e = s + len;
        const ok = e === L ? bwd[(j + 1) * W1 + L] === 1
          : cells[e] !== FILLED && bwd[(j + 1) * W1 + e + 1] === 1;
        if (!ok) continue;
        const ways = Math.min(COUNT_CAP, cntF[j * W1 + s] * (e === L ? cntB[(j + 1) * W1 + L] : cntB[(j + 1) * W1 + e + 1]));
        if (ways === 0) continue;
        wdiff[s] += ways; wdiff[e] -= ways;
      }
    }
    let acc = 0;
    for (let c = 0; c < L; c++) { acc += wdiff[c]; fillWays[c] = Math.min(COUNT_CAP, acc); }
    S.totalWays = cntF[k * W1 + L];
  }
  return true;
}

/** Scratch space for one solver instance, sized for the puzzle's largest line. */
export function makeScratch(maxL, maxK) {
  const cells = (maxK + 1) * (maxL + 1);
  return {
    prefE: new Int32Array(maxL + 1),
    prefF: new Int32Array(maxL + 1),
    fwd: new Uint8Array(cells),
    bwd: new Uint8Array(cells),
    cntF: new Float64Array(cells),
    cntB: new Float64Array(cells),
    canFill: new Uint8Array(maxL),
    canEmpty: new Uint8Array(maxL),
    diff: new Int32Array(maxL + 1),
    wdiff: new Float64Array(maxL + 1),
    fillWays: new Float64Array(maxL),
    totalWays: 0,
    line: new Int8Array(maxL),
  };
}

/**
 * A solver for one puzzle. `budget` is a shared {used, limit} work counter:
 * every line analysis adds the line's length; when used passes limit the
 * current operation aborts with status 'out'.
 */
export class Solver {
  constructor(puzzle) {
    this.p = puzzle;
    const { width: W, height: H } = puzzle;
    let maxK = 0;
    for (const c of puzzle.rows) maxK = Math.max(maxK, c.length);
    for (const c of puzzle.cols) maxK = Math.max(maxK, c.length);
    this.S = makeScratch(Math.max(W, H), maxK);
    this.rowDirty = new Uint8Array(H);
    this.colDirty = new Uint8Array(W);
  }

  /**
   * Propagate line deductions on `grid` (in place) from the given dirty sets
   * (all lines when null). Returns 'solved' | 'stuck' | 'contradiction' | 'out'.
   */
  propagate(grid, budget, dirtyRows, dirtyCols) {
    const { width: W, height: H, rows, cols } = this.p;
    const S = this.S;
    const rd = this.rowDirty, cd = this.colDirty;
    if (dirtyRows) rd.set(dirtyRows); else rd.fill(1);
    if (dirtyCols) cd.set(dirtyCols); else cd.fill(1);
    for (;;) {
      let any = false;
      for (let y = 0; y < H; y++) {
        if (!rd[y]) continue;
        rd[y] = 0; any = true;
        let unknown = 0;
        for (let x = 0; x < W; x++) { const v = grid[y * W + x]; S.line[x] = v; if (v === UNKNOWN) unknown++; }
        if (unknown === 0) {
          const c = lineClueOf(S.line.subarray(0, W));
          if (c.length !== rows[y].length || !c.every((v, i) => v === rows[y][i])) return 'contradiction';
          continue;
        }
        budget.used += W;
        if (budget.used > budget.limit) return 'out';
        if (!analyzeLine(S.line.subarray(0, W), rows[y], S, false)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          const cf = S.canFill[x], ce = S.canEmpty[x];
          const nv = cf && ce ? UNKNOWN : cf ? FILLED : EMPTY;
          if (nv !== S.line[x]) { grid[y * W + x] = nv; cd[x] = 1; }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!cd[x]) continue;
        cd[x] = 0; any = true;
        let unknown = 0;
        for (let y = 0; y < H; y++) { const v = grid[y * W + x]; S.line[y] = v; if (v === UNKNOWN) unknown++; }
        if (unknown === 0) {
          const c = lineClueOf(S.line.subarray(0, H));
          if (c.length !== cols[x].length || !c.every((v, i) => v === cols[x][i])) return 'contradiction';
          continue;
        }
        budget.used += H;
        if (budget.used > budget.limit) return 'out';
        if (!analyzeLine(S.line.subarray(0, H), cols[x], S, false)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          const cf = S.canFill[y], ce = S.canEmpty[y];
          const nv = cf && ce ? UNKNOWN : cf ? FILLED : EMPTY;
          if (nv !== S.line[y]) { grid[y * W + x] = nv; rd[y] = 1; }
        }
      }
      if (!any) break;
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return verify(this.p, grid) ? 'solved' : 'contradiction';
  }

  /**
   * Survey every line's arrangement count on the current grid and return the
   * most constrained one: {isRow, index, totalWays, fillWays, cells}.
   * Charges the shared budget per line analysed.
   */
  survey(grid, budget) {
    const { width: W, height: H, rows, cols } = this.p;
    const S = this.S;
    let best = null;
    const consider = (isRow, index, clue, L) => {
      budget.used += L * 3;
      if (budget.used > budget.limit) { budget.out = true; return; }
      if (!analyzeLine(S.line.subarray(0, L), clue, S, true)) return;
      const ways = S.totalWays;
      if (ways <= 1) return;
      if (!best || ways < best.totalWays) {
        best = { isRow, index, totalWays: ways, fillWays: Float64Array.from(S.fillWays.subarray(0, L)), cells: Int8Array.from(S.line.subarray(0, L)) };
      }
    };
    for (let y = 0; y < H && !budget.out; y++) {
      let unknown = 0;
      for (let x = 0; x < W; x++) { const v = grid[y * W + x]; S.line[x] = v; if (v === UNKNOWN) unknown++; }
      if (unknown) consider(true, y, rows[y], W);
    }
    for (let x = 0; x < W && !budget.out; x++) {
      let unknown = 0;
      for (let y = 0; y < H; y++) { const v = grid[y * W + x]; S.line[y] = v; if (v === UNKNOWN) unknown++; }
      if (unknown) consider(false, x, cols[x], H);
    }
    return best;
  }

  /** Count unknown cells per row and column into the given arrays. */
  lineUnknowns(grid) {
    const { width: W, height: H } = this.p;
    const ru = new Int32Array(H), cu = new Int32Array(W);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { ru[y]++; cu[x]++; }
    return { ru, cu };
  }
}

/**
 * Choose the branch cell for strategy 'minline': the first unknown cell of the
 * row or column with the fewest unknown cells. Returns {cell, line} where line
 * describes the chosen line ({isRow, index, cells}) for placement strategies.
 */
function pickMinLine(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  let best = null;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && (!best || n < best.n)) best = { n, cell: first, isRow: true, index: y };
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && (!best || n < best.n)) best = { n, cell: first, isRow: false, index: x };
  }
  return best;
}

/**
 * Enumerate up to `max` complete arrangements of one line consistent with its
 * cells, as Int8Arrays of cell values. Uses the analyzeLine automaton states
 * implicitly through recursion over block placements.
 */
function enumerateLine(cells, clue, max) {
  const L = cells.length, k = clue.length;
  const out = [];
  const cur = Int8Array.from(cells);
  const prefF = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) prefF[i + 1] = prefF[i] + (cells[i] === FILLED ? 1 : 0);
  const rec = (j, pos) => {
    if (out.length >= max) return;
    if (j === k) {
      // Remaining cells must be empty-able.
      for (let i = pos; i < L; i++) if (cells[i] === FILLED) return;
      const a = Int8Array.from(cur);
      for (let i = pos; i < L; i++) a[i] = EMPTY;
      out.push(a);
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L; s++) {
      // Cells [pos, s) become empty: none may be FILLED.
      if (prefF[s] - prefF[pos] > 0) break;
      let bad = false;
      for (let i = s; i < s + len; i++) if (cells[i] === EMPTY) { bad = true; break; }
      if (bad) continue;
      const e = s + len;
      if (e < L && cells[e] === FILLED) continue;
      for (let i = pos; i < s; i++) cur[i] = EMPTY;
      for (let i = s; i < e; i++) cur[i] = FILLED;
      if (e < L) cur[e] = EMPTY;
      rec(j + 1, e + 1);
      if (out.length >= max) return;
    }
  };
  rec(0, 0);
  return out;
}

/**
 * Probing on a propagated grid (changed in place): each unknown cell is tried
 * both ways on a copy with incremental propagation. A value that contradicts
 * is ruled out (the other trial's grid is adopted), cells both trials agree
 * on are merged in, and a trial that solves the puzzle ends it. Rounds repeat
 * until a full round moves nothing. Returns {status, best}: best is the
 * branch hint {cell, detF, detE} for the trialled cell whose two trials
 * together determined the most cells in the final round.
 */
export function probe(solver, grid, budget, opts = {}) {
  const { width: W, height: H } = solver.p;
  const maxTrials = opts.maxTrials ?? Infinity;
  let best = null;
  for (;;) {
    let changed = false;
    let trials = 0;
    best = null;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (trials >= maxTrials) return { status: 'stuck', best };
      trials++;
      const cy = (cell / W) | 0, cx = cell % W;
      const trial = (v) => {
        const g = grid.slice();
        g[cell] = v;
        const dr = new Uint8Array(H), dc = new Uint8Array(W);
        dr[cy] = 1; dc[cx] = 1;
        const st = solver.propagate(g, budget, dr, dc);
        let det = 0;
        if (st === 'stuck' || st === 'solved') for (let i = 0; i < g.length; i++) if (grid[i] === UNKNOWN && g[i] !== UNKNOWN) det++;
        return { g, st, det };
      };
      const a = trial(FILLED);
      if (a.st === 'solved') { grid.set(a.g); return { status: 'solved', best }; }
      if (a.st === 'out') { budget.out = true; return { status: 'out', best }; }
      const b = trial(EMPTY);
      if (b.st === 'solved') { grid.set(b.g); return { status: 'solved', best }; }
      if (b.st === 'out') { budget.out = true; return { status: 'out', best }; }
      if (a.st === 'contradiction' && b.st === 'contradiction') return { status: 'contradiction', best };
      if (a.st === 'contradiction' || b.st === 'contradiction') {
        grid.set(a.st === 'contradiction' ? b.g : a.g);
        changed = true;
        continue;
      }
      // Both stuck: merge the cells the two trials agree on.
      let merged = false;
      const dr = new Uint8Array(H), dc = new Uint8Array(W);
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && a.g[i] !== UNKNOWN && a.g[i] === b.g[i]) {
          grid[i] = a.g[i];
          dr[(i / W) | 0] = 1; dc[i % W] = 1;
          merged = true;
        }
      }
      if (merged) {
        const st = solver.propagate(grid, budget, dr, dc);
        if (st === 'solved') return { status: 'solved', best };
        if (st === 'contradiction') return { status: 'contradiction', best };
        if (st === 'out') { budget.out = true; return { status: 'out', best }; }
        changed = true;
      }
      const score = a.det + b.det;
      if (!best || score > best.score) best = { cell, detF: a.det, detE: b.det, score };
    }
    if (!changed) return { status: 'stuck', best };
  }
}

/** Deterministic PRNG (mulberry32) for randomized restarts. */
export function makeRng(seed) {
  let s = seed | 0;
  return () => {
    s = (s + 0x6D2B79F5) | 0;
    let t = Math.imul(s ^ (s >>> 15), 1 | s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** A stable hash of a puzzle's clues, for seeding per-puzzle restarts. */
export function puzzleSeed(puzzle) {
  let h = 2166136261;
  const mix = (n) => { h = Math.imul(h ^ (n + 1), 16777619); };
  mix(puzzle.width); mix(puzzle.height);
  for (const c of puzzle.rows) for (const v of c) mix(v);
  for (const c of puzzle.cols) for (const v of c) mix(v + 31);
  return h | 0;
}

/**
 * One randomized dive: depth-first search with a per-dive work limit, where
 * the branch line is a random one among the most constrained lines, the
 * branch cell is random among that line's unknown cells, and the value order
 * is a coin flip — all from `rng`, so a dive is a pure function of its seed.
 * Returns the solved grid or null.
 */
export function diveSearch(solver, budget, rng) {
  const puzzle = solver.p;
  const { width: W, height: H } = puzzle;
  const visit = (grid) => {
    if (budget.used > budget.limit) { budget.out = true; return null; }
    // Most constrained lines (fewest unknowns), rows and columns together.
    let minN = Infinity;
    const lines = [];
    for (let y = 0; y < H; y++) {
      let n = 0; const cells = [];
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { n++; cells.push(y * W + x); }
      if (n > 0) { if (n < minN) { minN = n; lines.length = 0; lines.push(cells); } else if (n === minN) lines.push(cells); }
    }
    for (let x = 0; x < W; x++) {
      let n = 0; const cells = [];
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { n++; cells.push(y * W + x); }
      if (n > 0) { if (n < minN) { minN = n; lines.length = 0; lines.push(cells); } else if (n === minN) lines.push(cells); }
    }
    if (!lines.length) return null;
    const cells = lines[Math.floor(rng() * lines.length)];
    const cell = cells[Math.floor(rng() * cells.length)];
    const order = rng() < 0.5 ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      const g = grid.slice();
      g[cell] = v;
      const dr = new Uint8Array(H), dc = new Uint8Array(W);
      dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
      const st = solver.propagate(g, budget, dr, dc);
      if (st === 'solved') return g;
      if (st === 'stuck') { const r = visit(g); if (r) return r; }
      if (budget.out || st === 'out') { budget.out = true; return null; }
    }
    return null;
  };
  const g0 = new Int8Array(W * H);
  const st0 = solver.propagate(g0, budget, null, null);
  if (st0 === 'solved') return g0;
  if (st0 !== 'stuck') { if (st0 === 'out') budget.out = true; return null; }
  return visit(g0);
}

/**
 * Depth-first search from a propagated grid. `cfg`:
 *   mode: 'cell' (branch on one cell), 'place' (branch on a line's
 *         arrangements when there are few, else on one cell), or 'probe'
 *         (probe at each node up to probeDepth, branch on the highest-impact
 *         cell the probing found)
 *   order: 'fill' | 'empty' (value order for cell branches without a hint)
 * Returns the solved grid or null; budget exhaustion sets budget.out = true.
 */
export function search(solver, startGrid, budget, cfg) {
  const puzzle = solver.p;
  const { width: W, height: H } = puzzle;
  // `grid` enters already propagated to a 'stuck' state.
  const visit = (grid, depth) => {
    let hint = null;
    if (cfg.mode === 'probe' && depth <= (cfg.probeDepth ?? 0)) {
      const pr = probe(solver, grid, budget, { maxTrials: cfg.probeTrials ?? Infinity });
      if (pr.status === 'solved') return grid;
      if (pr.status !== 'stuck') { if (pr.status === 'out') budget.out = true; return null; }
      hint = pr.best;
    }
    if (cfg.mode === 'cplace') {
      const sv = solver.survey(grid, budget);
      if (budget.out) return null;
      if (sv) {
        const clue = sv.isRow ? puzzle.rows[sv.index] : puzzle.cols[sv.index];
        if (sv.totalWays <= (cfg.placeMax ?? 16)) {
          const arrs = enumerateLine(sv.cells, clue, cfg.placeMax + 1);
          for (const a of arrs) {
            const g = grid.slice();
            const dr = new Uint8Array(H), dc = new Uint8Array(W);
            if (sv.isRow) { for (let x = 0; x < W; x++) g[sv.index * W + x] = a[x]; dr[sv.index] = 1; dc.fill(1); }
            else { for (let y = 0; y < H; y++) g[y * W + sv.index] = a[y]; dc[sv.index] = 1; dr.fill(1); }
            const st = solver.propagate(g, budget, dr, dc);
            if (st === 'solved') return g;
            if (st === 'stuck') { const r = visit(g, depth + 1); if (r) return r; }
            if (budget.out || st === 'out') { budget.out = true; return null; }
          }
          return null;
        }
        // Branch on the surveyed line's most balanced unknown cell.
        let cellPos = -1, bestScore = -1;
        for (let i = 0; i < sv.cells.length; i++) {
          if (sv.cells[i] !== UNKNOWN) continue;
          const fw = sv.fillWays[i];
          const score = Math.min(fw, sv.totalWays - fw);
          if (score > bestScore) { bestScore = score; cellPos = i; }
        }
        if (cellPos >= 0) {
          const cell = sv.isRow ? sv.index * W + cellPos : cellPos * W + sv.index;
          const order = sv.fillWays[cellPos] >= sv.totalWays - sv.fillWays[cellPos] ? [FILLED, EMPTY] : [EMPTY, FILLED];
          for (const v of order) {
            const g = grid.slice();
            g[cell] = v;
            const dr = new Uint8Array(H), dc = new Uint8Array(W);
            dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
            const st = solver.propagate(g, budget, dr, dc);
            if (st === 'solved') return g;
            if (st === 'stuck') { const r = visit(g, depth + 1); if (r) return r; }
            if (budget.out || st === 'out') { budget.out = true; return null; }
          }
          return null;
        }
      }
    }
    const pick = pickMinLine(puzzle, grid);
    if (!pick) return null;
    if (hint) {
      // Branch on the highest-impact cell probing found, best trial first.
      const order = hint.detF >= hint.detE ? [FILLED, EMPTY] : [EMPTY, FILLED];
      for (const v of order) {
        const g = grid.slice();
        g[hint.cell] = v;
        const dr = new Uint8Array(H), dc = new Uint8Array(W);
        dr[(hint.cell / W) | 0] = 1; dc[hint.cell % W] = 1;
        const st = solver.propagate(g, budget, dr, dc);
        if (st === 'solved') return g;
        if (st === 'stuck') { const r = visit(g, depth + 1); if (r) return r; }
        if (budget.out || st === 'out') { budget.out = true; return null; }
      }
      return null;
    }
    if (cfg.mode === 'place') {
      // Branch on the picked line's whole arrangements when there are few.
      const lineCells = new Int8Array(pick.isRow ? W : H);
      if (pick.isRow) for (let x = 0; x < W; x++) lineCells[x] = grid[pick.index * W + x];
      else for (let y = 0; y < H; y++) lineCells[y] = grid[y * W + pick.index];
      const clue = pick.isRow ? puzzle.rows[pick.index] : puzzle.cols[pick.index];
      const arrs = enumerateLine(lineCells, clue, cfg.placeMax + 1);
      if (arrs.length <= cfg.placeMax) {
        for (const a of arrs) {
          const g = grid.slice();
          const dr = new Uint8Array(H), dc = new Uint8Array(W);
          if (pick.isRow) { for (let x = 0; x < W; x++) g[pick.index * W + x] = a[x]; dr[pick.index] = 1; dc.fill(1); }
          else { for (let y = 0; y < H; y++) g[y * W + pick.index] = a[y]; dc[pick.index] = 1; dr.fill(1); }
          const st = solver.propagate(g, budget, dr, dc);
          if (st === 'solved') return g;
          if (st === 'stuck') { const r = visit(g, depth + 1); if (r) return r; }
          if (budget.out || st === 'out') { budget.out = true; return null; }
        }
        return null;
      }
    }
    // Cell branch on the picked line's first unknown cell.
    let v1 = FILLED, v2 = EMPTY;
    if (cfg.order === 'empty') { v1 = EMPTY; v2 = FILLED; }
    for (const v of [v1, v2]) {
      const g = grid.slice();
      g[pick.cell] = v;
      const dr = new Uint8Array(H), dc = new Uint8Array(W);
      dr[(pick.cell / W) | 0] = 1; dc[pick.cell % W] = 1;
      const st = solver.propagate(g, budget, dr, dc);
      if (st === 'solved') return g;
      if (st === 'stuck') { const r = visit(g, depth + 1); if (r) return r; }
      if (budget.out || st === 'out') { budget.out = true; return null; }
    }
    return null;
  };
  const g0 = startGrid.slice();
  const st0 = solver.propagate(g0, budget, null, null);
  if (st0 === 'solved') return g0;
  if (st0 !== 'stuck') { if (st0 === 'out') budget.out = true; return null; }
  return visit(g0, 0);
}
