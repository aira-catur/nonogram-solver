// Row-by-row placement search for large nonograms.
//
// The puzzle is first reduced by ordinary line propagation (the caller hands
// in the propagated partial grid). Then rows are fixed one at a time, top to
// bottom: each row takes one of its clue arrangements consistent with the
// known cells, while every column tracks an automaton state (blocks finished,
// open run length) and a bottom-up feasibility table, computed once per
// column over the known cells, that says whether the column can still be
// completed from a given row and state. A row placement whose columns all
// stay feasible is recursed on; anything else is pruned on the spot.
//
// Work is counted in cell-transition checks against a budget, never in time,
// so runs are deterministic. `flip` runs the same engine on the transposed
// puzzle (columns first) as a different deterministic strategy.
import { UNKNOWN, FILLED, EMPTY, verify } from './solver.mjs';

/** Transpose a puzzle (rows <-> cols). */
export function transpose(puzzle) {
  return { width: puzzle.height, height: puzzle.width, rows: puzzle.cols, cols: puzzle.rows };
}

/** Transpose a grid of the puzzle's shape. */
export function transposeGrid(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const out = new Int8Array(W * H);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) out[x * H + y] = grid[y * W + x];
  return out;
}

/**
 * Solve `puzzle` given its propagated partial grid `known` (UNKNOWN cells are
 * free). Returns a complete verified grid, or null when the budget runs out
 * or the tree is exhausted. budget: {used, limit, out} shared work counter;
 * one unit is charged per cell transition examined.
 */
export function rowSearch(puzzle, known, budget) {
  const { width: W, height: H, rows, cols } = puzzle;

  // Per-column feasibility tables. State s = j * stride + r: j blocks done,
  // open run r of block j (r = 0: last cell empty or none yet). can[y][s]
  // says the column can be completed over rows y..H-1 from state s at row y,
  // respecting the known cells.
  const colData = [];
  for (let x = 0; x < W; x++) {
    const clue = cols[x];
    const k = clue.length;
    const maxLen = k ? Math.max(...clue) : 0;
    const stride = maxLen + 1;
    const nStates = (k + 1) * stride;
    const can = new Uint8Array((H + 1) * nStates);
    // Terminal row: valid iff all blocks are done (an open run must exactly
    // close the last block).
    for (let j = 0; j <= k; j++) {
      for (let r = 0; r <= maxLen; r++) {
        can[H * nStates + j * stride + r] = (r === 0 && j === k) || (r > 0 && j === k - 1 && r === clue[j]) ? 1 : 0;
      }
    }
    for (let y = H - 1; y >= 0; y--) {
      const cell = known[y * W + x];
      const base = y * nStates, next = (y + 1) * nStates;
      for (let j = 0; j <= k; j++) {
        for (let r = 0; r <= maxLen; r++) {
          if (r > 0 && (j >= k || r > clue[j])) continue; // unreachable state
          let ok = 0;
          // Place EMPTY at (y, x).
          if (cell !== FILLED) {
            let nj = j, valid = 1;
            if (r > 0) { if (r === clue[j]) nj = j + 1; else valid = 0; }
            if (valid && can[next + nj * stride + 0]) ok = 1;
          }
          // Place FILLED at (y, x).
          if (!ok && cell !== EMPTY && j < k && r + 1 <= clue[j]) {
            if (can[next + j * stride + r + 1]) ok = 1;
          }
          can[base + j * stride + r] = ok;
        }
      }
    }
    colData.push({ clue, k, stride, nStates, can });
  }
  // Every column must be completable from the top in state (0, 0).
  for (let x = 0; x < W; x++) if (!colData[x].can[0]) return null;

  const grid = Int8Array.from(known);
  const colState = new Int32Array(W); // encoded j * stride + r per column

  // Try to complete rows y..H-1. Returns true when a full solution is set.
  const dfsRow = (y) => {
    if (budget.used > budget.limit) { budget.out = true; return false; }
    if (y === H) return verify(puzzle, grid);
    const clue = rows[y];
    const k = clue.length;
    const rowBase = y * W;

    // Enumerate this row's arrangements block by block. pos: next free cell;
    // b: next block. Cells before a block's start are empty, then the block,
    // then one separator (handled as the next call's gap). Each call snapshots
    // the column states at entry and restores them on failure, so abandoning
    // a trial never disturbs the blocks this row already placed.
    const place = (b, pos) => {
      if (budget.out) return false;
      const entry = colState.slice();
      const restore = () => colState.set(entry);
      if (b === k) {
        // Rest of the row is empty.
        for (let x = pos; x < W; x++) {
          if (known[rowBase + x] === FILLED) return false;
          budget.used++;
          const cd = colData[x], s = colState[x];
          const j = (s / cd.stride) | 0, r = s % cd.stride;
          let nj = j;
          if (r > 0) { if (r === cd.clue[j]) nj = j + 1; else return false; }
          if (!cd.can[(y + 1) * cd.nStates + nj * cd.stride + 0]) return false;
          grid[rowBase + x] = EMPTY;
          colState[x] = nj * cd.stride;
        }
        if (dfsRow(y + 1)) return true;
        restore();
        return false;
      }
      const len = clue[b];
      for (let s = pos; s + len <= W; s++) {
        // Gap cells [pos, s) empty, block [s, s+len) filled, cell s+len empty
        // (unless the block ends the row). Column transitions are checked as
        // we go; any failure abandons this start (and, for gap failures at a
        // filled-known cell, every later start too).
        let bad = false, gapBlocked = false;
        const trial = [];
        for (let x = pos; x < s + len && !bad; x++) {
          const v = x < s ? EMPTY : FILLED;
          const knownCell = known[rowBase + x];
          if (knownCell !== UNKNOWN && knownCell !== v) { bad = true; if (x < s) gapBlocked = true; break; }
          budget.used++;
          if (budget.used > budget.limit) { budget.out = true; return false; }
          const cd = colData[x], cs = colState[x];
          const j = (cs / cd.stride) | 0, r = cs % cd.stride;
          let ns;
          if (v === EMPTY) {
            let nj = j;
            if (r > 0) { if (r === cd.clue[j]) nj = j + 1; else { bad = true; if (x < s) gapBlocked = true; break; } }
            ns = nj * cd.stride;
          } else {
            if (j >= cd.k || r + 1 > cd.clue[j]) { bad = true; break; }
            ns = j * cd.stride + r + 1;
          }
          if (!cd.can[(y + 1) * cd.nStates + ns]) { bad = true; if (x < s) gapBlocked = true; break; }
          trial.push(x, ns);
          grid[rowBase + x] = v;
        }
        if (!bad && s + len < W) {
          // The separator cell after the block must be empty-able.
          const x = s + len;
          const knownCell = known[rowBase + x];
          if (knownCell === FILLED) bad = true;
          else {
            const cd = colData[x], cs = colState[x];
            const j = (cs / cd.stride) | 0, r = cs % cd.stride;
            let nj = j;
            if (r > 0) { if (r === cd.clue[j]) nj = j + 1; else bad = true; }
            if (!bad) {
              const ns = nj * cd.stride;
              if (!cd.can[(y + 1) * cd.nStates + ns]) bad = true;
              else { trial.push(x, ns); grid[rowBase + x] = EMPTY; }
            }
          }
        }
        if (!bad) {
          // Commit the trial column states, recurse to the next block.
          for (let t = 0; t < trial.length; t += 2) colState[trial[t]] = trial[t + 1];
          if (place(b + 1, s + len + 1)) return true;
          restore();
          // Restore this row's cells is unnecessary: cells are rewritten by
          // later trials or by the b === k sweep before any read.
        }
        if (gapBlocked) break;
        if (budget.out) return false;
      }
      return false;
    };
    return place(0, 0);
  };

  return dfsRow(0) ? grid : null;
}
