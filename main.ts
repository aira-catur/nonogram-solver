// Nonogram solver entry: answers every instance of a set in one run.
//
// Reads /input/<id>/puzzle.txt (or $MAKEFUN_INPUT_DIR), writes
// /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR). All budgets are counted
// in work units (cells processed by the line DP), never in wall-clock time,
// and every heuristic — including the seeded restarts — is a pure function of
// the puzzle, so two runs on the same set write byte-identical answers.
//
// Plan: pass 1 gives every puzzle a probing search, smallest first, which
// banks the puzzles line-probing can crack. Whatever stays unsolved gets
// pass 2 attempts with different deterministic strategies (arrangement-count
// branching, randomized restarts, a row-placement engine, and the same on
// the transposed puzzle), largest first, until the shared budget is spent.
// A puzzle no attempt cracks is answered with its line-solved partial grid
// (unknown cells empty), so the entry always answers all ten instances.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { parsePuzzle, gridText, Solver, search, diveSearch, makeRng, puzzleSeed } from './solver.mjs';
import { rowSearch, transpose, transposeGrid } from './rowengine.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Total work for the whole set. One unit is one cell of one line analysis;
// the full budget measures ~18 s on a developer machine, about a third of
// the 60 s wall, leaving room for a harder set on a slower sandbox.
const TOTAL_WORK = 36_000_000;

const ids = readdirSync(I).sort();
const puzzles = new Map();
for (const id of ids) {
  puzzles.set(id, parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')));
}

const budget = { used: 0, limit: TOTAL_WORK, out: false };
const answers = new Map();
const remaining = () => TOTAL_WORK - budget.used;

const attemptSearch = (id, cfg, cap) => {
  if (answers.has(id) || remaining() <= 0) return;
  const puzzle = puzzles.get(id);
  const solver = new Solver(puzzle);
  const local = { used: 0, limit: Math.min(cap, remaining()), out: false };
  const grid = search(solver, new Int8Array(puzzle.width * puzzle.height), local, cfg);
  budget.used += local.used;
  if (grid) answers.set(id, grid);
};

const attemptDives = (id, dives, diveCap) => {
  if (answers.has(id) || remaining() <= 0) return;
  const puzzle = puzzles.get(id);
  const solver = new Solver(puzzle);
  const seed = puzzleSeed(puzzle);
  for (let d = 0; d < dives && !answers.has(id) && remaining() > 0; d++) {
    const local = { used: 0, limit: Math.min(diveCap, remaining()), out: false };
    const grid = diveSearch(solver, local, makeRng(seed + d * 7919));
    budget.used += local.used;
    if (grid) answers.set(id, grid);
  }
};

const attemptRows = (id, cap, flip) => {
  if (answers.has(id) || remaining() <= 0) return;
  const puzzle0 = puzzles.get(id);
  const puzzle = flip ? transpose(puzzle0) : puzzle0;
  const solver = new Solver(puzzle);
  const local = { used: 0, limit: Math.min(cap, remaining() * 2), out: false };
  const known = new Int8Array(puzzle.width * puzzle.height);
  const st = solver.propagate(known, local, null, null);
  let grid = st === 'solved' ? known : null;
  if (!grid && st === 'stuck') grid = rowSearch(puzzle, known, local);
  // Row-engine units (cell transitions) run several times faster than line
  // analyses; charge them at half rate against the shared budget.
  budget.used += Math.ceil(local.used / 2);
  if (grid) answers.set(id, flip ? transposeGrid(puzzle, grid) : grid);
};

// Pass 1: ascending size, probing search. Big puzzles get a smaller cap
// here; pass 2 spends the serious budget on them.
const bySize = [...ids].sort((a, b) => {
  const pa = puzzles.get(a), pb = puzzles.get(b);
  return pa.width * pa.height - pb.width * pb.height;
});
for (const id of bySize) {
  const p = puzzles.get(id);
  const cap = p.width * p.height <= 2500 ? 6_000_000 : 3_000_000;
  attemptSearch(id, { mode: 'probe', order: 'fill', placeMax: 8, probeDepth: 999, probeTrials: 1e9 }, cap);
}

// Pass 2: descending size, a portfolio of deterministic strategies.
const bigFirst = [...bySize].reverse();
for (const id of bigFirst) attemptSearch(id, { mode: 'cplace', order: 'fill', placeMax: 24, probeDepth: 0, probeTrials: 0 }, 8_000_000);
for (const id of bigFirst) attemptDives(id, 6, 1_200_000);
for (const id of bigFirst) attemptRows(id, 12_000_000, false);
for (const id of bigFirst) attemptRows(id, 12_000_000, true);
for (const id of bigFirst) attemptSearch(id, { mode: 'probe', order: 'empty', placeMax: 8, probeDepth: 999, probeTrials: 1e9 }, 8_000_000);

for (const id of ids) {
  const puzzle = puzzles.get(id);
  let grid = answers.get(id);
  if (!grid) {
    // Fallback: the line-solved partial grid, unknowns written empty.
    const solver = new Solver(puzzle);
    grid = new Int8Array(puzzle.width * puzzle.height);
    const local = { used: 0, limit: 2_000_000, out: false };
    solver.propagate(grid, local, null, null);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
