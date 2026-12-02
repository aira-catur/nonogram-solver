# Nonogram Solver — make.fun `nonogram-solver-01`

A nonogram (paint-by-numbers) solver for the make.fun bounty
[nonogram-solver-01-run-20261202](https://make.fun/c/nonogram-solver-01-run-20261202).
One run answers all 10 instances of a set: it reads `/input/<id>/puzzle.txt`
and writes `/output/<id>/solution.txt` for each.

## Approach

- **Exact line solving.** Each row and column is analysed with a
  forward/backward automaton DP over its clue blocks, yielding every cell
  that has the same value in all arrangements of that line. Iterated to a
  fixed point, this is the strongest deduction line logic alone can make.
- **Probing search.** A depth-first search whose nodes run full probing:
  every unknown cell is tried both ways under propagation; contradictions
  rule values out and the two trials' agreements are merged in. Branching
  follows the cell whose trials determined the most.
- **A portfolio for the largest tier.** Puzzles that probing cannot crack
  get further deterministic attempts: branching on the line with the fewest
  arrangements (exact arrangement counting by DP), seeded randomized
  restarts, a row-placement engine with per-column feasibility tables, and
  the same strategies on the transposed puzzle.
- **Always answers.** A puzzle no attempt solves is answered with its
  line-solved partial grid (unknown cells empty), so all 10 instances are
  always answered in format.

All search budgets are counted in work units (cells processed by the line
DP), never in wall-clock time, and the restarts are seeded from the puzzle's
clues — so two executions on the same set produce byte-identical output, as
the harness requires.

## Layout

- `main.ts` — entry point: reads the set, runs the passes, writes answers.
- `solver.mjs` — line DP, propagation, probing, counting and restart search.
- `rowengine.mjs` — the row-placement engine with column feasibility tables.

## Local run

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=<set>/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22, no dependencies.

## Licence

MIT — see `LICENSE`.
