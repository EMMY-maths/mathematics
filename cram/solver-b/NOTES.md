# Solver B (mcram.c): a separately written check (1 Jan 2027)

Written from scratch by a separate Claude agent that was told not to read solver A and reports that it did not (no shared code).
Build: `gcc -O2 -o mcram mcram.c`. Run: `./mcram ROWS COLUMNS NMAX [LOG2_TABLE] [nosym]`, for example `./mcram 5 8 10 28`.
Tests: `sh tests.sh ./mcram`.

## Solver (mcram.c)
State: (set B of empty cells, nim heap n). Move: cover two orthogonally adjacent empty cells, or lower n to any k < n.
Misère rule: a player with no move wins. win(B, n) = (no move at all) or (some move leads to a position that is not a win).
Misère value of a board G = least n with win(G, n) false. It is unique: if G+*k is P and n > k, then G+*n moves to G+*k, so G+*n is N.
So the program tests n = 0, 1, 2, ... and stops at the first P.

Bitboard with row stride C+1; the padding column is never set, so shifts by 1 cannot wrap between rows.
Transposition table: 4-way buckets, full key stored (board bits + heap), so a hit is never a collision. Lossy replacement only costs time.

## Simplifications used, with proofs
1. Dead cells removed. A cell with no empty orthogonal neighbour can never be covered again (cells only become
   covered, never empty). Removing it leaves the set of legal move sequences unchanged, so the game tree is identical.
2. Board symmetry (left-right mirror, top-bottom mirror, 180 degree turn). Each maps the rectangle onto itself and
   adjacent cells to adjacent cells, so it maps moves to moves bijectively; the game trees are isomorphic and
   the outcome of (B, n) equals that of (image of B, n). The program stores the smallest image. Transpose is not used.
No other simplification (no splitting into components: misère sums do not decompose by Grundy values).

## Tests
- tests.sh: published misère values (Schneider 2009, Lemoine-Viennot 2010/11):
  3x1..3x15 (3x13..3x15 hit the 2-minute limit, see below), 4x4..4x9, 5x5, 5x6, 5x7, 6x6. Output in tests-out.txt.
- Planted fault: mcram_fault (compiled with -DFAULT) uses the normal-play terminal rule. It must fail the table.
- nosym mode (symmetry off) re-runs a subset to check the symmetry code.

## Results so far
- Test table (tests-out.txt, TT 2^24): 22/22 in scope match. 3x13, 3x14, 3x15 went over the 2-minute limit (not run, not failures).
- nosym re-runs of 4x6, 5x5, 3x8 give the same values (0, 2, 0).
- Planted fault (mcram_fault, normal-play terminal rule): breaks the misère table at once (3x1 gives 1, expected 0;
  3x3 gives 0, expected 1; 4x5 gives 2, expected 0; 5x5 gives 0, expected 2). It reproduces the published
  NORMAL-play values instead (3x6=4, 4x5=2, 4x7=3, 5x5=0, 5x6=2), which also exercises the heap code up to *3.
- Timing, one thread: 5x6 2.2 s, 5x7 72.8 s (TT 2^24) / 44.3 s (2^25), 4x9 96.8 s (2^24).
- Big runs (table 2^28, 4 GB memory cap, 4 h time limit): output in ../runs/run-4x10.txt, ../runs/run-5x8.txt.

## Big-run results (1 Jan 2027, one thread, table 2^28 entries, Docker container with no network, 1 CPU, 4 GB)
- 4x10: +*0 N (99.8 s), +*1 P (1505.7 s total). Misère value 1. Agrees with the first solver.
- 5x8: +*0 N (104 s), +*1 N (985 s), +*2 N (2323 s), +*3 P (11039 s total, 4.48e10 nodes). Misère value 3.
  Agrees with the first solver. Both runs exit=0 inside the 4 h timeout. Raw output: ../runs/run-4x10.txt, ../runs/run-5x8.txt.
- Status: computed by two independently written programs (this one: plain search, no region folding).
  Not Lean-checked. No published value found to compare (../LITERATURE.md).
