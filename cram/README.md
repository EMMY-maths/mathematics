# Misère Cram: new values for 5x8, 6x7, 4x10 and 4x11

Cram: two players take turns placing a domino (covering two adjacent empty cells) on a rectangular board.
In the misère version, the player who makes the last move LOSES.

Each board G has a misère Grundy value g-(G) (Conway): the unique n such that G plus a nim heap of size n is a
win for the second player. Value 0 means the second player wins the board alone; any other value means the
first player wins.

## Results

| Board | g- | First player | How sure |
|---|---|---|---|
| 5x8 | 3 | wins | Computed by two separately written programs (solver A twice, with different settings; solver B once) |
| 6x7 | 0 | loses | Computed by two separately written programs (solver A twice, with different settings; solver B once) |
| 4x10 | 1 | wins | Computed by two separately written programs (solver A twice; solver B once) |
| 4x11 | 1 | wins | Computed by solver A twice (move ordering on and off); not yet checked by solver B |

No published value for any of these boards was found (see [LITERATURE.md](LITERATURE.md)). The largest published
misère values stop at 3x15, 4x9, 5x7 and 6x6 (Schneider 2009; Lemoine and Viennot, 2010-2011). So these values
may be new. Nothing here is proved in Lean, and nothing is peer reviewed.

5x8 = 3 is a surprise next to 5x5 = 2, 5x6 = 1 and 5x7 = 1.

## The two programs

- [solver-a/](solver-a/) `cram.c`: win/loss search with a transposition table that stores the full key, dead-cell
  removal, folding of 2- and 3-cell regions into *1 (proved in its NOTES.md) and the board symmetries.
- [solver-b/](solver-b/) `mcram.c`: written from scratch by a separate Claude agent that was told not to read solver A.
  It is a plainer search: dead-cell removal and three mirror symmetries only, no region folding.

Both were written by Claude (Anthropic). "Separately written" means no shared code, not different authors.

## How each was tested

- Every published misère value in reach is reproduced: solver A 2x2 to 2x6, 3x3 to 3x15, 4x4 to 4x9, 5x5 to 5x7
  and 6x6; solver B 3x1 to 3x12, 4x4 to 4x9, 5x5 to 5x7 and 6x6. Solver B's test list also has 3x13 to 3x15, which hit its 2-minute test limit (marked TIMEOUT in
  [solver-b/tests-out.txt](solver-b/tests-out.txt); not wrong answers).
- Both reproduce the published normal-play values when switched to the normal rule.
- Planted faults are caught: the normal-play end rule in the misère solver breaks the misère table at once in both
  programs; solver A's brute-force oracle catches a deliberately wrong reduction (583 mismatches in 2000 boards).
- Solver A: 5x8 and 4x10 each run twice from empty tables, with and without move ordering. Solver B: symmetry on
  and off give the same values on small boards.

## Raw output

[runs/](runs/): `r58a.out`, `r58b.out` (solver A, 5x8, two settings), `r67a.out`, `r67b.out` (solver A, 6x7, two settings), `r410.out` (solver A, 4x10),
`run-5x8.txt`, `run-6x7.txt`, `run-4x10.txt` (solver B), `r411b.out` (solver A, 4x11, ordering off; the ordering-on run left only its checkpoint `ck411.txt`), and the checkpoint files `ck*.txt`
(one line per solved position near the root: board key in hex, heap field, 1 if the player to move wins). Times are on one CPU thread of a laptop.

| Run | Nodes | Time |
|---|---|---|
| 5x8, solver A, move ordering on | 338 M | 2,601 s |
| 5x8, solver A, ordering off | 794 M | 2,953 s |
| 5x8, solver B | 44.8 G | 11,039 s |
| 6x7, solver A, ordering on / off | 29.3 M / 35.9 M | 91 s / 109 s |
| 6x7, solver B | 14.7 G | 2,742 s |
| 4x10, solver A, ordering on / off | 12.0 M / 28.4 M | 46 s / 95 s |
| 4x10, solver B | | 1,506 s |
| 4x11, solver A, ordering on | 185.8 M | 553 s |
| 4x11, solver A, ordering off | 571.8 M | 1,792 s |

## Winning first moves for 5x8 (solver A only)

Solver A found two first moves that leave a second-player win (board key as in the checkpoint files), each
re-proved by a fresh solver-A run with the other setting ([runs/v1.out](runs/v1.out), [runs/v2.out](runs/v2.out)):
a vertical domino in a corner along a 5-cell side (key `7f7fffffff`), and a vertical domino on a 5-cell edge in
rows 3-4 (key `ff7f7fffff`). Solver B confirmed the value 3, not these moves.

## Run it

```
gcc -O2 -o cram solver-a/cram.c                # boards up to 8x8
gcc -O2 -DS=16 -o cram16 solver-a/cram.c       # up to 4 rows x 16 columns
./cram 5 8 -tt 28                              # columns, rows; table of 2^28 entries (4 GB)
./cram16 10 4 -tt 27
gcc -O2 -o mcram solver-b/mcram.c
./mcram 5 8 10 28                              # rows, columns, largest heap, log2 table size
sh solver-b/tests.sh ./mcram
```

5x8 needs about 4 GB of memory and 45 minutes (solver A) or 3 hours (solver B).
