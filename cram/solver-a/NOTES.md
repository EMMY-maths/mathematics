# Solver A (cram.c): what it does and why it is sound

Build: `gcc -O2 -o cram cram.c` (boards up to 8x8) or `gcc -O2 -DS=16 -o cram16 cram.c`
(up to 4 rows x 16 columns). Run: `./cram COLUMNS ROWS [-noorder] [-tt LOG2] [-ck FILE]`,
for example `./cram 5 8 -tt 28`. The runs used one thread, nice 19, in a Docker container with no network.

## Definitions

- Misère play: a player with no move WINS (the last mover loses).
- Conway's misère Grundy value g-(G): g-(0) = 1; otherwise mex of g- over options.
  Fact used: g-(G) = n exactly when G + *n is a misère P-position (second player wins).
  The solver computes g- as the least n with G + *n a P-position. Published tables
  (Schneider, Glop) use this value; value 0 = second player wins.

## The search

Plain win/loss negamax with a transposition table. A position is
(free cells, nim heap *n, p copies of *1 with p in {0,1}). Before each probe:

1. Delete cells with no free neighbour: no domino can ever use them, so the game
   tree is unchanged.
2. A connected region of 2 or 3 cells has game tree exactly *1 (every domino
   leaves only dead cells). Delete it and toggle p. Regions are independent, so
   this is exact provided *1 + *1 = 0 in misère play (below).
3. (n, p): *1 + *1 = 0 gives p mod 2; if n <= 1 then heap n plus p*1 is folded
   into one heap of size n xor p (for n = 0 that is literally *1; for n = 1 and
   p = 1 it is *1+*1 = 0). p is kept separately when n >= 2.
4. Canonical key: the board after the 8 symmetries of the 8x8 frame, each shifted
   to the top-left corner; the minimum bitboard. The key is exact (the full
   64-bit board plus n and p), so there are no hash-collision errors.
5. Empty board: the heaps {n, p*1} are solved by the misère-nim rule (if every
   heap <= 1, mover wins iff the number of 1-heaps is even; else iff xor != 0).

Children are all probed in the table first (any known P child = win). Then
unknown children are searched, fewest opponent moves first.

No XOR of values across regions is used in misère mode (that is wrong; see tests).

### Proof that * + * = 0 in misère play

Claim: for every impartial game X, X + * + * has the same misère outcome as X.
Induction on X.
- X is P (so X has an option; a terminal game is N in misère). Options of
  X + * + * are X' + * + * (each X' is N, so by induction these are N) and
  X + *. X + * is N: the mover takes the * and leaves X, a P-position. So every
  option is N, hence X + * + * is P.
- X is N. If X is terminal, X + * + * = * + * is N (mover takes one *, the
  opponent must take the last one and loses). Otherwise X has a P-option X'; by
  induction X' + * + * is P, so X + * + * is N.
Since the equality holds for all X, * + * is misère-equivalent to 0, and
sums with it can be replaced. (Also in Siegel, *Combinatorial Game Theory*,
and standard in misère theory.)

## Limits (shortcut notes)

- Default build: boards fit an 8x8 frame (8 symmetries). `gcc -DS=16` build:
  up to 4 rows x 16 columns (4 symmetries), used for 3x9-3x15, 4x9-4x11.
  5x9 and 6x9 need a 128-bit board.
- Regions larger than 3 cells are not canonicalised separately (only the whole
  board is). Per-region canonical multisets and always folding p are the next
  speed-ups.
- Single thread.
- Checkpoint: positions solved at depth <= 2 are appended to the `-ck` file (see `../runs/ck*.txt`) and
  reloaded (pinned) on restart; every run stops itself at `-secs` or when the `-stop` file exists.
