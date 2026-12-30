# Outputs of the EL scripts

Each file, the script that made it, and its status. Commands run from `el/` with Python 3.12. Times are from a
laptop and only a rough guide.

| File | Made by | What it is |
|---|---|---|
| levels-83.txt, levels-127.txt, levels-397.txt, levels-range.txt | `levels.py` | Generation sizes of family trees. 83 finished (depth 338). 397 stopped at depth 385 (|J_397| >= 74,784) |
| merge-11.txt, merge-83.txt, merge-127.txt | `merge.py` | State-merging test (a dead end, see DEAD-ENDS) |
| pairs11.svg, pairs127.svg | `pairs.py` | Pictures of members as (position, state) pairs, with the rank correlation |
| twintree-small.txt (p = 3..13), twintree2.txt (p = 17..31) | `twins/twintree.py P R` | All 148 twin families, finished sizes |
| twintree.txt | `twins/twintree.py` | Four early single runs; superseded by the two files above |
| dial2.txt, dial3.txt | `twins/dial.py P L` | Twin families level by level, after the 29 Dec fix (sum from k = 0) |
| dial.txt, dial-big.txt | an earlier `dial.py` | **Superseded and wrong** for r >= 1 (summed from k = 1); kept as a dead end |
| tsum.txt | `../tsum.py` | Sum over primes of T_p(D), compared with D^4 (3/5 bound work) |
| expA-1e5.txt | `../expA.py 100000 200` | First-moment experiment for T_p(D) |
| expB.txt | `../expB.py` | Where the size of log|Res(f_d', f_e')| comes from |
| el-84.txt | not kept | Per-prime family data for primes from 89; the columns are not documented and the script was not kept, so it is not reproducible here |
| explainer.html | written by an AI model | A plain-language picture of the EL work. A snapshot of 27 Dec 2026; [../../FINDINGS.md](../../FINDINGS.md) is authoritative |

Files in `el/` itself:
- bigtable-3e6.txt: `bigtable.py` (needs numba), about 1.7 hours.
- fiber-60000.txt: `fiber.py`.
- depth-run.txt and depth-run2.txt: `levels.py` over ranges of primes.
- p397.txt: the early 397 run that stopped at 10 million checks.
- sweep-*.txt: `sweep.py`.
- irr.txt: irregular-prime flags with family sizes. Its script was not kept, so it is not reproducible here.
