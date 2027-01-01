# p = 1381: predict, then check (started 1 Jan 2027)

Working notes on the Eswarathasan-Levine tree of p = 1381. The `.rec` tree files are not published (pickles; rerun tree.py to make them).
Labels as in the repo's FINDINGS.md: proved, computed, heuristic.

## What is known before we start

- CCG 2025 (arXiv:2503.15714): |J_1381| >= 7,521,563, stopped at level 3800; at level 1663 there are 2501
  members but only one has descendants at level 3800.
- Computed now (fibres of r -> H_r mod 1381): 3 roots (1380 and one mirror pair). Children per member, with h
  uniform: mean 1, variance 2.048, P(no children) = 0.606, maximum 10. Child counts are even except for one
  value of h (the fibre holding the mirror fixed point r = 690). Size-biased mean E[Z^2]/E[Z] = 3.048.

## Predictions, written before computing (branching model: h uniform and fresh at each member)

Check 1 (which branches carry the depth).
- The branch that survives longest is a random member; no residue class of r, no fibre and no mirror side is
  preferred, except through size bias: a member with c children survives L more levels with probability about
  c * 2/(sigma^2 L). So ancestors of deep members have about 3.05 children on average (size-biased), not 1.
- In a mirror pair (pm + r, pm + p-1-r), each twin carries the deep line with probability 1/2; both carrying it
  is rare. Twins do not share a state: H(p-1-r) = H(r) + p H2(r) (mod p^2), so their next digits differ.
- The CCG count is consistent with the model: 2501 members at level 1663, each surviving 2137 more levels with
  probability about 2/(2.05 x 2137) = 0.00046, gives 1.14 expected survivors. One is what the model expects.

Check 2 (periodicity along the deepest branch).
- The r digits along the deepest line look i.i.d. (each drawn from the fibre of -h), with autocorrelation
  inside +-2/sqrt(L). No period. Repeats of h along a line of length L: about L^2/(2p), by chance only.
  Repeats of the triple (h, h2, r) that the step rule uses: about L^2/(2p^3), so essentially none.
- No exact cycle: a self-reproducing state would need x and n to match in every p-adic digit; the model gives
  this probability 0. Any claimed cycle is checked twice with independent exact code before it is believed.
- Nothing shrinks. Digits of x stay uniform; extinction is a chance event, not a slow decay.

Check 3 (the end of the deepest branch).
- A line ends when every living member's h lands in the empty-fibre set (60.6% of residues). This is a local,
  one-digit event; earlier digits give no warning.
- For 1381 itself the end is beyond level 3800 (CCG). With a critical tree alive at 3800, the chance of still
  being alive at 3800 + k is about 3800/(3800 + k): median extinction level near 7600, heavy tail. So "compute the
  end directly" is predicted to be out of reach by plain search, and the model gives no shortcut.

## Code and its checks (1 Jan 2027)

- `tree.py`: level-by-level tree, children found from the fibre of -h (no search over all p values), precision
  falling one p-adic digit per level, exact modular integers. Self-test: equals el.J exactly for
  p = 3, 5, 7, 11, 13, 17, 19, 23, 29, 31. J_83 rebuilt: 43,038 members, depth 338, every level count equal to
  `../out/levels-83.txt` and to the published |J_83|. For 1381 the first 22 level counts equal those of the
  repo's levels.py, which tests all 1381 children of every member by a different code path. Computed.
- `analyze.py`: checks 1-3 on a stored tree; it also asserts the child-count rule on every member.
- `verify_line.py`: recomputes every member of the deepest line with el.py's own recursion.
- Cost: precision must cover the target depth from the start, so a run to depth D costs roughly D^3.6.
  Depth 300 took 9 minutes; depth 3800 (CCG's horizon) is out of reach for this Python code.

## Results

### A side result: when twins share a state (proved, by hand from the mod p^2 step rule; computed)
From H*(pm+r) = H_r - p m H2_r (mod p^2) and H_(p-1-r) = H_r + p H2_r, H2_(p-1-r) = -H2_r, the twins
pm+r and pm+p-1-r have equal h exactly when H2_r = 0 (mod p) or m = (p-1)/2 (mod p), that is, the parent's
last digit is the mirror midpoint. Checked in both directions on every twin pair: 817 of 817 for p = 83,
73 of 73 for 1381 (depth 300). So my prediction "twins never share a state" was wrong in this narrow case.
This is a direct consequence of the known step rule, probably known; not found in EL 1991 or Boyd 1994.

### Check 1: which branches carry the depth (computed; 1381 to depth 300, 83 complete)
- Prediction held. The surviving line starts at root 1380 (= p-1) and is a single spine for levels 1-76; below
  that the extra lines are the horizon effect. No preference for mirror side (alive: 1769 high, 1711 low, 3 mid),
  for r mod 2, 3, 4 or 5, or for twin side (one twin alive 2452 times, both 514, near the horizon).
- Size bias, as predicted: members with a descendant at the horizon have 3.052 children on average
  (model 3.048); all members 1.007. For 83: 2.231 against 2.229.
- The CCG figure (2501 members at level 1663, one survivor to 3800) fits the model: about 1.14 expected. Heuristic.

### Check 2: periodicity along the deepest line (computed)
- No period in r. Autocorrelations of r and h at lags 1-5 inside +-2/sqrt(L) (1381: largest 0.063, band 0.115;
  83: -0.109 at the band edge).
- Repeated h values: 80 along the 301-level line, against 77.8 for size-biased h (30.5 for uniform h). 83: 298
  against 299.0. The uniform-h prediction in the notes above was wrong; the size-biased one fits.
- Repeated (h, h2, r) triples: 0 for 1381; 1 for 83 (positions 272 and 291), and the lines part after one step.
  No self-reproducing state, nothing shrinking. No counterexample candidate, so no second exact check was needed.

### Check 3: the end
- 83 (complete): the last two members (level 338) both have h in the empty-fibre set, as the rule requires.
- 1381: not computed. CCG's horizon is 3800; this code reaches about depth 500 in an hour, and cost grows about
  as D^3.6. The model predicts extinction near level 7600 (median), heavy-tailed. Heuristic.

### Not done
- Depth 520 run of 1381: stopped for the processor limit before it finished (no resume: the record keeps only
  x mod p^3). `out1381-520.rec` holds the levels written before the stop. Left for later, with fewer workers.
- `verify_line.py`: the deepest lines match el.py's own recursion with 0 mismatches: p = 83, 337 members; p = 1381,
  300 members, the last with 946 decimal digits (verify-300.txt). Computed.
- No second opinion from another model.
- Twin rule: Boyd 1994 states only the mod p mirror symmetry H_(p-1-k) = H_k (mod p), and Eswarathasan-Levine 1991
  only its consequence (5.8). The mod p^2 condition for twins to share a state was not found in either; no wider
  search. Probably known to specialists.
