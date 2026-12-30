# Dead ends, failures and corrections (Eswarathasan-Levine work)

Kept on purpose: what was tried, why it failed, and where the evidence is. Details in NOTES.md. All dates are 2026.

| Date | Idea | Outcome | Evidence |
|---|---|---|---|
| 27-28 Dec | Strassmann / Newton polygon on the whole 1381 tree | Flawed: infinite branch does not converge in Z_p; Strassmann needs a disc, not a tree; slope sign error | NOTES "Two independent AI reviews" |
| 28 Dec | "1381 is a rare outlier" | Wrong framing: all 1,944 primes up to 16,843 tested (CCG 2025), one giant is expected; depth is ~1-in-12 under the model | NOTES "Depth test for 1381" |
| 28 Dec | "Mean 0.999 = critical" as evidence | Circular: finished-tree identity | NOTES "Two independent AI reviews" |
| 28 Dec | Equal conditional means as proof of mixing | Not mixing | NOTES "Two independent AI reviews" |
| 28 Dec | Better resultant heights to beat 3/5 | Resultants look full size (ratio rising to ~0.5 at e=14); constant gain only | res_height.py |
| 28 Dec | Cleverer triple counting to beat 3/5 | An AI review: convexity gives 3/5 again, a barrier of the method (heuristic) | AI review (not published, so not checkable here) |
| 28 Dec | State merging (members collapse into few types) | No collapse: distinct/members ~1.0 at needed precision (p=11,127,83); each generation uses one digit of H_n/p and of n | merge.py, out/merge-*.txt |
| 28 Dec | Irregular primes have bigger families | Medians 17 vs 15; giants 83,127,397 Bernoulli-regular | irr.txt; NOTES "Depth test for 1381" (traits) |
| 28 Dec | Factor structure of p-1 shapes family size | All Spearman rho inside 95% shuffle band (n=149) | NOTES "phi(p-1) test" |
| 28 Dec | Decimal/hex curios, Collatz path of 1381 | Not relevant: EL lives in base p; Collatz is a different rule (and the "merges at 73" claim was wrong: first shared value 94) | NOTES "EL-Collatz search" |
| 28 Dec | Composites, reversed digit order | Composites split into prime powers; reversed order loses continuity | Quick checks; no script kept |
| 28 Dec | Polynomial twin, literature | Not found (bounded search); needs a digit order; parked | NOTES |
| 29 Dec | Beat theta = 4 by choosing the pair in each triple cleverly, by middle-point eliminants, by reshaping the region of gap shapes, or by longer tuples | Demoted, not proved impossible: one AI review argued all give D^4 or worse; a second AI review rates these arguments heuristic (the middle-point divisibility claim has a gap) | AI reviews (not published, so not checkable here); identity checked in ident.py |
| 29 Dec | Large sieve (Garaev) or Stepanov to pass 3/5 | Demoted: no subgroup/closure for large sieve; no differential equation for Stepanov | AI review (not published, so not checkable here) |
| 29 Dec | Dial twins summed from k=1 | Wrong for r>=1: the self-similar twin needs the k=0 term 1/a; dial.txt and dial-big.txt superseded by dial2.txt | Corrected |
| 29 Dec | Twin-vs-model comparison read roots from cut-off output | Biased: big families skipped; rerun with roots computed directly | Corrected |
