# Method lessons from Askianakis, arXiv 2612.00887 (read 28 Dec 2026 via HTML, ~80k of 150k chars verbatim)

Paper: a historical/provenance analysis of the Alpoge-Claude Lean proof (RH and GRH for Dirichlet L-functions,
public release 20 Nov 2026, 175,187 files). It does not judge correctness; it cites independent checks.

What was recombined: Behrend's 1946 sphere construction (additive combinatorics) reused as an arithmetic "host";
Alon-Shapira's graph slope-set lemma moved to integer sets; Taylor-Wiles / Harris-Kudla common hosts; Stepanov's
multiplicity method (finite fields); Bost heights; Landau / Kaczorowski-Pintz sign arguments.

Lessons for the EL work, my adaptation:
1. Transplant across fields. Old tools from a distant field did the key work. For EL: fibres of H_r mod p and
   their gaps are an additive-combinatorics object; check Behrend-type and Szemeredi-type set tools, and Stepanov's
   method (already the source of the best fixed-p root bounds for sparse polynomials), against the 3/5 barrier.
2. Joint hypotheses. "No single object works for both": one host and one scale must serve both estimates at once.
   For the twisted dial S_n(a): the parameter value that makes a step easy must also keep the other step true.
3. Check every instance. One attractive example does not discharge the rest: do not let 1381 stand for all primes,
   or one small p stand for the general law.
4. Sign matters. A bound on a size says nothing about the sign; a contradiction needs an excursion in the right direction.
5. The human gap was in the compatibility of inputs, not in local steps: when a route stalls, ask which two
   ingredients cannot be made to hold together, not which single lemma is weak.
Unverified (summary only): exact attribution of ideas between Alpoge and Claude beyond the Behrend choice and the
theta-chain length suggestion.

## Full read by me (28 Dec 2026, main text pages 1-16 of the arXiv PDF; references and appendices skimmed only)
Corrections and additions to the agent's half-read:
- Scale: 175,187 files, 17,374,215 lines; 807,003 declarations upstream of the five conclusions. The study audits
  58 selected proof operations: every one uses an earlier technique; 48 have an earlier use of the whole move;
  7 more follow from combining earlier pieces; the rest are open junctions.
- The end-to-end human reconstruction is still CONDITIONAL on one shared weighted prime-power estimate that no
  earlier work supplies at full strength. Formal validity rests on independent Lean checks (Sutherland), not on
  this paper.
- Claude's documented contribution: proposing a theta chain of length about sqrt(X) for a von Mangoldt sum of
  length X, i.e. a Stepanov-style balance of two competing costs (x/m against m/delta), chosen by equating them.
- Lemma 1 trick: |T(t)| + S <= 2 * integral of max(g,0) w, from |g| + g = 2 max(g,0): a one-sided (upper) bound on
  g controls both a complex moment and a real one. Only positive excursions contradict an upper bound.
- Obligation-graph criterion (Sec. 8.1): correct local derivations do not certify completeness; close a route only
  when every residual hypothesis is discharged or explicitly assumed; batch repeated instances but check each
  substitution.
- Their recommended record-keeping (Sec. 9) matches ours: keep negative comparisons, record exactly which sign,
  quantifier or object breaks an identification, and record search scope when nothing is found.

## What this changes for the EL work
- Stepanov's square-root balance is the concrete candidate tool: an auxiliary polynomial vanishing to high order m
  at every point of a fibre, with m chosen to balance two costs. Obstacle to check first: Stepanov needs the
  function to satisfy a differential or difference equation with polynomial coefficients; H_r satisfies the
  difference equation H_(r+1) - H_r = 1/(r+1), and Fermat quotients (where Heath-Brown applied Stepanov) are linked
  to harmonic numbers mod p by Lerch-type formulas. Literature check queued: Stepanov / Heath-Brown method for
  harmonic numbers or Fermat quotients in short intervals.
- Quantifier discipline for the 3/5 write-up: D and K are chosen per dyadic range P, before the primes; the
  bad-prime count holds for every such P. Recorded so the write-up states the order explicitly.
