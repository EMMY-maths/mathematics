# Generalized Eswarathasan-Levine sets: literature (27 Dec 2026)

Web only. "Read" = full text checked.

## 1. J_p^(s), s >= 2

- **Altuntas, C., "On the p-adic valuation of generalized harmonic numbers", Bull. Korean Math. Soc. 60(4) (2023) 933-955, doi:10.4134/BKMS.b220399** (read). https://bkms.kms.or.kr/journal/view.html?uid=3448
  - Defines J(p,s) = {n : p | numerator of H_n^(s)}.
  - Thm A: J_{p,s}(x) <= 3 x^{2/3 + 1/(25 log p) + log s/(3 log p) + log s/(3 log x)}. So J(p,s) has density 0 if p > s e^{3/25}. Method: extends Wu-Chen.
  - Thm B: take s >= 2 with (p-1) not dividing s. If v_p(H_r^(s)) <= s-1 for all r <= p-1, then J(p,s) is a subset of {1..p-1}, so it is finite.
  - Failure of the Thm B condition is tied to irregular primes, and for s=2 to p | E_{p-3}. General finiteness is open.
- **Zhao, J., "Finiteness of p-divisible sets of multiple harmonic sums", arXiv:math/0303043, Ann. Sci. Math. Quebec 2012** (read via ar5iv). Sources disagree on volume and pages. Depth 1 is H_n^(s).
  - Conj. 1.2: J(s|p) is finite for all s and p.
  - Prop. 3.9: finite for p = 2, 3, 5, 7 and all s.
  - Prop. 3.11: finite for p <= 3001 and 2 <= s <= 300 (computation).
  - Conj. 1.5: for s >= 2, a proportion 1/sqrt(e) of primes have only the "reserved" elements.
- **Kamano, K., "On 3-adic valuations of generalized harmonic numbers", Integers 11 (2011) #A69** (de Gruyter lists 12 (2012) 311-319). https://www.degruyterbrill.com/document/doi/10.1515/integ.2011.110/html (abstract). v_3(H_n^(m)) and the alternating analogue are fixed by the base-3 digits of n. Only p = 3.
- **Lengyel, J. Number Theory 148 (2015)**, and **Leonetti & Sanna, Acta Math. Hungar. 151 (2017) 217-231, arXiv:1605.07424**. Both concern H(n,k) = s(n+1,k+1)/n! (symmetric sums), not H_n^(s). Proved: v_p(H(n,k)) >= -k log_p n + O_k(1). Neither has a J_p finiteness result.
- **Contrast: Goral & Sertbas, Acta Math. Hungar. 154 (2018) 147-186.** For hyperharmonic numbers the J_p analogue is proved **infinite** in some cases.

## 2. Alternating, skew or signed

- No paper on finiteness of J_p^alt (not found).
- Kamano gives 3-adic values only.
- OEIS A334981 (https://oeis.org/A334981) has a comment conjecturing that no (k, p) has v_p(H'_k) >= 4.

## 3. Best proved size of J_p

- **Sanna, C., J. Number Theory 166 (2016) 41-46, doi:10.1016/j.jnt.2016.02.020** (read). https://iris.unito.it/bitstream/2318/1622121/1/padicharm.pdf
  - #J_p(x) < 129 p^{2/3} x^{0.765}, so J_p has density 0.
  - v_p(H_n) = -floor(log_p n) on a set of logarithmic density > 0.273.
  - Method, part 1, the p-adic tree: if pn+r is in J_p, then n is in J_p.
  - Method, part 2, a short-interval lemma: #(J_p ∩ [x, x+y]) < 3y^{2/3}/2 + 1 for y < p. It is proved by counting roots mod p of polynomials.
- **Wu, B.-L. & Chen, Y.-G., J. Number Theory 175 (2017) 66-86, doi:10.1016/j.jnt.2016.11.027.** #J_p(x) <= 3 x^{2/3 + 1/(25 log p)}. This is the best found. Method not read.
- **Carofiglio, Cherubini & Gambini, Bull. Aust. Math. Soc. 113 (2026) 15-25, arXiv:2503.15714 (2025)** (read).
  - J_p is finite for all p <= 16843 except possibly p = 1381. Elements still appear up to 13813800.
  - There is no v_p(H_n) >= 4 for those p.
- Boyd 1994 covered p <= 547 except 83, 127, 397. There is no general finiteness proof.

## 4. Why the sets die out

- **Boyd, D. W., Experiment. Math. 3(4) (1994) 287-302**, http://projecteuclid.org/euclid.em/1048515811 . Read only through quotes by Sanna and Carofiglio et al.
  - Model: a **Galton-Watson branching process** on the p-adic tree. Node n has children pn+r, and each survives with chance about 1/p. That makes the process critical, so it dies out with probability 1.
  - Predicted size: #J_p = O(p^2 (log log p)^{2+eps}). Infinitely many p have #J_p >= p^2 (log log p)^2.
  - Other predictions: harmonic primes have density 1/e, and v_p(H_n) >= 5 never occurs.
  - Boyd Prop. 3.3: J_p is finite if and only if v_p(H_n) -> -infinity.
- **Zhao, Section 5**: the same critical Galton-Watson argument for multiple harmonic sums (mean offspring 2q + 1/p = 1).
- Boyd's own remarks on generalizations: not seen, because the PDF did not load.
