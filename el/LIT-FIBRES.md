# Literature: fibres of H_r mod p (r = 0..p-1)

Searched 27 Dec 2026 with web search tools. Not read: the erdosproblems.com forum thread for problem 291 (it could not be fetched then; it was read on 28 Dec, see LIT-UNCLEAR.md). Springer full texts are paywalled; only abstracts and reviews were read.

## 1. Upper bounds on M_p = max_c #{r < p : H_r = c}

- **Sanna**, "On the p-adic valuation of harmonic numbers", J. Number Theory 166 (2016) 41-46, Lemma 2.2. Open copy: https://iris.unito.it/bitstream/2318/1622121/1/padicharm.pdf . Statement: for 1 <= y < p, #(J_p ∩ [x, x+y]) < (3/2) y^{2/3} + 1. Proof: gaps d_i between consecutive solutions are roots of f_d'(X), where f_d = (X+1)...(X+d), so at most d-1 gaps equal d. Then balance at z = y^{1/3}. The proof never uses c = 0, so it holds for every fibre: M_p < (3/2) p^{2/3} + 1.
- **Wu & Chen**, "On certain properties of harmonic numbers", J. Number Theory 175 (2017) 66-86, Lemma 2.4. They found the same p^{2/3} bound independently. Sanna confirms this on the Erdős #291 thread (https://www.erdosproblems.com/forum/thread/291, seen only as a search snippet). His comment there calls c·p^{2/3}, c = 3^{2/3}/2, "the" bound for #{k < p : p | H_k}. Wu-Chen's global J_p(x) <= 3x^{2/3+1/(25 log p)} improves the x-exponent, not the in-block count.
- **Same exponent for factorials**: Garaev, Luca, Shparlinski, Trans. AMS 356 (2004) 5089-5102, Theorem 12 (https://arxiv.org/abs/math/0403422): max_a #{H < n <= H+N : n! = a} << N^{2/3}. It uses the same polynomial-gap argument.
- **Better than p^{2/3} (p^{1/2}, p^{o(1)}, log p): not found**, neither for H_r nor for n!.

## 2. Value set and equidistribution

- **Garaev, Luca, Shparlinski**, "Distribution of harmonic sums and Bernoulli polynomials modulo a prime", Math. Z. 253 (2006) 855-865, doi:10.1007/s00209-006-0939-5 (abstract only). They give nontrivial exponential-sum bounds for H_s(n) mod p. Consequence: {H_s(n) : n < p^{1/2+ε}} is uniformly distributed mod p. Also, every residue is H_s(n_1)+...+H_s(n_7) with max n_i << p^{1/2+ε}.
- **García**, Bol. Soc. Mat. Mexicana (3) 14 (2008) 165-175 (https://smm.org.mx/smmv2/images/boletin_anterior/v14/n2.pdf), Lemma 2.3. Statement: the number of solutions of Σ_{i<=k} H_s(n_i) = Σ_{i>k} H_s(n_i), with L < n_i <= L+N, is << N^{2k-1+2^{-k}}. For k = 1, #{(n_1,n_2) : H(n_1) = H(n_2)} << N^{3/2}. Two consequences by our own deduction, not stated in the paper: Σ_c m_c^2 << p^{3/2}, so H_r takes >> p^{1/2} distinct values; and M_p << p^{3/4}, weaker than Sanna.
- **Exact count of distinct values**: not found. Compare n! mod p, where >= (√2+o(1))√p distinct values is the best known: Grebennikov, Sagdeev, et al., https://arxiv.org/abs/2204.01153 .
- **Erdős-Graham, sums of 1/x_i with distinct x_i**: Shparlinski, Arch. Math. 78 (2002) 445-448 shows every c mod p is a sum of k(ε) distinct reciprocals 1/x_i with x_i <= p^ε. Glibichuk (2006, zbMATH 1129.11004) reduces k to O(ε^{-2}). These results are about representability, not about consecutive sums.

## 3. Short consecutive sums Σ_{k=a+1}^{a+d} 1/k = 0

- The only bound found is the trivial one used by Sanna: for fixed d, at most d-1 values of a, since Σ 1/(X+k) = f_d'/f_d.
- Related tools found, none applied to consecutive sums:
  - Heath-Brown (1978) energy bound: E^inv(n) <= (n^{7/2}/p^{1/2} + n^2) p^{o(1)}, cited in https://arxiv.org/abs/2112.02257 .
  - Bourgain & Garaev, Izv. Math. 78 (2014) 656-707, on sumsets of reciprocals of an interval: https://arxiv.org/abs/1211.4184 .
  - Garaev & Shparlinski, https://arxiv.org/abs/2304.07953 .
- A bound on #{(a,d)} beyond the trivial one: **not found**.

## 4. Numerics and conjectures on M_p

- **Boyd**, Experimental Math. 3 (1994) 287-302 (https://projecteuclid.org/journals/experimental-mathematics/volume-3/issue-4/A-p-adic-study-of-the-partial-sums-of-the/em/1048515811.pdf). His model assumes R = {H_k mod p} is random, apart from the symmetry H_{p-1-k} = H_k. That symmetry forces every fibre to have even size, except the fibre of H_{(p-1)/2}. This explains why M_p >= 2.
- Carofiglio, Cherubini, Gambini (https://arxiv.org/abs/2503.15714) rely on the same randomness assumption and give no fibre statistics.
- **No one found who computed M_p or conjectured O(log p) or p^{o(1)}.**
- Our own heuristic, not from the literature: (p+1)/2 random values in p classes give a largest fibre of about log p / log log p, doubled by the symmetry. That is about 9 near p = 6·10^4. A maximum of 16 over all p < 60000 fits this.

## Bottom line

The best proved bound is M_p << p^{2/3} (Sanna 2016; Wu-Chen 2017). Collision counting gives >> √p distinct values. Equidistribution is known only from windows of length p^{1/2+ε}. Nothing sharper, no computation of M_p and no log p conjecture was found.
