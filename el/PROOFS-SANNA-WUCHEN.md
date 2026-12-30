# Proof structure: Sanna (2016) and Wu-Chen (2017) bounds on J_p(x)

Written 27 Dec 2026. J_p = {n : v_p(H_n) > 0}, J_p(x) = #(J_p ∩ [1,x]).

## Access
- Sanna: read in full (author manuscript, AperTO Turin: iris.unito.it/retrieve/e27ce42a-c9b2-2581-e053-d805fe0acbaa/padicharm.pdf). Not on arXiv.
- Wu-Chen, JNT 175 (2017) 66-86: **not read**. No arXiv version exists. The open-archive copy on ScienceDirect refused automated fetches (bot wall), and a Perplexity fetch was refused by the safety check. Its proof is **reconstructed** from two secondary sources:
  - Altuntaş, Bull. Korean Math. Soc. 60 (2023) 933-955 (koreascience.kr, read in full). It re-runs Wu-Chen for H^(s) and says "for s=1 ... the result follows from [Wu-Chen]" and cites "[22, Lemma 2.3]".
  - Wu-Chen, arXiv:1711.00184 (uses their bound as (1.1)).
  Wu-Chen's own remarks (item 4) are therefore unknown. They also prove density results for T_p, which are not covered here.

## (A) Sanna, JNT 166 (2016) 41-46

**Lemma 2.1.** J_p^{(1)} = {n<p : p|H_n} and J_p^{(k+1)} = {pn+r : n∈J_p^{(k)}, 0≤r<p, p|H_{pn+r}}. Then J_p^{(k)} = J_p ∩ [p^{k-1},p^k). Role: the tree. Only input: "pn+r ∈ J_p ⇒ n ∈ J_p" (Eswarathasan-Levine, Eq. 2.5).

**Lemma 2.2 (short interval).** For 1 ≤ y < p:
$$\#(J_p\cap[x,x+y]) < \tfrac32 y^{2/3}+1.$$
Proof: list the members n_1<…<n_c and set d_i = n_{i+1}-n_i. Let f_d(X)=(X+1)\cdots(X+d). Then f_{d_i}'(n_i)/f_{d_i}(n_i) = H_{n_{i+1}}-H_{n_i} ≡ 0 (mod p). f_d' has degree d-1, so it has at most d-1 roots mod p. Hence
$$\#\{i:d_i\le z\}\le\sum_{d\le z}(d-1)<\tfrac{z^2}{2},\qquad \#\{i:d_i>z\}<\tfrac{y}{z}.$$
So c-1 < z²/2 + y/z. Take z = y^{1/3}. **This is the source of 2/3.**

**Theorem 1.1.** For p<83, use Boyd's table: #J_p/p^{2/3} < 129. For p ≥ 83, let A = (3/2)(p-1)^{2/3}+1. Each node has fewer than A children (Lemma 2.2 on [pn, pn+p-1]), so #J_p^{(k)} < A^k. With p^{s-1} ≤ x < p^s,
$$\#J_p(x)\le\sum_{k\le s}A^k<\frac{A^2}{A-1}(p^{s-1})^{\log_p A}<\frac{A^2}{A-1}x^{0.765}<129p^{2/3}x^{0.765}.$$
**Source of 0.765:** it is log_p A, worst at p=83: log 29.3/log 83 ≈ 0.7645. As p→∞, log_p A → 2/3. The p^{2/3} factor is the A²/(A-1) ≈ A from summing all whole levels.

**Item 3 (what is used).** Only (i) heredity n ∈ J_p ⇐ pn+r ∈ J_p and (ii) a per-window count. Lemma 2.2 does not even use the pn+r structure: it holds for **any** window shorter than p, using only H_{n'} ≡ H_n (mod p) for two members. In a sibling window this is H_r ≡ H_{r'} (mod p). So the bound is "children ≤ largest fibre of r ↦ H_r mod p". It throws away which fibre is chosen. The true rule is pn+r ∈ J_p ⟺ n ∈ J_p and H_r ≡ -H_n/p (mod p) (Eswarathasan-Levine Thm 3.1; tree edge H_n ≡ -pH_r mod p², as in Carofiglio-Cherubini-Gambini 2025). The proof ignores this rule, and ignores that a typical fibre has about 1 element. It uses no relation between v_p(H_{pn+r}) and v_p(H_n), no mod-p² information, and no second-order terms (Σ1/k² mod p, Boyd's p-adic series).

**Item 4 (authors' remark, §4, in our words):** the authors say their method cannot give a bound better than about p^{2/3} x^{2/3}, and suggest improving Lemma 2.2 as an open direction.

## (B) Wu-Chen, JNT 175 (2017): bound ≤ 3x^{2/3+1/(25 log p)} (reconstructed)

**Same skeleton:** Sanna's tree lemma, plus the same gap lemma: #{i : d_i = d} ≤ d-1 (Altuntaş Lemma 3.3; degree s(d-1) for H^(s)).

**Key new lemma (Wu-Chen Lemma 2.3, per Altuntaş Lemma 3.4 at s=1).** Let y ≥ 8/3 and let a_1,…,a_t be integers with 0 ≤ a_k ≤ k-1 and Σ k a_k ≤ y. Then
$$1+\sum_k a_k\le(9/8)^{1/3}\,y^{2/3}.$$
Proof: a shifting argument moves mass to small gaps, giving the extremal profile a_k = k-1 for k<w. Then y ≥ w(w-1)(w-2)/3 + w b_w and the count is (w-1)(w-2)/2 + b_w + 1. With a_k = #{gaps equal to k}, this gives #(J_p∩[x,x+y]) ≤ (9/8)^{1/3}y^{2/3} for 8/3 ≤ y < p. This is the exact optimum of Sanna's z²/2 + y/z trade-off: constant ≈1.040 instead of 3/2 (+1).

**Source of the exponent.** Let A = (9/8)^{1/3}(p-1)^{2/3}, so #J_p^{(k)} ≤ A^k. With p^{m-1} ≤ x < p^m, they do not sum to a full level. The partial top level is bounded by iterating children down to the root window:
$$\#(J_p\cap[p^{m-1},x])\le A^{m-1}\,\#(J_p\cap[1,x/p^{m-1}])\le A^{m-1}(9/8)^{1/3}(x/p^{m-1})^{2/3},$$
and lower levels contribute at most (A/(A-1))A^{m-1}. Total ≤ 3A^{m-1}(x/p^{m-1})^{2/3} ≤ 3(9/8)^{(m-1)/3}x^{2/3}. Since (9/8)^{1/3} = e^{0.0393} < e^{1/25} and m-1 ≤ log x/log p,
$$J_p(x)\le 3\,e^{(\log x)/(25\log p)}x^{2/3}=3x^{2/3+1/(25\log p)}.$$
So 1/(25 log p) = log_p e^{1/25}, the per-level cost of the constant (9/8)^{1/3}. The p^{2/3} factor disappears because the x/p^{m-1} remainder is counted with the same y^{2/3} lemma.

**Item 3.** Same information as Sanna: heredity plus the gap-polynomial root count. No valuation relation, no mod p², no Σ1/k² terms (none appear in Altuntaş's re-run).

**Item 4.** Unknown: the paper was not readable. Structural point: the 2/3 is optimal for the gap-counting method. Any fibre of r ↦ H_r mod p is bounded only through "#gaps of size d ≤ d-1". Beating 2/3 needs real input on the value distribution of H_r mod p, or on which fibre is selected (H_n/p mod p).

## Item 5: later work (OpenAlex cites lists, 27 Dec 2026: 19 citers of Wu-Chen, 28 of Sanna)
- **No improvement of the s=1 bound found.** Carofiglio-Cherubini-Gambini, Bull. Austral. Math. Soc. 2025 (arXiv:2503.15714), still quote Wu-Chen as the best bound.
- Altuntaş 2023 extends the bound to H^(s): 3x^{2/3+1/(25 log p)+log s/(3 log p)+log s/(3 log x)}.
- Wu-Chen, CRAS 2018 (arXiv:1711.00184), apply it: I_{p^k}(x) ≤ 4(p^k)^{1/3-1/(25 log p)}x^{2/3+1/(25 log p)}.
- Not checked: "On the finiteness of some p-divisible sets" (2024, difference sets of H^(s)), and arXiv 2610.26622 (signed harmonic sums).
