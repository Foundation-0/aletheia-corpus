# Blinded V2 referee report: Erdős Problem #311

**Target:** `scratch/erdos_portal/full_solve_311_astra/`, which contains REPORT.md, PRIOR.md, explore/CERT.md, certificate.json, oracle_a.py, oracle_b.py, verify.py, make_certificate.py, lattice.py and lean/Gap311.lean.
**Date:** 2026-12-18
**Verdict:** **PASS**. Both boxed claims hold under the stated definition. There are 0 critical gaps and 5 minor gaps.

I checked every step myself. I ran the commands in a scratch copy (`/tmp/audit311`) so that none of the artifact's logs were overwritten. I also wrote a third, independent exact checker (`/tmp/audit311_mine/check.py`) that shares no code with either oracle.

---

## 1. Does the problem statement match?

| Item | erdosproblems.com/311 (saved copy at `prior/311.html`) | REPORT.md / Lean | Match |
|---|---|---|---|
| Quantity | minimal **non-zero** value of \|1 − Σ_{n∈A} 1/n\| | δ(N) = min over v ∈ V_N with v ≠ 1 of \|v − 1\| | yes |
| Range of A | all subsets of {1,…,N} | A ⊆ [1,N]; the empty sum is included and is harmless | yes |
| Log base | δ(N) = e^{−(c+o(1))N}, so natural log | natural log is stated explicitly | yes |
| Formulation in [ErGr80] (A has no subsum equal to 1) | Kovač equivalence | Proved in §1. Lean `greedy`, `overshoot` and `threshold_iff` prove the minima are equal for every N > 0 | yes |

The page itself records Tang's bound δ(N) ≤ exp(−cN/(log N·log log N)³). The status is open, with 0 proof claims.

## 2. Soundness of the upper bound `liminf R_N < 0.81272439812448`

### 2.1 Bootstrap on record ratios (§2.1)
- **Pair inequality (3).** For p ∈ (N/2, N], p² > N, so each scaled error has a binary label in units of L_N/p. The target contributes L_N ≡ 0 mod p. Among the labels of 0, x and y, two coincide, so p divides L_N³·xy(x−y), which is nonzero because \|x\| < \|y\|. The bounds are log ≥ N/2 + o(N) and log ≤ 3N − c(V+2N) + o(N). At c₀ = 0.8127 this gives r ≤ 8746/8127 − 1 ≈ 1.07616 < 1.077. **Verified.**
- **Three-term forms are nonzero.** If w = u + v, then labels in {0,1} would force label(w) ≡ 2 (mod p), which is impossible. So p divides L_N²·uv, and that forces 2c ≤ 3/2. This contradicts c ≥ c₀. **Verified.**
- **15-factor ratio lower bound (4).** I recounted every case:
  - (N/2, N]: at least 6 vanishing factors. Each 2–2 split gives 4 from squared equal pairs plus 2 from the last three factors (I checked all three splits). A 3–1 or 4–0 split gives at least 6.
  - (N/3, N/2]: at least 1, because an equal pair counts twice and otherwise {1,2,3} gives 3 = 1+2.
  - (M/2, N/2]: at least 2.
  - Total lower bound: 3N + N/6 + (N−M)/2.
  - Upper bound: 15N − c(2V+4N+9M).
  - This gives (34/3)N + M/2, as stated.
- **Quadratic.** I checked 2c₀r² + (4c₀ − 34/3)r + 9c₀ − 1/2 exactly. At c₀ and r = 43/40 it equals 0.003929… > 0. Its derivative is negative on [1, 1.077]. The oracles check the same inequality at the larger rates 0.8127244 and 0.81272439812448, and it is monotone in c. So eventually 1.075 < r_m < 1.077. **Verified.**

### 2.2 The degree-376 certificate (§2.2)
- **Exponent bookkeeping.** I recomputed the weight vector A = (4,14,…,15) from the rows (sum 376), and D_i = 6h₁ + 3h₂ + 2h₃ = (106,236,…,0). Rows 13 and 14 use no missing variables. **Verified.**
- **Event order.** In exact arithmetic, u⁹ < 2 < ℓ¹⁰, u¹⁴ < 3 and u⁵ < 3/2 < ℓ⁶. The sorted order of the 45 events is identical at ℓ = 43/40 and at u = 1077/1000, and it equals `certificate.json["steps"]`. Without ties, the set of events that have fired at any prime is a prefix of this order. **Verified.**
- **Local label model.**
  - For p > N₁₄/3 > N₀/9 > √N₀, v_p(L_{N₀}) = 1.
  - In units of L/(2p), the level-0, level-1 and level-2 alphabets are {0}, {0,2} and {0,1,2,3}.
  - Values of the forms are bounded by 9 < p, so a form vanishes mod p exactly when it vanishes over ℤ.
  - Treating level 3 as a wildcard that is always counted is a valid overcount.
  - The total count is at most Σ_f v_p(den f).

  **Sound.**
- **The 45 DP maxima.** My third DP processes rows from the oldest to the newest. It uses a symbolic wildcard and differs from the backward recursion in oracle A and the powers-of-ten encoding in oracle B. It reproduces all 45 maxima, and D derived from the DP matches. **Verified.**
- **Archimedean side.** Each factor is bounded by 3·\|oldest error\|, and \|e_{m−k}\| ≤ exp(−c·n_{m−k+1} + c). Higher prime powers and primes p ≤ N₁₄/3 (cost 376) add o(N₀). The PNT step uses Σ_{p ≤ N_i/j} log p = N_i/j + o(N₀). Together these give (5). F ≠ 0 because every form is nonzero (§2.1 at each shifted height). **Sound.**

### 2.3 Passing to a single ratio (§2.3)
- The weighted Abel-type summation uses w_m = exp(−2\|m − m_s\|/s) with m_s ≥ s². Here T_s ≥ e^{−m_s/s}, and any initial segment contributes O(e^{−2m_s/s}) = o(T_s). This step is correct.
- It gives c ≤ min{B(q), C(q)} with q = limsup n_m^{1/m} ∈ [ℓ, u], and it needs no assumption that the ratios converge.
- The derivative of C has the sign of Σ(j−i−1)D_iA_j q^{28−i−j}. Its lower bound is 791814.94 > 0. I recomputed this exactly.
- C − B < 0 at q₋ = 1.07607351984172 and C − B > 0 at q₊ = q₋ + 10⁻¹⁴. I recomputed this exactly.
- The crossing is q* ≈ 1.0760735198417215. Then B(q*) ≈ 0.8127243981244755 < B(q₋) = 0.81272439812447594… < **0.81272439812448**. All comparisons use exact rationals (`Fraction`), so there is **no floating-point drift**. The margin is about 4×10⁻¹⁵, which is small, but every comparison is exact.
- Oracle B also proves C(q) < a on [ℓ, 5/(2a) − 2] for a = 0.81272439812448. It does this with Bernstein-type positivity of coefficients after a (1+t)-homogenization, and needs no root bracketing or monotonicity. This is a second, independent route to the same strict bound.
- **The contrapositive is correct.** Suppose the lower limit exceeded B(q*). Pick c in between; it satisfies c > c₀. Then δ(N) < e^{−cN} eventually, which contradicts c ≤ B(q*). If there were only finitely many strict drops, R_N → 0 and the bound is trivial.

### 2.4 Comparison with the prior bound
- I fetched isitsolved.com/journal/2612.01445 live. It is v2, dated 17 Dec 2026, and it is the only revision after v1 (13 Dec). It states liminf ≤ (√25849 − 73)/108 = 0.81274298…. Its d_t(n) is the least **nonzero** distance to sums of distinct reciprocals from 1..n, with the empty sum included. Its use of exp(·) implies natural log. That is the same definition as here.
- Exact check: 73 + 108·0.81272439812448 = 160.7742349974… and its square is less than 25849. So the prior constant is strictly larger. The improvement is about **1.86×10⁻⁵**. **Verified.**
- The prior baseline is an unreviewed preprint written by an AI agent. The report says this openly.

## 3. The second bound, −log δ(N) ≥ (1 − o(1))·N/b(N) (§3), and the converse for grids (§4)

**§3.1 (s(k) recursion).**
- The blocks of multiples of primes p > k/v are disjoint.
- Injectivity mod p holds because L_v(1 + log v) < p.
- The remaining denominators have an LCM of size e^{O(k/log k)}.
- F(v) → ∞ but is O(log v).
- The limit s(⌊tk⌋)/s(k) → t holds.
- Hence (6): L ≤ s(b) < L + log 2, Lλ/log λ ≪ b ≪ Lλ, and s(K) ~ (1+ε)L.

**Sound.** There is a harmless index slip; see Minor 3.

**§3.2 (near-coverage).**
- Discarding rows costs at most L/λ² rows.
- The centred representatives satisfy a·v_{ra} = v_{r1} as integers, because U·pλ²/√L < p/2. So W = L_U divides v_r.
- The record counting is correct: if r divides hp′ − h′p for J₀ = ⌈2L/λ⌉ rows, the product of those r exceeds N² > \|hp′ − h′p\|. The count is at most exp(L − 10L·log λ/λ), which is o(P/log P).
- The collision/Parseval bound is ≪ P²/N + PK/L ≪ Pλ.
- The cosine bound |cos πt| ≤ e^{−2‖t‖²} holds.
- Missing residues number at most p·e^{−3λ²}.

All of this checks out.

**§3.3 (sieve).**
- The forbidden fraction satisfies α_p ≤ 2J·e^{−3λ²}.
- Odd Bonferroni truncation gives a lower bound: the integer contributes −C(k−1, r).
- The main term is at least e^{−2T} − (e/12)^{r+1}, which exceeds e^{−2T}/2.
- The CRT error is at most (r+1)P^{2r}, which is o(M·e^{−2T}) with M = P^{4r} and log M = o(P).

Correct.

**§3.4 (lifting).**
- D·L_K·(w − S) is divisible by each p | D, so L_K·(w − S) ∈ ℤ.
- Block denominators pa ≤ PK = N are distinct because p > K.
- S = O(λ²/L).
- At least one block is nonempty, otherwise D | jm with 0 < \|jm\| < D. So 1/2 < w − S < 1.
- The dyadic completion holds: B²R′ is ℓ-integral at every odd ℓ by the choice of v_d. The odd parts separate the families. All completion denominators are below 4K³ < P/λ.

So w = 1 ± m/D ∈ V_N with m/D ≤ e^{−(1+o(1))N/((1+ε)b)}. A diagonal choice of ε → 0 gives the boxed bound. **Sound.**

This improves the bound on the problem page (Tang: exp(−cN/(log N·log log N)³)) to exp(−(1−o(1))N/b(N)) with b(N) ≪ log N·log log N. It does not imply liminf R_N > 0, and the report says so.

**§4 (converse for grids).**
- Reducing to D | L_N preserves G_N(D).
- For p > (1+ε)P₀ > √N, a mod p lies in at most exp(s(⌊N/p⌋)) ≤ p^{1/(1+ε)+o(1)} classes.
- CRT then gives log G ≤ log D − η·Σ log p.
- The small primes contribute at most ϑ((1+ε)P₀) + O(√N·log N).

No off-by-one or pigeonhole error. **Sound.** The report notes correctly that this says nothing about a single minimizer.

**§5 (conditional c < 0.693009).** I recomputed C₁..C₁₂ = 2, 4, 8, 16, 32, 52, 104, 208, 416, 832, 1664, 1856. Then 1 − Σ_{j≤12} 1/(j(j+1)C_j) = 0.6930080… < 0.693009, which agrees. This result is conditional and is not one of the boxed claims.

## 4. Oracles and Lean

**Oracles.**
- `make_certificate.py`, run in a copy, regenerates `certificate.json` **byte-identically** (SHA256 252669a2…79e6).
- `verify.py -W error` returns RC=0. Both oracles pass in all 3 interpreter modes. All 46 mutated certificates are rejected in every mode (276 negative runs), and the lattice trace matches.
- The oracles use exact integer and `Fraction` arithmetic. No float literals appear in the core checks.
- Gaps for N = 1..32 are certified by two independent methods: a CRT sieve over blocks, and exact meet-in-the-middle.

**Lean** (Lean v4.33.1, Mathlib pinned to `0df444a3`, rebuilt in a scratch copy):
- `lake build` RC=0.
- `#print axioms` lists **23/23** theorems, each depending only on `[propext, Classical.choice, Quot.sound]`.
- `leanchecker --fresh -v Gap311` RC=0.
- `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`.

The definitions are faithful: `D N = lcm(Icc 1 N)` and `err A = Σ 1/n − 1`. The hypotheses are standard and can be satisfied; for example, `three_factor` holds with A = {2}, B = {3}, N = 3 and P = {2,3}. None of the theorems is vacuous.

**Scope.** The Lean results are generic finite lemmas: the LCM gap, residues mod a maximal prime power, binary labels, prime-product spacing, Sawin's three-factor bound and the Kovač threshold equivalence. They are **not** instantiated on the 376-factor certificate, the DP maxima, the PNT summation or §§3–4. Only the Python oracles check the certificate. REPORT.md §6 discloses this accurately.

## 5. Gaps

**Critical: 0.**

**Minor: 5.**
1. The bounded-interval corollary at the end of §2.3 (there is H(c) such that every interval [X, H(c)X] contains n with d_t(n) > e^{−cn}, uniformly in targets) is only sketched. The compactness/diagonal-limit argument and the uniformity in t_j are not written out. It is not one of the boxed claims.
2. Lean covers only the generic finite lemmas, as described under Scope in §4. The link to the finite record certificate rests on the two Python oracles plus this audit's third DP.
3. §3.1 summation-by-parts index: since ⌊k/p⌋ ≤ v − 1, the sum should run over j ≤ v − 1 with the term s(v−1)·π(k/v). The difference is O(k/log² k), which the error term absorbs.
4. The final constant 0.81272439812448 exceeds B(q₋) by only about 4×10⁻¹⁵. This is rigorous because the comparisons are exact rationals, but the margin is unusually tight. Note too that the paper's bootstrap is stated at c₀ = 0.8127 while the oracles check it at the larger rates. I checked c₀ directly, and the inequality is monotone in c.
5. Novelty and priority of the second bound relative to Chen (hexagonmath 2611.01291) and the moving-target preprint (2612.00599 §4), which already discuss log D ≫ N/b(N), were not independently checked. The record improvement (1.86×10⁻⁵) is measured against an unreviewed, AI-authored preprint. REPORT.md makes no priority claim.

## 6. Bottom line
- **liminf_{N→∞} (−log δ(N))/N ≤ B(q*) < 0.81272439812448**: proven, conditional only on the PNT. This is strictly below the prior constant (√25849 − 73)/108 = 0.812742981…, which uses the same definition and the same log base.
- **−log δ(N) ≥ (1 − o(1))·N/b(N)**: proven. The converse for grids in §4 is also proven.
- **Status of the problem:** it remains open. Neither result decides whether R_N converges or whether its limit is positive, and the report says so correctly.
