# Portal Excavation Report — arXiv:2612.28414v1 (Erdős Problem #361)

**Paper:** *An asymptotic formula for subset sums avoiding a prescribed value, with an extremal theorem on finite abelian groups*
**Authors:** Zhong Zhuang, Shisheng Li (submitter), Haijiao Cai, Xicheng Yang
**Venue:** arXiv, 17 Dec 2026, 105 pp., 3 figs., math.NT (primary 11B13) + math.CO (secondary 11P70, 11B75, 05D05)
**Status:** v1, complete full text acquired (HTML 5.5 MB LaTeXML + LaTeX source tarball 247 KB incl. 33 .tex + 21 ancillary exact-rational Python scripts + certificate JSON). Appendices C (sharp constructions) and D (finite-check summary) exist only in the LaTeX source — the arXiv HTML rendering truncates at B.5; both were read from source.

---

## 1. The problem (domain-stripped)

For a finite set `A ⊆ N` let `Σ(A)` be its subset-sum set (distinct summands, empty sum 0). Define the extremal functional

> **F_c(n) = max{ |A| : A ⊆ {1,…,⌊cn⌋}, n ∉ Σ(A) }**  (c > 0 real, n ≥ 1).

This is a **packing-under-forbidden-image problem**: maximize the mass of a discrete set whose linear image (all subset sums) must avoid one prescribed value. Erdős–Graham 1980 (Problem #361, [ErGr80 p. 59]) asked for the behavior of F_c(n) and its irregularity in n.

Known before this paper: F_c(n) = ⌊cn⌋ − ⌈n/2⌉ for c ≥ 1 (pairing {y, n−y}); Alon 1987 proved F_{1/2}(n) = n/6 + o(n) for even n; divergence of F_c(n)/n for 0 < c < 1 was shown by Beyer de Ryke and Principia Math (July–Aug 2026); Matijasevick (arXiv:2611.17205, Nov 2026) determined limsup and the leading term when 2^{g(n)−2}·min(c,1−c) ≤ 1. The leading term for 6 | n outside that criterion (e.g. c = 3/4, 4 | n) was **open**.

## 2. Main results (verbatim theorem inventory)

### 2.1 Definitions (Eq. 1.1, 1.2)

- `P_m(d) = (1/m) Σ_{j=0}^{m−1} (d − j/(m−1))_+` for m ≥ 2 ("prime staircase" family)
- `U_k = ∪_{j≥1} (j/(k+1), j/k)` ("interval staircase"; additively closed, 1 ∉ U_k)
- `S(d) = sup_{k≥1} Leb(U_k ∩ [0,d])` (envelope; piecewise linear, given by Proposition 3.3)
- `g(n)` = least positive integer not dividing n; `p(n)` = least prime not dividing n
- `M_n(d) = max{ S(d), d/g(n), P_{p(n)}(d) }`, `Γ_n(c) = (c − 1/2)_+ + M_n(min(c, 1−c))` for 0 < c < 1; `Γ_n(c) = c − 1/2` for c ≥ 1.

### 2.2 Theorem 1.1 (Main asymptotic formula)

> For every fixed real c > 0:  **F_c(n) = n·Γ_n(c) + o(n)** (n → ∞).
> Moreover, for all c > 0 and all n ≥ 1:  **F_c(n) ≥ n·Γ_n(c) − 2**.

The o(n) error from the removal lemma is **effective but of tower type** in 1/ε; exact small-n data (Table 10) suggests the true error is ≤ 13/5 in the computed range (−7/8 ≤ F_c(n) − nΓ_n(c) ≤ 13/5 for c ∈ {1/2, 2/3, 3/4}, n ≤ 56–100).

### 2.3 Corollary 1.2 (the open case of Beyer de Ryke's question)

For c = 3/4 and 6 | n:

> **F_{3/4}(n) = (5/16)·n + o(n) if 4 ∤ n;  F_{3/4}(n) = (3/10)·n + o(n) if 4 | n.**

(Independently re-verified at Turn 0: d = 1/4; if 4 ∤ n then g(n) = 4 and d/g = 1/16 > S(1/4) = P_5(1/4) = 1/20, giving 1/4 + 1/16 = 5/16; if 4 | n the three terms tie at 1/20 — a three-way zero-slack equality — giving 1/4 + 1/20 = 3/10. ✓)

### 2.4 Corollary 1.3 (minimal period and limiting distribution)

Weights `w(p) = P_p(d)`, `w(p^e) = d/p^e (e ≥ 2)`, `L(t) = lcm{p^e : w(p^e) > t}`. Then:

> (i) **M_n(d) ≤ t ⟺ L(t) | n**; so n ↦ Γ_n(c) is periodic with **minimal period L(S(d))**, attaining its minimum (c−1/2)_+ + S(d) exactly on multiples of L(S(d)).
> (ii) Along any sequence with g(n) → ∞: F_c(n)/n → (c−1/2)_+ + S(d).
> (iii) For random n ≤ N, F_c(n)/n − (c−1/2)_+ converges weakly to a **discrete law with CDF = 0 for t < S(d) and 1/L(t) for t ≥ S(d)**.

Examples: c = 3/4 → minimal period L(1/20) = 12; c = 3/10 → L(3/55) = 420 with 6 atoms {3/20, 1/10, 3/40, 7/100, 13/210, 3/55} at frequencies {210, 140, 35, 28, 6, 1} per 420. This answers Problems 9.1 and 9.3 of Matijasevick [7]: liminf F_c(n)/n = (c−1/2)_+ + S(d), and the full set of limit points is the finite set {Γ_n(c) : 1 ≤ n ≤ L(S(d))}.

### 2.5 Definition 1.5 + Theorem 1.6 (the extremal theorem on finite abelian groups)

An **admissible family** over a finite abelian group G with target ν ∈ G is a closed additive submonoid `Ω ⊆ [0,∞) × G` (identity (0,0), coordinatewise addition, G discrete) with **(1, ν) ∉ Ω**. With time sets Ω_g = {t : (t,g) ∈ Ω} and Haar-type measure μ_G([0,1]×G) = 1:

> `μ_G(Ω; d) = (1/|G|) Σ_{g∈G} Leb(Ω_g ∩ [0,d])`,  `V_G(ν; d) = sup over admissible Ω of μ_G(Ω; d)`,
> `δ_G(ν) = max_{H ≤ G, ν ∉ H} [G:H]^{−1}`,  `P_G(ν) = {p prime : p | |G|, ν ∉ pG}`,
> `B_G(ν; d) = max{ S(d), d·δ_G(ν), max_{p ∈ P_G(ν)} P_p(d) }`.

> **Theorem 1.6.** For every finite abelian group G, every ν ∈ G, every 0 < d ≤ 1/2: **V_G(ν; d) = B_G(ν; d)**.

The extremal value is the **largest of three explicit constructions** (subgroup ray `[0,∞)×H`, interval staircase `U_k × G`, prime staircase with layers graded mod p). Primes 2, 3 never matter in B_G (absorbed by d·δ_G).

### 2.6 Reduction architecture (Sections 4 + Appendix A)

- Proposition 4.1: `F_c(n) = G(n, ⌊cn⌋) + o(n)` where G(n,m) replaces Σ(A) by the repetition monoid ⟨A⟩; exact reflection identity `G(n,m) = m − ⌊n/2⌋ + G(n, n−m−1)` for ⌊n/2⌋ ≤ m < n.
- **Removal bridge (Prop 4.5, Appendix A):** one round of the arithmetic removal lemma (Král–Serra–Vena; Green) applied to ≤ (h+1)² equations (3 ≤ j ≤ h = ⌈4/ε⌉) converts A into a set B with n ∉ ⟨B⟩, deleting ≤ εn elements; a **Fourier near-period pigeonhole** (large-spectrum L = {ξ : |f̂(ξ)| ≥ δ/8}, |L| ≤ 64/δ², circle cut into K = ⌈8πh/δ⌉ arcs) produces modulus q ≤ Q_0(ε) = K^{64/δ²} (tower type); the monoid generated by the intervals [b/n, (b+q)/n] × {b mod q} is admissible over Z/qZ with μ_q(Ω; d) ≥ G(n,⌊dn⌋)/n − ε.
- **Reverse rounding (Prop A.1)** gives the converse: μ_q(Ω;d) ≤ G(n,⌊dn⌋)/n + (q/ρ + q)/n — cyclic groups lose no first-order information; combined with (4.1) it yields V_q(ν;d) ≤ B_q(ν;d) directly.
- Since subgroups of Z/qZ avoiding n mod q have index ≥ g(n) and primes in P_q(n) are ≥ p(n): B_{Z/qZ}(n mod q; d) ≤ M_n(d) (4.2). Theorem 1.6 ⇒ Theorem 1.1.

### 2.7 Proof architecture of Theorem 1.6 (Sections 2, 5–13)

Induction on |G| along kernels of prime order (least prime factor at small cutoffs), tracking a **source monoid M together with its safe set** J_ν(M) = {z ∈ M : (1,ν) − z ∉ M} (M ⊖ its reflection about the target; J + M ⊆ J; admissible ⇔ J = M). Score = ½(μ(M[d]) + μ(J[d])); relative capacity R⁺_G(ν;d). Four ideas the authors believe are new:

1. **Window lemma (Thm 2.1)** — X ⊆ [0,∞)×Q closed under addition, (1,ν) ∉ X, reflection complementarity ((b): exactly one of (t,g),(1−t,ν−g) ∈ X), clocks and superadditive windows W_s(t) = F(t) − F(t−s) via **Kneser's theorem on the circle** R/sZ; conclusion F(D) ≤ B at every corner (D,B) of S ⇒ Corollary 2.2: for every closed additive monoid M ⊆ [0,∞) with 1 ∉ M, **Leb(M ∩ [0,d]) ≤ S(d)**, so V_{trivial}(0;d) = S(d) exactly. Proved in §6 + Appendix B via *bracket combinations* = linear-programming certificates over window inequalities, rescaled to integer units (L = (m+1)(m+2) makes Lt_m, LB_m integral), tabulated in corner_certificates.json and re-expanded by check_certificates.py.
2. **Transfer inequality (Lemma 2.5)** along a surjection π : G → H with prime kernel of order p = m+1: fibre-counting layers X_i ⊇ … ⊇ X_m (≥ i+1 lifts in M), Y_j (≥ j+1 lifts in J), with L_i + V_j ≤ max{L_0, 2R⁺_H} whenever i + j ≥ m (two subsets of a finite group with sizes summing > order have full sumset; **Cauchy–Davenport** gives the closedness X_i + X_j ⊆ X_min(i+j,m)). A minimal counterexample has x = L_0 > W = 2B/d, V_0 > 0, V_m = 0, Θ = Σ(L_i + V_i) > pW.
3. **Two-prefix estimates (Section 8)**: complementary pairs L_i + V_{m−i} bounded by a pair bound P_* (Lemma 8.4, from the divisor bound at rescaled time + optimization over k: P_* = max{0, D − 2u/3, 3(2D−u)/7}); the unpaired layers form two prefixes controlled by **deficits** β_i = r − μ_H(X_i[r]) which are monotone and subadditive (Kneser-type), yielding a **common slope** A_n = 2mΣ_n/(n(n+1)); the whole bound on Θ reduces to **four scalar inequalities (8.4)** 2U(A*) + z(ȳ−x) ≤ Q, U(r−1) ≤ Q, U(A_0)+M(A_0) ≤ Q, U(A*)+M(A*) ≤ Q, convex in the parameters, checkable at **vertices of parameter boxes** (Lemma 8.13). **Sharpness (Remark 8.12):** at x = 1 with the prime-staircase parameters, three of the four inequalities hold **with equality** at the exact score P_p(d) — the framework is sharp, nothing can be uniformly improved.
4. **Target halving (order-2 kernels)**: ν = 2ξ ⇒ the bottom layer avoids the halved target (1/2, π(ξ)); rescaling turns d into 2d (induction if d < 1/6, Theorem 2.9 if 1/6 ≤ 2d ≤ 1/2, reflected cutoff 1−2d via Corollary 10.6 if 1/4 < d < 1/3).

Supporting engine (Section 5): **Kneser in cylinder quotients** T_ω = (R × G)/Zω — if μ(A₁+…+A_m) < Σμ(A_i) the sumset has an open stabilizer R × K (Lemma 5.2); **mixed growth** μ(A+jE) − μ(A+(j−1)E) ≥ min{λ, μ(A)+jμ(E)} (Lemma 5.3); **deficit bound** def_Y(t) ≤ Φ_x(λ−a) = Σ_{j≥0}(λ−a−jx)_+ (Lemma 5.4); **divisor bound** V_G(ν;d) ≤ max{h_*(d), d·δ_G(ν)} with h_k(d) = (2kd−1)/(k(k+1)) (Prop 5.7), sharp at reciprocal cutoffs h_*(1/m) = S(1/m) = 1/(m(m+1)); **half-density ray** (Lemma 5.9): μ(E[d]) > d/2 ⇒ [2(d−b),∞) × G ⊆ E.

Case split completing the induction: upper window 1/3 ≤ d ≤ 1/2 (Sections 9–10: large prime kernels via two prefixes; kernels of order 2, 3 removed by full-fibre reflection, three-layer count giving the d/2 − 1/9 constant of Theorem 2.9); small cutoffs d < 1/3 (Sections 11–13: p = 2, 3 by short reflection and rescaling; p ≥ 11 dense/sparse by two prefixes and chord variant; p = 5, 7 by achieving lists and centre reflection Lemma 9.5). **Theorem 2.10** concludes R⁺_G(ν;d) ≤ B_G(ν;d) for 0 < d < 1/3.

### 2.8 Lower bound constructions (Section 3 + Appendices C, D)

Three explicit extremal constructions (Prop 3.8, open-interval version, error −6/−7; Prop 3.9 / Appendix C, integer-endpoint restoration, **error −2, sharp**): the ray (multiples of g(n)); the interval staircase {x : x/n ∈ U_k}; the **prime staircase** A_j = {x : jn/(p−1) < x < dn, x ≡ −jn (mod p)} graded over layers 0 ≤ j ≤ p−2 (the obstruction: Σ j_r ≡ −1 (mod p) forces Σ j_r ≥ p−1 while Σ x_r < n forces Σ j_r < p−1). Appendix C's endpoint restoration selects a set E of indices j with m | jn admitting restored endpoints jn/m without creating a subset summing to m; the loss is < 2 by a φ(a) = a − a(a−1)/2p computation with the 35 (p,a) pairs p ≤ 13 checked exactly. The finite-check suite (Appendix D, 21 scripts) verifies every tabulated certificate end-to-end, including the S-value tables, periods 12 and 420, and end-to-end reconstruction tests for all n ≤ 240 on a grid of c.

### 2.9 Section 15 — small cases and the four open questions

- Data: exact branch-and-bound values, F_c(n) for n ≤ 100 (c ∈ {1/3, 1/2}), n ≤ 66 (c = 2/3), n ≤ 56 (c = 3/4); all n ≤ 24 cross-checked by exhaustive search. **(15.1): F_{1/2}(n) = ⌈n/6⌉ + 1 for every even 32 ≤ n ≤ 100** (fails at n = 30: value 7).
- **Q1.** Is F_c(n) ≥ ⌊nΓ_n(c)⌋ for all 0 < c < 1, all n? (data: yes in computed range)
- **Q2.** Is F_c(n) − nΓ_n(c) bounded for fixed c? (current error is tower-type; even O_c(n^{1−δ}) is of interest)
- **Q3.** Does (15.1) hold for all even n ≥ 32? (would refine Alon's n/6+o(n) to an exact formula; Davis [10] states the formula with no explicit threshold, so the open part is the threshold 32)
- **Q4.** Is there a conceptual description of the six exceptional rows of Table 4 on [1/4,1/2], explaining corners such as **921/3080**?

### 2.10 Section 16 — the Lean 4 formalization

- Repo: **github.com/daizisheng/erdos-361**, commit `5b5bfaf57d3d5776b5a2466ebcf630b7050a56e2` (verified live; message: "Corner proofs follow the current Appendix B certificates; documentation for the 102-page paper", 2026-12-17).
- Final theorem, no hypotheses: `Erdos361.Paper.thm_main : MainTheorem` = conjunction of `AsymptoticFormula` (F_c(n) − nΓ_n(c) = o(n) ∀ c > 0) and `SharpLowerBound` (F_c(n) ≥ nΓ_n(c) − 2 ∀ c, n). Definitions `AvoidsSubsetSum`, `maxSubsetSumAvoidingCard`, `subsetSumAvoidanceNumber` agree with **google-deepmind/formal-conjectures** `Erdos361` namespace (FormalConjectures/ErdosProblems/361.lean, fetched and diffed at Turn 0 — identical names/semantics).
- **137 modules, 34,906 lines (1.7 MB)**, Lean 4.36.0, Mathlib @ `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Only the three standard axioms (propext, Classical.choice, Quot.sound); **no sorry, no native_decide** (PAPER_PROGRESS.md records that 722 former native_decide axioms were eliminated); axioms gate in Axioms/Check.lean; every module replayed by **leanchecker** (one module at a time; the all-at-once invocation crashes with exit 139 — a leanchecker limitation, not a proof error). Corollaries 1.2/1.3 and Theorem 1.6 (every finite abelian group) formalized too; Table 11 gives the paper↔Lean correspondence, full list in Erdos361/Paper/Index.lean. Organizational device: the facts a counterexample provides are collected into structures Rows / UpperRows / LowRows / Window.Win, decoupling measure theory from the finite scalar counting arguments.

### 2.11 Concurrent work (December 2026, all unrefereed, per the paper's own account)

- **ChanTinPing** [8] (github.com/ChanTinPing/Erdos-361, commit a38a1ee): liminf of F_c(n)/n for every c > 0 = (c−1/2)_+ + S(d); its twelve pieces on [1/4,1/2] are the paper's six Table-4 rows each split at its corner; leaves the set of limit points open (the paper's Corollary 1.3 closes it).
- **Henriksson** [9] (github.com/adkn-ox/erdos-number-theory-preprints, commit 219df9c, v1.1 Dec 8): computer-assisted; leading term as sup of periodic functions from interval families in residue classes; exact finite recurrence; to fixed accuracy F_c(n)/n depends only on gcd(n, Q) — the paper notes Q = L(S(d)) works by Corollary 1.3(i).
- **Davis** [10] (github.com/1337isnot1337/solved-conjectures, results/erdos-361-critical/PROOF.md, commit d169ea9, Dec 11–12): exact formulas F_{1/k}(n) for large n under strict and inclusive cutoffs; states a negative answer to Problem 9.1 of [7] for c slightly above 1/3 with g(n) = 4, consistent with the paper's post-Corollary-1.3 criterion.

## 3. Domain classification (Law 5 Stage A → B) and H4 flag

**Domain: pure mathematics** — additive combinatorics / inverse additive number theory / extremal set theory. Zero experimental physics, zero biology, zero ML/RL content.

**H4 (NO-CLAUDE-ON-RL/ML):** **does NOT apply** to this paper or to the math follow-ups below. It would apply only if a follow-up introduced an RL/ML component (e.g., an ML conjecture-engine over F_c(n) tables in the style of Davis's project) — that component would be H4-flagged and banned from claude-fable-5-2. Frontier-model routing for the strikes below: **gpt-6.3-astra** (pure math), with **deepseek-v4-pro** for exhaustive exact-rational search mechanics and repo/CI audit.

**Bare operators extracted (domain-stripped):**
1. Extremal packing functional under forbidden linear image: F_c(n).
2. Exact asymptotic coefficient with arithmetic periodicity: Γ_n(c) = (c−1/2)_+ + max{S, d/g(n), P_{p(n)}}.
3. Two staircase families + envelope: P_m, U_k, S(d) = sup_k Leb(U_k ∩ [0,d]), corners (D,B) with S = B + (d−D)_+.
4. Period/lcm duality: M_n(d) ≤ t ⟺ L(t) | n; discrete limiting law with CDF 1/L(t).
5. Monoid-on-cylinder extremal theorem: closed additive submonoids of [0,∞)×G avoiding (1,ν) under Haar measure; exact value = max of 3 constructions.
6. Safe-set reflection duality: J_ν(M) = M ⊖ ((1,ν) − M); score = half-sum of masses; relative capacity.
7. Sumset growth engine: Kneser in cylinder quotients (open stabilizer R×K), mixed growth, deficit majorants Φ_x(u) = Σ(u−jx)_+, divisor bound h_*(d) = sup_k(2kd−1)/(k(k+1)) (sharp at d = 1/m), half-density ray.
8. Superadditive windows on the circle: W_s(t) = F(t) − F(t−s); bracket-combination LP certificates in exact rationals.
9. Removal-lemma bridge with Fourier near-period pigeonhole: q ≤ K^{64/δ²}; one round only; reverse rounding converse.
10. Induction on |G| along least-prime kernels with two-window/small-cutoff split and target halving.
11. Verification stack: exact-rational certificate tables (zero-slack links) + Lean 4 kernel-checked proof with leanchecker replay.

**Obstructions / sharpness walls (verbatim):**
- Tower-type o(n) error — the only effective-ness statement is via the removal lemma; no poly-type error known.
- Zero-slack comparisons at knots (e.g., W_13 = W_0 at r = 84/37 and 60/23; margins 0 at four rows of Table 4 corners; the three-way tie S(1/4) = P_5(1/4) = (1/4)/5 = 1/20 behind Corollary 1.2) — the proof lattice is rigid: weakening any single link breaks a zero-margin comparison.
- The six exceptional rows of S on [1/4,1/2] have no conceptual derivation; their corners (79/280, 921/3080, 67/220, 23/60, 59/140, 37/84) come from finite band-sum comparisons only (the authors "claim no closed form for them").
- At x = 1 the four scalar inequalities are exactly sharp for the prime staircase (Remark 8.12) — no uniform improvement of the two-prefix method is possible without new structure.
- Small-n regime: T(n) ≈ √(2n) initial-segment sets dominate nΓ_n(c) for n ≤ 264 at c = 1/3, so numerics below that say nothing asymptotic.
- Discrepancy caught at Turn 0: erdosproblems.com/361 (edited 2026-12-18, records this paper's claim) states "Alon proved f_{1/2}(n) ∼ n/3 when n is even", but the paper (and its own Table 10 data: F_{1/2}(42) = 8 ≈ 42/6) gives **n/6 + o(n)** via m = n/2 in Alon's (1/3+o(1))m. The site line is a typo (missing the ½ scaling); worth reporting upstream.

## 4. Link DAG (SOP-9 / SOP-10 / SOP-18) — full machine-readable copy in `link_dag.json`

- **Root:** arXiv:2612.28414v1 → depth-1: erdosproblems.com/361; daizisheng/erdos-361 (Lean); google-deepmind/formal-conjectures; ChanTinPing/Erdos-361; adkn-ox/erdos-number-theory-preprints; 1337isnot1337/solved-conjectures; antoshashakov/Principia-Math-Solutions; arXiv:2611.17205; YaelDillies/LeanCamCombi (**301-moved → YaelDillies/cam-combi**); Beyer de Ryke Google-Drive manuscript (not fetched, no auth bypass); DOIs (Alon 87, KSV 09, Green 05, Kneser 53/56); arXiv ancillaries (21 scripts + corner_certificates.json).
- **SOP-9 on daizisheng/erdos-361:** single branch `main` (head dc36695cea), **zero PRs (open or closed)**; cited commit 5b5bfaf verified live (2026-12-17, "corner proofs follow the current Appendix B certificates"); root files MANIFEST.tsv / MODULE_MAP.tsv / PAPER_PROGRESS.md fetched; PAPER_PROGRESS declares "Finished", last full build 2026-12-17 16:05 (7993 jobs, 3m16s from empty build dir).
- **SOP-10 on author (daizisheng = Shisheng Li):** all 33 public repos enumerated, `isPrivate == false` throughout; **six sibling Erdős formalization repos** (erdos-168, -306, -786, -824, -1070, -971-lean), two TAOCP exercise repos (f7-ex106, f9-ex89), plus blockchain/infra repos. No HF profiles or personal pages linked by any author.
- **formal-conjectures:** FormalConjectures/ErdosProblems/361.lean fetched verbatim (definitions match the paper's Lean repo exactly); none of the 100 most recent open PRs touches ErdosProblems/361 — the "solved" marking has **not** yet landed upstream (a live gap).
- **Cycles: none** (pure outward DAG, paper → repos → files). CAPTCHA encountered: **0**.

## 5. SOP-19 Turn-0 interposition results

Run: `python3 -I -B tools/portal_ingest_interpose.py --title "<paper title>" --file interpose_input.txt --json > sop19_interpose.json` (input file = domain-stripped operator summary + key equations; tool output 12.5 KB). Pillar matrix: **5/7 pillars hit**; `rag_available: true`; archive = 1,846 nodes. Law-5 guard: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`. Honest adjudication per pillar:

### 5.1 pure_math_formal — GENUINE HIT (score 6; primary convergence)

Matched primitives: `formal_lean_certificate(4)`, `asymptotic_complexity_constructivity(1)`, `spectral_inertia_duality(1, "divisor" token only — spurious)`. Archive anchors: math0 / quotient-lp-bounds / incentre-lattices / point-charges; surfaced nodes: Track S204 (Farkas peeling), Track S21h (**Exact-Rational Witness to Pure-Init Lean 4.36.0 Certificate Compiler for Foundation-0/point-charges**), Track S105 (audit of solved-conjectures #569/#597).

- **Exact operator transfer #1 (toolchain identity):** The paper's verification stack is *verbatim* the expedition's S21h stack: exact-rational Python witnesses (stdlib `fractions`) + **Lean 4.36.0** + kernel-only axioms + leanchecker replay. Transfer: the S21h certificate-compiler pattern (rational witness → Lean theorem → axiom gate → leanchecker) applies as-is to this paper's Appendix B/D finite checks — several of which the authors note are also proved in Lean "in a different form". Zero vocabulary distance: both sides are literally `Fraction`-based exact checks with Lean 4.36.0 companions.
- **Exact operator transfer #2 (problem-family adjacency):** Foundation-0/math0 open PRs #185, #184, #183, #182, #181 are a live assembly line of *Erdős-problem exact-rate-bound proofs with rational certificates* ("Lower the Erdős 311 rate bound to 0.8127…", "Progress on Erdős problems 628, 155, 1210…"). The paper is the same operator class: **exact leading constant + finite certificate + Lean** for an Erdős problem, except its constant is a *function of n's divisibility lattice* rather than a single number. Transfer: math0's per-problem PR pipeline can host an Erdős-361-derived follow-up (e.g., Strike 1 below) with no process change.
- **Exact operator transfer #3 (three-way repo braid):** Track S105 already audits `1337isnot1337/solved-conjectures` (#569/#597), and P572/Wave 3O excavated that repo on 2026-12-11/12 — the same repo and the same days on which Davis's `results/erdos-361-critical` (cited as [10] in this paper) landed. No prior portal covers erdos-361-critical (verified: no node matches "361"/"subset sum" in the RAG). This paper + its Lean repo is a ready-made independent oracle for auditing that exact concurrent claim.
- **Obstruction (honest):** No prior expedition node contains Kneser-theory, sumset-growth, or removal-lemma operators; `spectral_inertia_duality` matched only via the token "divisor". The additive-combinatorics engine (Operators 6–8) is *new machinery* for the archive, not a rediscovery.

### 5.2 optimization_quantization — GENUINE HIT (score 4; two real convergences, one partial)

Matched primitives: `convex_covering_packing(2)`, `asymptotic_crossover_finite_regime(1)`, `discrete_sign_pruning_mask(1, weak token)`. Anchors: siliquant/weft.

- **Exact operator transfer #4 (staircase = codebook with forbidden codeword):** Theorem 1.6's three constructions are the exact mathematical shape of **lattice/codebook design under a forbidden point**: partition the cylinder [0,d]×G into additive layers (residue rays, interval bands, mod-p graded layers) maximizing truncated Haar measure subject to "target not in the generated monoid". S(d) = sup_k Leb(U_k ∩ [0,d]) is a rate–measure optimization over a countable codebook family with an explicit winner per row (Table 4 = the per-regime optimal codebook). SiliQuant's `convex covering` operator (covering radius / codebook cells under uniform measure) is the covering-dual of this packing-with-hole problem. One-way transfer, zero smuggling: *the paper's Theorem 1.6 can be stated as "the exact maximal fill of a codebook cylinder avoiding one codeword is the max of three explicit codebooks"* — usable as a solved extremal lemma in any future SiliQuant covering/packing duality study (compare Moissanite-Labs/siliquant PR #190 "Exact INT4 vs FP4 crest-factor crossover", which is a crossover-of-extremal-lattices study).
- **Exact operator transfer #5 (galactic vs. finite regime):** The paper's tower-type o(n) vs. bounded true error (Q2, data ≤ 13/5) is precisely SiliQuant's `asymptotic_crossover_finite_regime` operator (galactic algorithm / crossover horizon / hidden constants): an asymptotic theorem with effective-but-useless tower bounds whose finite regime is governed by completely different, tiny constants. Transfer: the expedition's crossover-analysis toolkit (explicit switchover estimation) is the right instrument for Q2/Q3 (extract a usable threshold from the removal bridge).
- **Obstruction:** `discrete_sign_pruning_mask` is a token-level match only (paper's "pruning" is branch-and-bound search pruning, not weight pruning); no quantization-noise operator appears in the paper. Do not braid SiliQuant training studies with this paper beyond the two transfers above.

### 5.3 architecture_silicon — SPURIOUS-WEAK HIT (score 2; obstruction, no transfer)

Matched: `fast_transform_fourier_hadamard(2)` via the DFT in Appendix A. **Obstruction:** the Fourier usage is a one-shot analytic-number-theory device (large-spectrum pigeonhole over K = ⌈8πh/δ⌉ arcs on the unit circle) on the cyclic group Z/ñZ, not a fast transform; no FWHT/Walsh/butterfly operator; no kernel/silicon content. The only honest statement: both sides use periodicity detection in a Fourier domain. **No transfer. Kill:** any proposed braid with HoloSphere/SiliKernels kernels on this basis fails at Turn 0.

### 5.4 verification_swarm — GENUINE HIT (score 2; methodological, plus live PR braid)

Matched: `eval_governance_efficiency(1)`, `asymptotic_mirage_mutation_gate(1)`. Anchors: Foundation-0/aletheia, audit-check/mutate, CS-26/CS-28.

- **Exact operator transfer #6 (zero-slack certificate chains ↔ audit gates):** The paper's Appendix B/D structure — every finite comparison re-expanded from a stored source certificate, evaluated at endpoints and kinks, generated by script from `corner_certificates.json`, with **zero-slack links flagged** (Appendix D: "the estimates entering these comparisons are used at full strength", margins 0 at knots) — is the same operator as Aletheia's dual-trust release gate (PR #162 "dual-trust release gate (Lean 4 + Python reference)") and Claim-to-Witness Tomography (PR #159): claim → machine-checkable witness → rigid gate that fails on any single weakened link. Transfer: Aletheia's `audit-check` receipt discipline (recorded outputs, fail-on-delta) is directly applicable to the paper's 21 ancillary scripts — run them, diff outputs against `anc/audit/*.txt`, and emit a receipt; the paper's own repo (PAPER_PROGRESS.md axiom-gate pattern, 722 native_decide axioms eliminated) shows the expedition-style axiom-gate discipline already at work in the wild.
- **Obstruction:** `asymptotic_mirage_mutation_gate` matched on tokens ("asymptotic", "gate") without operator identity; no mutation-testing content exists in the paper.

### 5.5 historical_heritage — WEAK GENUINE HIT (score 1; lineage only)

`classical_exact_operators(1)`: the paper is a direct modern link in the classical additive-combinatorics lineage — Cauchy (1813), Davenport (1935), Kneser (1953/56), Erdős–Graham (1980) — and the expedition's Bayt al-Hikma lineage-tracking operator (al-Kashi et al.) is *about* exactly this kind of transmissive classical-operator genealogy. **Transfer (documentation-grade):** a Bayt al-Hikma lineage note for "Cauchy–Davenport → Kneser → removal lemma → Erdős 361 solved" is a legitimate heritage-catalog entry, not a research braid.

### 5.6 bio_connectome — MISS (honest negative). No neural/biological operator of any kind.

### 5.7 physical_engineering — MISS (honest negative). aska-physical/optifab open PRs are all Lean-mechanics; the paper contains no continuous-mechanics, thermal, truss, or optical operator. No transfer.

### 5.8 Cross-check against Moissanite-Labs / Foundation-0 / aska-physical open PRs (live `gh pr list`, 2026-12-18)

- `Foundation-0/math0`: PR #185 "Erdős 311 rate bound… Erdős 1082" + four batch "Progress on Erdős problems" PRs → strongest live convergence (see 5.1).
- `Foundation-0/quotient-lp-bounds`: PR #17 "ring-loading uncrossing and exact signed cut bounds in pure Init", PR #18 "discrete walls from Tao's cyclic chain" — same exact-constant + pure-Init Lean discipline; ring-loading (also math0 PR #176, 24895/19996 upper bound) is a *rate-constant with divisibility obstruction* problem of the same general type (adjacent, not identical operators).
- `Foundation-0/incentre-lattices`: PR #123 "exact Q(√d) square-packing", PRs #127/128/136 (polycube covers, tilings) — discrete extremal-geometry packing with certificates; adjacent operator family (packing constants), no shared machinery.
- `Foundation-0/point-charges`: PR #34 "Pure-Init Lean 4.36.0 proofs" — toolchain identity with this paper's Lean 4.36.0 (transfer #1).
- `Moissanite-Labs/siliquant`: PR #190 (crossover), PR #196 (exact rational guards) — see transfers #4/#5.
- `Moissanite-Labs/weft`, `holosphere`: verification-harness discipline overlaps only methodologically (transfer #6 applies to weft's exact-check CI pattern; no math content overlap).
- `aska-physical/optifab`: no overlap (obstruction as in 5.7).

### 5.9 RAG archive hits worth recording

`astra:findings_astra_w3o_solved_conjectures_dec11` (251 verdicts on solved-conjectures, same repo/day as Davis [10]); `portal:P572` (solved-conjectures full excavation); `portal:P272` (teorth/erdosproblems + erdos-lean-proofs); `portal:P197/P235/P385/P417` (solved-conjectures and Erdős-family solvers); `portal:P615` (openai/math Dedekind ERH). **Erdős 361 itself: new territory for the archive** — no existing node covers it (verified by FTS + LIKE on 1,846 nodes).

## 6. Ranked frontier strikes (falsifiable, with kill gates)

### Strike 1 — Close Q3: exact formula F_{1/2}(n) = ⌈n/6⌉ + 1 for all even n ≥ 32 (and extract Davis's threshold)

**Operator target:** replaces the tower-type o(n) at c = 1/2 by an exact identity; directly adjudicates Davis [10] against the paper's data.
**Attack:** (a) extend the paper's branch-and-bound exact search (anc/check_values.py pattern, stdlib exact rationals) to even n in [102, 10⁴] with the reflection lower bound ⌈n/6⌉+1 as a candidate certificate — any single mismatch kills the formula; (b) prove the upper bound F_{1/2}(n) ≤ ⌈n/6⌉+1 for even n by unrolling the removal bridge at c = 1/2, d = 1/2, 6 | n: the budget is B = max{S(1/2), (1/2)δ, P_p(1/2)} = 1/6 (S(1/2) = 1/6 dominates), so the extremal family is the interval staircase U_2 = (1/3, 1/2) with endpoint restoration — the Appendix C machinery with k = 2 only; the crux is replacing the removal lemma's ε-deletion at this single d by a direct dyadic/parity argument.
**Kill gates:** (i) an even n ≥ 32 with F_{1/2}(n) ≠ ⌈n/6⌉+1 (found by search — instant kill); (ii) failure to bound the deletion below n^{1−δ} at d = 1/2 after 2 focused sessions — demote to "asymptotic-only in the 1/2-row" and record the obstruction. **Model: gpt-6.3-astra** (pure math) + deepseek-v4-pro for the search harness.

### Strike 2 — Close Q4: conceptual description of the six exceptional rows of S on [1/4, 1/2]

**Operator target:** the corners 79/280, 921/3080, 67/220, 23/60, 59/140, 37/84 are currently finite-check artifacts ("we claim no closed form").
**Attack:** prove a *finite-crossover theorem*: S(d) = max over a finite explicit family {Λ_i} of band-sum functions Leb(U_k ∩ [0,d]), k ≤ 10, on [1/4,1/2], and show no U_k with k ≥ 11 ever attains the envelope there (via Lemma 3.6-type d/m ≤ P_m ≤ σ(d) sandwich: for k ≥ 11 and d ≤ 1/2, P_k(d) ≤ max(1/(q(q+1)), d−1/q) at every corner). Then each corner is the unique crossing of two consecutive band-sums — **Turn-0 machine verification (exact rationals): all six corner identities confirmed**, e.g. row 1: 1/56 + (79/280 − 1/4) = 1/20 ✓; row 2: 3/110 + (921/3080 − 3/11) = 3/56 ✓; rows 3–6 ✓ (D−1/4 = 3/55, 1/30 + (23/60−1/3) = 1/12, 3/56 + (59/140−3/8) = 1/10, 37/84 − 1/3 = 3/28). The "conceptual description" is: corners = argmax switches of the finite band-sum family; the remaining content of Q4 is the k ≤ 10 finiteness proof.
**Kill gates:** (i) an exact-rational d* ∈ (1/4, 1/2] with Leb(U_k ∩ [0,d*]) > S(d*) for some k ≥ 11 (search over band sums) kills finiteness; (ii) if corners do not all reduce to two-band crossings, record the residual as a new obstruction class. **Model: gpt-6.3-astra**; finite checks in deepseek-v4-pro or local python3 -I -B.

### Strike 3 — Extend Theorem 1.6 beyond the half-line: compute V_G(ν; d) for d > 1/2

**Operator target:** Theorem 1.6 stops at d = 1/2; the c ≥ 1 integer behavior (F_c(n) = ⌊cn⌋ − ⌈n/2⌉) and Lemma 3.2's reflection identity P_m(v) = P_m(1−v) + v − 1/2 predict the extension V_G(ν; d) = d − 1/2 + B_G(ν; 1−d)… but Proposition 4.1's integer-level reflection carries a −1 offset and the window lemma's proof breaks for d > 1/2 (condition (b) degenerates), so the naive extension is **not** obviously true.
**Attack:** (a) exact-rational LP experiments: for G = Z/2, Z/3, Z/6 and d ∈ {3/5, 2/3, 3/4}, maximize μ_G(Ω; d) over admissible families discretized as finitely generated interval monoids (the compact-approximation Lemma 4.3 makes this legitimate up to ε); compare with d − 1/2 + B_G(ν; 1−d) and with the trivial bound d − (deficit at 1/2). (b) If the formula survives ~40 exact instances, attempt the proof by reflecting the cutoff: Ω ↦ time-reversed family about (1,ν) and re-running the two-window machinery at 1−d ≤ 1/2. (c) Any single counterexample instance (family beating d − 1/2 + B_G(ν; 1−d) by a positive rational margin) falsifies and yields instead a **fourth construction** — either way the strike pays.
**Kill gates:** (i) counterexample found → publish as new lower-bound construction, strike pivots to classifying the fourth extremal family; (ii) no counterexample and no proof after the reflection attempt → record d > 1/2 as an explicit open wall of the method (the window lemma genuinely needs t ≠ 1/2 symmetry). **Model: gpt-6.3-astra** (theory) + deepseek-v4-pro (LP harness).

### Strike 4 — Verification braid: S105-style audit of Davis's erdos-361-critical claim with this paper + Lean repo as oracle

**Operator target:** convert the three-way December 2026 collision (solved-conjectures [10] ↔ Wave 3O/P572 prior excavation ↔ this paper's Theorem 1.1 + Lean) into a settled verdict, and land the "solved" marker upstream.
**Attack:** (a) run the paper's 21 ancillary scripts against `anc/audit/*.txt` and emit an expedition receipt; (b) build daizisheng/erdos-361 at the pinned commit 5b5bfaf in a sandbox, confirm axiom gate (3 standard axioms) and 137-module leanchecker replay (noting the documented exit-139 all-at-once leanchecker limitation); (c) audit `results/erdos-361-critical/PROOF.md` (commit d169ea9): check Davis's stated F_{1/k} formulas against Γ_n(1/k) on the divisibility lattice (the paper's criterion after Corollary 1.3 predicts exactly where negative answers to Matijasevick 9.1 occur, c slightly above 1/3 with g(n) = 4 — verify Davis's counterexample satisfies it); (d) file the upstream formal-conjectures PR skeleton data (ErdosProblems/361.lean solved-marker) — **draft only, no push without explicit authorization (mission constraint)**.
**Kill gates:** (i) any ancillary script output diff against the recorded audit → escalates to a paper-bug report (would be major); (ii) Davis's formulas contradict Table 10's exact values on the overlap → Davis claim dies immediately; (iii) Lean build fails at the pinned commit on a standard toolchain → formalization-status downgrade. **Model: deepseek-v4-pro** (audit mechanics; H4 n/a — this is verification, not RL/ML) with **gpt-6.3-astra** adjudicating any mathematical discrepancy.

**Priority ranking:** Strike 4 (cheapest, highest certainty of producing a durable artifact within days, closes a live upstream gap) > Strike 1 (headline value: an *exact* formula; bounded risk) > Strike 3 (pure new theorem, genuine upside either way) > Strike 2 (conceptual cleanup; medium risk that the answer is "no simpler description exists").

## 7. Anti-skim attestation (K-11)

Entire paper read end-to-end: all 16 sections + Appendices A–D (C and D from LaTeX source, absent from arXiv HTML), including every numbered result (Thms 1.1/1.6/2.1/2.4/2.9/2.10; Props 2.6/2.8/3.3/3.8/3.9/4.1/4.4/4.5/5.7/6.4/10.4/10.5/11.11/11.12/12.1/12.4/12.6/12.7/13.1/13.3/A.1; Lemmas 2.5/3.1/3.2/3.6/3.7/4.2/4.3/5.1–5.6/5.9/6.1–6.3/7.1–7.3/8.2–8.13/9.x/10.1–10.5/11.1–11.14/12.2/12.5/12.9/13.2/13.4/B.2/B.3), all 11 tables (incl. Table 4's six rows and Table 10's exact values), Figures 1–3, the concurrent-work section, the four open questions, the Lean correspondence table, the bibliography (23 items), and the ancillary script suite listing. Zero skimming shortcuts taken; the HTML truncation (ends mid-B.5) was detected and repaired from source.

## 8. Files produced (this portal)

- `raw_paper.txt` (339 KB extracted full text), `raw_paper.html` (5.5 MB), `src/` (LaTeX + ancillaries), `raw_paper_meta.json`
- `link_dag.json` (SOP-9/10/18 link DAG, 0 cycles, 0 CAPTCHA)
- `interpose_input.txt` + `sop19_interpose.json` (SOP-16/19 Turn-0 interposition, 5/7 pillars hit)
- `FINDINGS.md` (≤35 lines), this `REPORT.md`

**No external repos were modified; no pushes made; Python used throughout was `python3 -I -B` (zero `__pycache__`).**
