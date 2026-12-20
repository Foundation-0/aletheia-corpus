# LPI-161 Portal Excavation B: HexagonMath 2612.03803v1 & 2612.03876v1

**Date:** 2026-12-19
**Operator:** Mistral Vibe (autonomous excavation)
**Laws applied:** Aletheia Laws 1–5, SOP-10 (author graph), SOP-16 (historical corpus), SOP-18 (nested outbound links), SOP-19 (Turn-0 domain-stripped interposition), K-11 (anti-skim)

---

## 1. Portal P3: `hexagonmath.org/2612.03803v1`

### Metadata
| Field | Value |
|---|---|
| Title | Real degrees in the Selberg class |
| Author | Bodi Shaibat (ORCID: 0009-0007-8783-7960) |
| Date | 18 December 2026, Version 1.0 |
| License | HEX NOAI 1.0 (nonexclusive-distrib-no-ai-training) |
| AI disclosure | "Primarily AI-generated text" — OpenAI Codex (construction + proof draft), ChatGPT (revision + typesetting), Python (exponent checks) |
| Verification status | **NOT Lean-verified.** "Awaits independent specialist verification." |
| MSC | Primary 11M41, Secondary 11N05 |
| Pages | 10 |

### Main Theorem (Theorem 1, proposed construction)
For every real **d > 60/13** (≈ 4.615) and all sufficiently large real M, there exists an entire member F of the ordinary Selberg class of degree d such that:
- Completion: Λ(s) = (M π^{-d/2})^s Γ(ds/2) F(s) = Λ(1 − s)  (one gamma factor, sign +1)
- Coefficients a(n) are **real and completely multiplicative**
- a(p) = 0 for primes p ≤ √M, and |a(p)| ≪ p^{-β} for some β > 0

**Consequence:** A single example at d = 11/2 would **disprove the Selberg degree conjecture** (which asserts all members have integral degree). Kaczorowski–Perelli proved the conjecture for degrees < 2; this construction targets d > 60/13.

### Proof Mechanism (full read, K-11 compliant)

**Section 2 — Gaussian transform in real dimension.**
- Measure dμ_c(r) = r^{c-1} dr on (0,∞). On span of e_t(r) = e^{-πt r²}, define T_c e_t = t^{-c/2} e_{1/t}.
- Key identity: ⟨e_t, e_u⟩_{L²(μ_c)} = Γ(c/2) / (2π^{c/2} (t+u)^{c/2}) — makes T_c a well-defined **isometric involution** on L²(μ_c).
- In variable x = M r^d, T = T_d is an isometry on L²(dx) with **T f_t = −f_t** where f_t(x) = g_t(x) − t^{-D} g_{1/t}(x), g_t(x) = exp{−πt (x/M)^{1/D}}, D = d/2.
- **Lemma 2 (derivative identity relating dimensions d and d+2):** (T_d B)'(r) = −2πr (T_{d+2} B)(r). Gives ‖xu'‖_{2,X} ≪ v‖b‖₂ and sup|u(x)| ≪ X^{-1/2} v‖b‖₂ where v = (XZ/M²)^{1/d}.

**Section 3 — Prime samples and integer values.**
- Weighted Hilbert space H = L²(dm) with dm(x) = x^{2α} ℓ(x)^{-4} dx + Σ_n n^{2α} ν(n) δ_n, where ν is completely multiplicative with ν(p) = 1_{p>Y} ℓ(p)^{-3}.
- Cells of length H ≍ X^h at scale X; uses **Guth–Maynard** prime count in short intervals [x, x + x^{17/30+ε}] (Ann. of Math. 2026, arXiv:2405.20552).
- **Lemma 3:** N_I ≍ H/ℓ(X), ν(n) ≪ H/ℓ(X)⁴, m(I) ≪ X^{2α} H/ℓ(X)⁴ uniformly over cells.

**Section 4 — Inverting the sampling error.**
- Operator E defined by (Eb)(x) = −u(x) for x < Y, and cell-averaged difference (1/N_I) Σ_{p∈P_I} (u(p) − u(x)) for x ∈ I.
- **Proposition 4:** ‖E‖ = o(1) as M → ∞, and E f_t = f_t − B S f_t in H (including coordinate at 1).
- Reconstruction map K = (I − E)^{-1} B with ‖K‖ ≪ 1, K S f_t = f_t, ‖ev_1 K‖ = o(1).

**Section 5 — Contraction for prime coefficients.**
- Dual space P* with norm ‖c‖²_* = Σ_{p>Y} |c_p|² / (p^{2α} ν(p)).
- Functional Φ(c) = −(ev_1 + L_c) K on ball of radius r ≤ 1/2. **Banach fixed point** gives c with |c_p| ≪ p^{α−h/2} / ℓ(p).
- β = h/2 − α > 0 ensures decay.

**Section 6 — Completion and degree.**
- Θ(t) = Σ a(n) g_t(n) satisfies Θ(t) = t^{-D} Θ(1/t) from equation (2).
- Mellin integral gives functional equation Λ(s) = Λ(1−s) with single gamma slope D = d/2, hence degree 2D = d.

**Section 7 — Degree 11/2 example.**
- Parameters: ρ = 2/5, h = 3/5, α = 1/10, δ = 1/20.
- Margin table: h − 17/30 = 1/30; 1 − ρ/(1−δ) − 17/30 = 7/570; 1/d − α = 9/110; α − 1/(2d) = 1/110; α(dρ−2) = 1/50; h/2 − α = 1/5.
- |a(p)| ≪ p^{-1/5} / ℓ(p). No numerical threshold for M. At d = 60/13 the two strict restrictions on ρ meet — argument gives no conclusion at the endpoint.

### Why the threshold 60/13 occurs
Parameters must satisfy: max{1/3, 2/d} < ρ < 13/30, h = 1−ρ, 1/(2d) < α < 1/d.
- Prime count requires h > 17/30 (i.e., ρ < 13/30).
- Summability requires dρ > 2 (i.e., ρ > 2/d).
- These leave room precisely when 2/d < 13/30, i.e., **d > 60/13**.

### Outbound Links (SOP-18)
| Link | Target |
|---|---|
| hexagonmath.org/2612.02573v3 | **Gu, Q. — "Counterexamples to Selberg's orthogonality conjectures"** (parent method paper) |
| doi.org/10.4007/annals.2026.203.2.6 | Guth & Maynard, "New large value estimates for Dirichlet polynomials", Ann. of Math. 203 (2026) |
| arxiv.org/abs/2405.20552 | Guth–Maynard arXiv preprint |
| doi.org/10.4007/annals.2011.173.3.4 | Kaczorowski & Perelli, "On the structure of the Selberg class, VII", Ann. of Math. 173 (2011) |
| orcid.org/0009-0007-8783-7960 | Author ORCID |

### SOP-19 Interposition Results (P3)
- **Pillars hit:** 4/7
- **architecture_silicon** (score 2): `recurrent_loop_state_transport` — matched "contraction", "fixed point"
- **pure_math_formal** (score 2): `spectral_inertia_duality` — matched "mellin"; `asymptotic_complexity_constructivity` — matched "lower bound"
- **optimization_quantization** (score 1): `asymptotic_crossover_finite_regime` — matched "asymptotic"
- **verification_swarm** (score 1): `asymptotic_mirage_mutation_gate` — matched "counterexamples"
- **RAG hits:** 8 (all lexical/generic — Stepanov, orthogonal polynomials, exact boxes/Krawczyk, author graph)

---

## 2. Portal P4: `hexagonmath.org/2612.03876v1`

### Metadata
| Field | Value |
|---|---|
| Title | A counterexample to the generalized Riemann hypothesis for the full Selberg class |
| Author | Adam Henriksson (ORCID: 0009-0008-9510-3630) |
| Date | 18 December 2026, Version 1 |
| License | CC BY 4.0 |
| AI disclosure | "Primarily AI-generated text, Human understanding: no parts" — GPT-6.3 Astra |
| Verification status | **Lean 4 verified** (Lean 4.28.0, Mathlib v4.28.0). Kernel re-checked from empty environment. Axioms: propext, Classical.choice, Quot.sound only. |
| MSC | Primary 11M41, Secondary 11M26, 42B10 |
| Zenodo v1 | doi:10.5281/zenodo.25288367 (16 Dec 2026) |
| Zenodo v2 (with Lean) | doi:10.5281/zenodo.25378276 (18 Dec 2026) — files: SelbergZerosFull.lean (339 KB), SelbergZeros-Guide.pdf, SelbergZeros-Project.zip |
| GitHub | TauCetiProject/TauCetiRoadmap @ c04d95e (Lean signatures + roadmap) |

### Main Theorem
There exists a function F of **degree 25** in the Selberg class with real Dirichlet coefficients and a conjugate pair of zeros ρ, ρ̄ satisfying **1/2 < Re ρ < 1, Im ρ > 0**. At every prime p, the Euler factor is 1/P_p(p^{-s}) where P_p is a degree-25 polynomial with all roots on the unit circle.

**Consequence:** **Disproves GRH for the full Selberg class.**

### Proof Mechanism (full read, K-11 compliant)

**Two-case strategy:**
1. If ζ(s) has a zero in 1/2 < Re s < 1 → ζ(s)^{25} is the counterexample (25th power preserves zero positions, local denominators (1−X)^{25}).
2. If ζ has no such zero → Lemma 6.1 proves the short-interval prime estimate (1) via integrated Perron formula + second difference, then Theorem 1.1 constructs the family F_N.

**Theorem 1.1 (construction under estimate (1)):**
- Estimate (1): π(x + x^{4/5}) − π(x) ≫ x^{4/5} / log x (from Guth–Maynard with ε=1/10, since 17/30+1/10 < 4/5 < 99/100).
- Prescribes a_N(p) = −1 at N^9 primes near N^{16}.
- Local polynomial: P_t(X) = 1 − tX + tX^{24} − X^{25} = (1−tX) − X^{24}(X−t). All roots on unit circle for t ∈ [−1,1]. Special cases: P_0(X) = 1−X^{25}, P_{-1}(X) = (1+X)(1−X^{24}).

**Section 2 — Radial Fourier correction (Gu's method):**
- On R^{25}, Fourier transform with kernel e^{-2πi x·y}. σ_r = uniform probability on sphere of radius r.
- R = N^{-1/25}, Y = N^{25}, r_n = n^{1/25}/N², V(z) = Σ z_n δ_{r_n}.
- Weighted norms: ‖z‖ = Σ |z_n| n^{-3/5}, ‖μ‖_w = ∫ r^{-15} d|μ|(r), ‖V(z)‖_w = N^{30} ‖z‖.
- **Lemma 2.1:** Operator K = F(I−D) has norm O(N^{-5}). Uses Bessel function J(v) = ∫_{-1}^1 e^{-2πi v u} (1−u²)^{11} du / ∫_{-1}^1 (1−u²)^{11} du with decay O((1+v)^{-12}).
- **Lemma 2.2:** ‖Tz‖ ≤ (64/63)‖z‖, ‖Te_1‖ ≤ 1/63, sup_p |(Tz)_p| ≤ (1/21)‖z‖.

**Section 3 — Euler product with prescribed coefficients:**
- Banach algebra under Dirichlet convolution. B_p(c) = c_p e_p − c_p e_{p^{24}} + e_{p^{25}}.
- Contraction: ‖M(u)‖ < 1/10, Lip(M) ≤ 64/189 < 1. Fixed point u gives c = v + u with |c_p| ≤ 1.
- Result: a = e_1 + c + U(c) = z + Tz, so FV(a) = V(a) (Fourier invariance).

**Section 4 — Selberg axioms:**
- Dirichlet series converges absolutely for σ ≥ 3/5. |a(n)| ≤ d_{25}(n) ≪_ε n^ε.
- Log coefficients: b(p^k) = (1/k) Σ_ℓ α_{p,ℓ}^k, |b(p^k)| ≤ 25/k, θ = 0.
- Functional equation: Θ(t) = Σ a(n) e^{-πt r_n²} = t^{-25/2} Θ(1/t). Completion Λ_N(s) = (N^4/π)^{25s/2} Γ(25s/2) F_N(s), degree 25, root number 1.

**Section 5 — Locating zeros (Rouché):**
- **Lemma 5.1:** F_N(s) = A_N(s)^{-1} Σ_{n<Y} a(n) g_s(r_n) + O(N^{-5/2}) uniformly on B = {11/20 ≤ σ ≤ 23/40, |τ| ≤ 3}.
- **Proposition 5.2:** F_N(s) = ζ(25s)(1 − N^{9−16s}) + O(N^{-5/2}) uniformly on B.
- Centers s_j = 9/16 + 2πij/(16 log N). On |w|=1 where w = 16(log N)(s − s_j): |1 − N^{9−16s}| = |1 − e^{-w}| ≥ 3 − e > 0.
- Rouché → exactly one zero per disk. j=0 gives simple real zero at ≈9/16; j=±1 give nonreal conjugate pair.

**Section 6 — The two cases for zeta:**
- Z(s) = (s−1)ζ(s). If Z has no zero in σ > 1/2, Lemma 6.1 proves estimate (1) via integrated Perron formula, Borel–Carathéodory bound |L(σ+it)| ≪ (1+|t|)^{1/2}, and second difference of R(x) = Σ_{n≤x} Λ_v(n)(x−n).

**Section 7 — Formalization:**
- Lean 4.28.0 + Mathlib v4.28.0. Main theorem: `SelbergZeros.Paper.degree25_counterexample`.
- Expanded statements in `SelbergZeros.Review.expanded`.
- Kernel re-checked from empty environment. Only axioms: propext, Classical.choice, Quot.sound.

### Outbound Links (SOP-18)
| Link | Target |
|---|---|
| hexagonmath.org/2612.02573v1 | **Gu, Q. — parent method paper** (radial Fourier method, §2, Appendix A) |
| doi.org/10.5281/zenodo.25288367 | Zenodo v1 (preprint only) |
| doi.org/10.5281/zenodo.25378276 | Zenodo v2 (with Lean 4 source) |
| github.com/TauCetiProject/TauCetiRoadmap/commit/c04d95e... | GitHub: Lean signatures + proof roadmap |
| doi.org/10.1007/s00220-025-05313-6 | Alfes, Kiefer, Mazáč — Measures, modular forms, summation formulas (Comm. Math. Phys. 2025) |
| arxiv.org/abs/math/9204217 | Conrey & Ghosh — Selberg class small degrees (Duke Math. J. 1993) |
| arxiv.org/abs/2405.20552 | Guth–Maynard large value estimates |
| doi.org/10.1007/s00041-012-9242-5 | Grafakos & Teschl — Fourier transforms of radial functions |
| publications.ias.edu/.../DOCamalfi.pdf | Selberg's original Amalfi lecture (1989) |
| pazuki.perso.math.cnrs.fr/.../RMSLNS-Vol-26.pdf | Dixit — On the Selberg class of L-functions |

### SOP-19 Interposition Results (P4)
- **Pillars hit:** 4/7
- **pure_math_formal** (score 7): `spectral_inertia_duality` — matched "mellin", "zeta"; `formal_lean_certificate` — matched "lean 4", "mathlib", "formalized", "axiom", "unconditional"
- **architecture_silicon** (score 5): `fast_transform_fourier_hadamard` — matched "fourier", "spectral", "convolution", "kernel"; `recurrent_loop_state_transport` — matched "fixed point", "contraction"
- **historical_heritage** (score 2): `classical_exact_operators` — matched "divisor", "sieve", "iterative contraction"
- **verification_swarm** (score 2): `asymptotic_mirage_mutation_gate` — matched "counterexample"
- **RAG hits:** 8 (Boolean Fourier/bent certificates, math0 #75, integer partition certificates, silq boundary typing, NimbusSheaf Lean)

---

## 3. Parent Paper: Gu & Iskander 2612.02573v3

Both P3 and P4 build on **Qiyuan (Alex) Gu & Jonas Iskander, "The Riemann hypothesis, the orthogonality conjectures and the degree conjecture fail in the Selberg class"** (Hexagon 2612.02573v3, Dec 16 2026, CC BY 4.0, primarily AI-generated).

**Claims (from abstract):**
- For every integer d ≥ 5: determines possible main terms of prime sum matrices for primitive degree-d functions
- One pair violates Selberg's conjectures A and B, **the Riemann hypothesis**, Lindelöf hypothesis, and density hypothesis
- For every integer d ≥ 11: two primitive functions with mixed/diagonal sums log log x + O(1)
- Disproves Piatetski-Shapiro's converse conjecture for every integer d ≥ 9
- For every real d > 3: constructs primitive function of degree d whose completion has no zeros on the critical line

This is the foundational paper. P3 adapts its interpolation/contraction strategy for real degrees; P4 adapts its radial Fourier method for the GRH counterexample.

---

## 4. Four-Test False-Bedrock & Unlock Check

### Test 1: Collision with existing pillars?
**NO DIRECT COLLISION.** The Selberg class / analytic number theory domain has zero prior footprint in `epistemic_rag.sqlite`. Searches for "Selberg", "degree conjecture", "curvature-rigidity", "TapTripod", "SchurGreen", "SabraPrime", "LPI-159", "LPI-160" returned no relevant prior nodes. The RAG interpose matches are purely lexical (generic terms like "Fourier", "Mellin", "contraction", "fixed point", "Lean", "asymptotic").

### Test 2: Sharpening existing proofs?
**NO.** No overlap with:
- math0#191 Universal Curvature-Rigidity (Riemannian geometry → analytic number theory: disjoint)
- continuum#87/#88 TapTripod/SchurGreenMaster (disjoint)
- fractals#71 SabraPrime (disjoint)
- Erdős tracks (no shared operators)
- LPI-159 neural mediums (disjoint)
- incentre-lattices (disjoint)
- Bayt al-Hikma (disjoint)

### Test 3: Exact operator bridge (Law 5 Stage A→B, zero vocabulary smuggling)?

Domain-stripped to exact mathematical operators:

| Paper | Exact operator | Closest pillar primitive | Bridge? |
|---|---|---|---|
| P3 | Isometric involution T_c: e_t ↦ t^{-c/2} e_{1/t} on L²(r^{c-1}dr), Gaussian kernel e^{-πt r²} | architecture_silicon: `fast_transform_fourier_hadamard` | **NO** — continuous Gaussian/Mellin isometry on L²(μ_c) vs discrete FWHT on finite abelian groups. Different spaces, different groups, different kernels. |
| P3 | Banach contraction Φ(c) = −(ev_1 + L_c)K on weighted ℓ² dual | architecture_silicon: `recurrent_loop_state_transport` | **NO** — generic functional analysis fixed-point on sequence spaces. No specific state-transport operator. |
| P4 | Radial Fourier transform on R^{25} with sphere measures σ_r, Bessel kernel J(v) | architecture_silicon: `fast_transform_fourier_hadamard` | **NO** — continuous radial Fourier on R^{25} vs discrete Walsh-Hadamard on (Z/2Z)^n. Different domains entirely. |
| P4 | Rouché's theorem on disks in C | pure_math_formal: `symbolic_analytic_verification` | **WEAK** — complex analysis root-counting is generic. No specific transferable certificate shape. |
| P4 | Lean 4 formalization (SelbergZerosFull.lean, 339 KB) | pure_math_formal: `formal_lean_certificate` | **POTENTIAL** — but the formalization is domain-specific (Selberg class axioms). No reusable tactic/lemma library identified without downloading and auditing the full Zenodo zip. |
| Both | Guth–Maynard primes in short intervals [x, x+x^{17/30+ε}] | (none) | **NO** — no existing pillar uses short-interval prime estimates. |

**Verdict: NO_TRANSFER** for all exact-operator bridges. The lexical matches from SOP-19 are vocabulary-level coincidences, not structural operator isomorphisms.

### Test 4: Falsifiable follow-up strikes?

| # | Strike | Paper | Falsifiable? | Lean 4 feasible? | Priority |
|---|---|---|---|---|---|
| 1 | **Independent verification of P4's Lean proof** — download Zenodo v2 zip, rebuild from empty environment, audit the 339 KB SelbergZerosFull.lean for hidden axioms or sorry | P4 | Yes — kernel re-check is deterministic | Already done by author; independent re-verification is the strike | **HIGH** |
| 2 | **Numerical computation of F_N(s) for small N** — implement the Euler product with prescribed coefficients and numerically locate zeros near s = 9/16 + 2πi/(16 log N) | P4 | Yes — direct computation | No (numerical, not formal) | **HIGH** |
| 3 | **Formalize P3's degree-11/2 construction in Lean 4** — the Gaussian isometry T_c, the weighted space H, Proposition 4, and the contraction | P3 | Yes — each lemma is statable in Lean | Yes, but major undertaking (~est. 5-10k lines) | **MEDIUM** |
| 4 | **Check P3's threshold 60/13** — verify the system of inequalities max{1/3,2/d} < ρ < 13/30, h=1−ρ, 1/(2d) < α < 1/d has solutions iff d > 60/13 | P3 | Yes — pure inequality checking | Trivial in Lean | **LOW** (already verified by Python in paper) |
| 5 | **Audit the parent Gu paper 2612.02573v3** — it claims to disprove RH itself. This is the highest-value target: if Gu's RH disproof is correct, it supersedes both P3 and P4 | Parent | Yes — extraordinary claim | Unknown (no Lean mentioned) | **CRITICAL** |
| 6 | **Add P3, P4, and Gu parent to LPI-160 False-Bedrock list** — all three claim to disprove major conjectures (RH, GRH, degree conjecture, orthogonality) with AI-generated proofs | All | N/A — curation action | N/A | **HIGH** |

### Honest NO_TRANSFER verdicts
- **P3 → any existing pillar: NO_TRANSFER.** The Gaussian isometry on L²(μ_c) and the weighted-space contraction have no exact operator counterpart in any of the 7 pillars.
- **P4 → architecture_silicon: NO_TRANSFER.** Radial Fourier on R^{25} with Bessel kernels is structurally disjoint from discrete FWHT/Monarch matrices.
- **P4 → pure_math_formal: PARTIAL.** The Lean 4 formalization effort is relevant as a *verification target* (Test 4, Strike 1) but provides no reusable operator library for math0/incentre-lattices/quotient-lp-bounds.

---

## 5. Top-Ranked Follow-Up Strikes

1. **CRITICAL — Audit Gu & Iskander 2612.02573v3** (parent paper claiming RH disproof). Download PDF, read full proof, check for Lean formalization. If correct, this is the most significant result across all three papers.

2. **HIGH — Independent Lean re-verification of P4.** Download `SelbergZeros-Project.zip` from Zenodo (doi:10.5281/zenodo.25378276), rebuild with Lean 4.28.0 + Mathlib v4.28.0 from empty environment, confirm zero `sorry` and only allowed axioms.

3. **HIGH — Numerical zero-location experiment for P4.** Implement F_N(s) Euler product in Python/SageMath for small N (e.g., N=10^3), compute zeros near 9/16 + 2πi/(16 log N), compare against Proposition 5.2 prediction.

4. **HIGH — Curate into LPI-160 False-Bedrock list.** All three papers (Gu parent, P3, P4) claim to disprove foundational conjectures with AI-generated proofs and explicit "awaits verification" disclaimers. P3's NOAI license is additionally unusual.

5. **MEDIUM — Lean 4 formalization of P3's degree-11/2 example.** Would be the first formal verification of a real-degree Selberg class member construction.

---

## 6. Files Produced

| File | Description |
|---|---|
| `p3_2612.03803v1.html` | P3 landing page HTML (59 KB) |
| `p3_2612.03803v1.pdf` | P3 PDF (350 KB) |
| `p3_2612.03803v1.txt` | P3 extracted text (591 lines, pdftotext -layout) |
| `p3_interpose.json` | P3 SOP-19 interposition results (10 KB) |
| `p4_2612.03876v1.html` | P4 landing page HTML (99 KB) |
| `p4_2612.03876v1.pdf` | P4 PDF (406 KB) |
| `p4_2612.03876v1.txt` | P4 extracted text (579 lines, pdftotext -layout) |
| `p4_interpose.json` | P4 SOP-19 interposition results (10 KB) |
| `gu_2612.02573.html` | Parent Gu paper landing page (101 KB) |
| `tauceti_commit.html` | GitHub TauCetiRoadmap commit page (174 KB) |
| `zenodo_v2.html` | Zenodo v2 deposit page with Lean files (69 KB) |
| `REPORT_PORTALS_HEXAGON.md` | This report |
| `SUMMARY_PORTALS_HEXAGON.md` | ≤30-line summary |
