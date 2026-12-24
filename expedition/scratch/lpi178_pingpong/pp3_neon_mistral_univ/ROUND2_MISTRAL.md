# Round 2 (Model B — Vibe Mistral 5 Flash): Adversarial Critique & Unlocks on `ROUND1_NEON.md` (`LPI-178`)

Verification campaign: `scratch_r2/verify_r2_semiring_hensel.py` and `scratch_r2/verify_r2_mobius_belyi_matrices.py` — exact `int`/`Fraction` only, 0 floats, 0 bare `assert` (explicit check-and-raise). **All checks PASS.** Nothing below is rubber-stamped; every claim is marked CONFIRMED / REFUTED / NEEDS-HYPOTHESIS / BOUNDARY-BUG, with the two headline results being a **refutation of the implied dichotomy** (a third regime exists) and a **refutation of the target-level regime split** (the real bifurcation is gauge-level).

## 0. Verdict table

| Round-1 claim | Verdict | Evidence |
|---|---|---|
| `semiring_bifurcation` (both iffs) | CONFIRMED | hand proof + Γ₃ consistency check |
| `idempotent_not_addCancellative` | CONFIRMED | cancellation on `1⊕1 = 1⊕0` gives `1=0` |
| Implicit exhaustiveness: every `RigiditySemiring` is Idempotent **or** AdditivelyCancellative | **REFUTED** | §2: explicit third regime Γ₃ |
| Module-1 "uniform across both targets" theorems carry unifying weight | **REFUTED (thin bridge)** | §1: they are triangle bookkeeping; real bifurcation is gauge-level |
| `ultrametric_sharp_dominance` in idempotent Γ | CONFIRMED (but only regime-II-relevant axis is the gauge) | §1 |
| `gram_cauchy_schwarz` division-free witnesses | CONFIRMED, hidden hypothesis: `M` must be an **R-module** | §4 |
| 4-point defect & Schoenberg identities | CONFIRMED (hold for *any* symmetric bilinear `B`) | §4, exact on 300 random samples |
| `binary_cone_nonneg_iff` over `ℤ` | CONFIRMED, but proof must route through `Frac(R)` | §4 |
| Rectangular dyadic lock `τ(A₁⋯A_{2^m})^{2^m} ≤ ∏S_{2^m}(A_k)` | CONFIRMED on 300 random rectangular cycles (m=1,2) | §4 |
| Equality in general rectangular 4-cycle characterized by normality | **REFUTED** | §4: nilpotent non-normal equality counterexample; true condition = simultaneous SVD alignment |
| `S_{2^m}(A)=0 ⟹ A=0`, `gram_root`/`dyadic_root` | NEEDS-HYPOTHESIS (faithfulness/anisotropy/root-uniqueness axioms unstated) | §4 |
| `UnitSlopeMap p W H ⟹` constructive unique Hensel lifting | CONFIRMED — but proof is a **finite bijection/counting argument**, not the linear digit formula | §3 |
| Linear closed-form Newton–Hensel digit update follows from `UnitSlopeMap` | **REFUTED for p≥5 non-polynomial H** | §3: explicit p=5 counterexample; automatic only for p∈{2,3} or polynomial H at k≥1 |
| `CurvatureDominant` needed for lifting | REFUTED as necessary; CONFIRMED as sufficient for the *closed form* | §3 |
| Curvature-collision iff `v_p(C(p,2)p^{2s}) > s+1 ⟺ (p>2 ∨ s≥2)` | **BOUNDARY-BUG at s=0** (fails for every odd p); holds for s≥1 | §5 |
| `x + p^s x^d` global nonlinear p-adic isometry | CONFIRMED (grid p∈{2,3,5,7}, s∈{1,2,3}, d∈{2..5}) | §5 |
| Möbius identity + exact count `C(k+2,2)−⌊k/2⌋` | CONFIRMED k=1..25, with exact collision mechanism identified | §5 |
| Belyi degree-18 cross-prime minimality | CONFIRMED by **exact** search — and the pair is **unique** at D=18 | §5 |
| `(O1)–(O4)` pairwise independent | NEEDS-REFREAMING: not propositions in one theory; four separate certificates | §5 |
| `Q_syz` flip "54/53 > 1 > 54/55" | NOT VERIFIABLE — `Q_syz` formula never stated in Round 1 | §5 |

---

## 1. Attack 1 — Law-5 audit: `RigiditySemiring`+`GaugedCurvature` is a thin bridge, and the regime split is on the wrong axis

**What Module 1 actually proves uniformly.** Items (3) `gauged_perturbation_upper` and (4) `gauged_composition_bound` are one-line triangle-inequality bookkeeping (`|L+K| ⪯ |L|⊕|K|`, then distributivity). They hold for *any* gauge into *any* ordered semiring — no bifurcation, no curvature, no rigidity content. Item (5) `ultrametric_sharp_dominance` genuinely needs idempotence of Γ, but then it only ever applies to `TropTarget`. So the "uniform across BOTH targets" content of Module 1 is: trivialities + a regime-II-only theorem. That is exactly the vocabulary-smuggling smell Law-5 exists to catch: two separate theories (ordered-ring Gram theory; valuation theory) glued by a disjunction in the target type.

**The conflation (the real find).** Round 1 puts the Archimedean/ultrametric bifurcation in the **target** semiring (`ArchTarget` vs `TropTarget`, split by `1⊕1`). But the mathematically operative bifurcation is in the **gauge**, and both regimes coexist inside a *single* target:

- `|·|_p : ℚ → ℝ_{≥0}` (the p-adic absolute value) maps into `ArchTarget ℚ` — a non-idempotent, additively cancellative target — yet satisfies the strong triangle inequality and sharp dominance. All of Round 1's Regime-II machinery (Hensel lifting, tree isometries, `#252`/`#260`/`#262`) survives verbatim if gauged into `ℝ_{≥0}` via `x ↦ p^{−v_p(x)}`.
- `|·|_∞ : ℚ → ℝ_{≥0}` maps into the *same* target and is Archimedean.

So `ArchTarget` does **not** imply "Archimedean regime", and `TropTarget` is not required for "ultrametric regime". Conversely, Round 1's Regime-I theorems (Cauchy–Schwarz, Gram root, Schatten locks, Floquet) are theorems about the **ordered source domain `R`**, not about properties of Γ — additive cancellation of the *target* is nearly irrelevant to them. The target-level dichotomy is real mathematics but **orthogonal** to the gauge-level dichotomy that drives every application. As architected, Module 1 cannot even *state* the true bifurcation.

**Unlock A (retype the split at gauge level).** Define a `Gauge N : R → Γ` over a commutative ring `R` into a `RigiditySemiring Γ`: `N(0)=0`, `N(1)=1`, `N(ab)=N(a)⊙N(b)`, `N(a+b) ⪯ N(a)⊕N(b)`. Call `N` **non-Archimedean** if `N(n·1_R) ⪯ 1_Γ` for all `n∈ℕ`, **Archimedean** if `N(2·1_R) ≻ 1_Γ`. Then prove, uniformly in Γ:

- **U1 (idempotent target forces non-Archimedean gauges).** Γ idempotent ⟹ every gauge `N` satisfies `N(n·1) ⪯ 1_Γ` (induction: `N(1⊕…⊕1) ⪯ max N(1) = 1`). So idempotent targets admit *only* ultrametric-flavored gauges — a genuine, non-trivial uniform constraint.
- **U2 (binomial gauge law — the proposed deeper uniform theorem).** For every gauge `N`, every `x,y∈R`, `n≥1`:
  `N((x+y)^n) ⪯ ⨁_{k=0}^{n} N(C(n,k)) ⊙ N(x)^k ⊙ N(y)^{n−k}`.
  Proof: binomial theorem + finite triangle + multiplicativity — fully formalizable in pure `Init`. **Corollary (idempotent Γ):** since `N(C(n,k)) ⪯ 1` by U1, the RHS collapses to `max(N(x),N(y))^n` — the *ultrametric binomial law*, which is the single engine behind sharp dominance, Hensel lifting, and tree rigidity. **Corollary (Arch gauge into ℝ≥0):** the factors `N(C(n,k)) = C(n,k)^c` grow — the engine of Archimedean expansion (e.g. the Möbius quadratic growth of §5). The bifurcation is thus **exactly located at the integer gauge** `ι_N : n ↦ N(n·1_R)`: Regime II is `ι_N ≡ 1`, Regime I is `ι_N` growing, and mixed behaviors are the unclassified middle.
- **U3 (orthogonality witness, must be a formal negative control).** `|·|_p` and `|·|_∞` into the *same* `ArchTarget` realize both gauge classes — proving the target-level split cannot substitute for the gauge-level split.
- **U4 (sharpened impossibility boundary).** What **cannot** hold uniformly before the gauge bifurcates: (a) sharp dominance — needs `ι_N ≡ 1` *and* idempotent Γ (U1+U2 show exactly where it enters); (b) quadratic polarization `(x−y)² = x²−2xy+y²` — impossible in *any* semiring target (no subtraction), so all polarization-based laws (Cauchy–Schwarz, Schatten equality cases) must be sourced from an ordered **ring** `R`, never from Γ; (c) any uniform theorem mentioning integer multiples must keep `N(C(n,k))` symbolic — U2 is the boundary case.

**Unlock B (bonus provable theorem for Module 1).** *Any **finite** `RigiditySemiring` with `0≺1` is the Boolean semiring `{0,1}` (hence idempotent).* Proof: finite + mult-cancellation ⟹ `M_c : x↦x⊙c` is bijective for every `c≻0`, so every `c≻0` has an inverse. No `a` with `0≺a≺1` exists (else `a ≻ a² ≻ a³ ≻ …` strictly — `a²=a` would cancel to `a=1` — an infinite descending chain in a finite carrier). Then no `c≻1` exists (its inverse `x≻0` satisfies `x⪰1`, giving `1 = x⊙c ⪰ c ≻ 1`, contradiction). So Γ=`{0,1}` and `1⊕1=1`. This gives Round 3 a real, non-trivial Module-1 theorem and shows Regimes II/III inherently require infinity.

---

## 2. Attack 2 — Third regime hunt: **a third regime EXISTS** (dichotomy exhaustiveness REFUTED)

Round 1's L2/L3 split `RigiditySemiring` into Idempotent vs AdditivelyCancellative and treated `1≺1⊕1` as the Archimedean regime. The iffs themselves are correct (I re-proved both: `1⊕1=1 ⟺ ⊕=max` via `a⊕b ⪯ b⊙(1⊕1)=b` and `a⊕b ⪰ b`; `1≺1⊕1 ⟺ ∀a≻0, a≺a⊕a` via strict monotonicity of `a⊙·` from mult-cancellation). But **exhaustiveness is false**: `1≺1⊕1` does **not** imply additive cancellation.

**Counterexample Γ₃ (the leading-term Laurent semiring).** Carrier `{(0,−∞)} ∪ (ℕ_{≥1} × ℤ)`, written `0_Γ = (0,−∞)` and `(a,k)` for `a≥1`; lexicographic order (`a` dominant, then `k`); operations
`(a,k) ⊕ (b,m) = (a+b, max(k,m))`, `(a,k) ⊙ (b,m) = (ab, k+m)`.
Equivalently: `ℕ[t,t⁻¹]` (Laurent polynomials, ℕ coefficients) modulo the congruence "same leading term", i.e. lower-order terms are absorbed: `a t^k + b t^m = (a+b) t^{max(k,m)}`.

**Axiom verification** (hand proof + exhaustive window check in `verify_r2_semiring_hensel.py`, all PASS): commutative semiring (distributivity is Boolean/tropical distributivity `k+max(m,n) = max(k+m,k+n)`); total lex order; `0⪯x`; `0≺1=(1,0)`; both ops monotone (the delicate case `ab=a'b'` with `a≤a'`, `b≤b'`, all `≥1` forces `a=a'`, `b=b'`, then `k≤k'`, `m≤m'` gives `k+m≤k'+m'`); **multiplicative cancellation holds**: positive multipliers have `c≥1`, `n∈ℤ`, so `ac=a'c ⟹ a=a'` and `k+n=k'+n ⟹ k=k'`.

**Third-regime properties** (all machine-checked):
- **Non-idempotent:** `1⊕1 = (2,0) ≻ (1,0)`. ✔
- **NOT additively cancellative:** `(1,0)⊕(1,5) = (2,5) = (1,3)⊕(1,5)` with `(1,0) ≠ (1,3)`. ✔
- **Sharp dominance FAILS:** `(1,0) ≺ (1,5)` yet `(1,5)⊕(1,0) = (2,5) ≠ (1,5)` — consistent with sharp dominance ⟺ idempotence.
- Zero-sum-freeness HOLDS; `a ≺ a⊕a` holds for all `a≻0`; the natural order FAILS (`(1,5) ⪯ (2,0)` but no `z` with `(1,5)⊕z = (2,0)`).

**Consequences for Round 3 (mandatory):**
1. The classification is a **trichotomy**, all three inhabited: (I) idempotent (`Γ_Trop`); (II) non-idempotent + additively cancellative (`ℕ`, `ℝ≥0`); (III) non-idempotent + non-cancellative (**Γ₃**). `AddCancellative` must be an **explicit axiom** of Regime II — it is not derivable from `1≺1⊕1` + mult-cancellation. Any Round-3 lemma of the form "`RigiditySemiring` + `¬Idempotent` ⟹ `AddCancellative`" is refuted by Γ₃.
2. Regime III is genetically sterile for Round 1's purposes (no sharp dominance, no polarization, no natural order) — which is presumably why it was implicitly assumed away — but Law-5 requires the assumption to be **stated**, and Γ₃ should be formalized (as `LeadingTermSemiring`) as the regime-III witness / negative control.
3. Axiom-sensitivity flag: Γ₃ violates the *natural order* (`a⪯b ⟺ ∃c, b=a⊕c`). If Round 3 wishes to exclude regime III, it must add that axiom explicitly and re-open the classification question under it (cap-semirings are naturally ordered but fail mult-cancellation; whether natural order + mult-cancellation + total order forces additive cancellation is then the right open question — do not claim it without proof).

---

## 3. Attack 4 — `UnitSlopeMap` vs `CurvatureDominant` vs Hensel: exact hypothesis table

**Theorem H1 (existence + uniqueness from `UnitSlopeMap` alone — CONFIRMED, with the correct proof).** Let `H : ℤ → ℤ` satisfy `v_p(H(x)−H(y)) = W + v_p(x−y)` for all `x≠y`. Then `H` induces a well-defined **injective** map `H̃_k : ℤ/p^k → ℤ/p^{W+k}`, `x mod p^k ↦ H(x) mod p^{W+k}` (well-defined and injective by the unit-secant property). Its image has size `p^k` and lies in the coset `C = {c : c ≡ H(0) mod p^W}`, which also has size `p^k`. Hence **image = C exactly**, and for **every** target `y ≡ H(0) mod p^W` and every depth `k` there is a **unique** `z mod p^k` with `H(z) ≡ y mod p^{W+k}`. This is constructive (decidable finite search over `p` digits per level). So Round 1's `unit_slope_hensel_unique` is **true for arbitrary (even non-polynomial, non-curvature-dominant) `UnitSlopeMap`** — but the proof is this counting/bijection argument, **not** the linear digit formula `-R·c⁻¹ mod p`.

**Theorem H2 (the digit map is always a bijection fixing 0 — but not always linear).** At each lift step, the digit map `t ↦ u_t := (H(z_k + p^k t) − H(z_k))/p^{W+k} mod p` is a bijection `ℤ/p → ℤ/p` with `u_0 = 0` (same counting argument restricted to the coset `z_k + p^kℤ/p^{k+1}`). It is **linear** (`u_t ≡ c·t`) automatically iff:
- `p ∈ {2,3}` — the only bijections of `ℤ/p` fixing 0 are `t↦t` and (p=3) `t↦2t`, both linear; or
- `H` is a **polynomial** and `k ≥ 1` — Taylor shrinkage `p^{2k} ∣ p^{k+1}` kills all higher terms mod `p^{W+k+1}`, leaving `u_t ≡ t·H'(z_k)`.

**Counterexample H3 (p=5, non-polynomial, non-linear digit map — REFUTES "UnitSlopeMap ⟹ closed-form linear update").** Define `σ'(r) = r` for `r∈{0,1,2}`, `σ'(3)=4`, `σ'(4)=3`; `ψ(5q+r) = 5q + σ'(r)`; `H(5q+r) = 5·ψ(q) + r` (floor division, defined on all `ℤ`). Machine-verified: unit-secant property on `[-300,300]²` plus targeted high-valuation pairs; digit map at `(z,k=1)` is `u = [0,1,2,4,3]` — a bijection, **non-linear** (no `c` with `u_t ≡ ct`); unique Hensel lift exists for **every** target mod `5^k`, `k=1..4` (brute force); **no linear rule `c` solves all targets** at `(z=0,k=1)`, while the non-linear rule `t = σ'^{−1}(s)` does. So for `p≥5` the closed-form linear Newton–Hensel update needs an **extra hypothesis** (coset linearity mod p), which `CurvatureDominant` provides — making `CurvatureDominant` **sufficient but not necessary** for the closed form, and irrelevant to existence/uniqueness.

**Exact hypothesis table for Round 3:**

| Goal | Exact sufficient hypothesis | Notes |
|---|---|---|
| (a) Existence + uniqueness of lifts, constructive | `UnitSlopeMap p W H` alone | proof = finite bijection onto coset (H1); target must satisfy `y ≡ H(0) mod p^W` |
| (b) Digit map is a bijection fixing 0 | `UnitSlopeMap p W H` alone | (H2) |
| (c) Closed-form linear digit update `t ≡ −R·c⁻¹ mod p` | digit-map linearity: automatic for `p∈{2,3}`, or polynomial `H` at `k≥1`; otherwise assume coset linearity `H(z+p^k t) ≡ H(z) + p^{W+k} c(z) t mod p^{W+k+1}` | `CurvatureDominant` implies this; counterexample H3 shows it is not implied in general for `p≥5` |

**Nuance on Round 1's own example:** `x+x³` at `p=3` is indeed `UnitSlopeMap` but not `CurvatureDominant` (their `u` would depend on `d`) — yet its digit map is linear anyway (p=3 automatic; verified `u=[0,2,1]`, c=2). And `x+x³` is **not** `UnitSlopeMap` at `p=5` (secant `1+x²+xy+y² ≡ 0 mod 5` at `x=2,y=3`; verified). Their p=3-specific framing is correct but the *reason* the closed form still works there is p≤3, not curvature dominance.

---

## 4. Attack 3 — `StarAlgebroid`, `OrderedGramSpace`, rectangular equality, binary cone

**CONFIRMED (exact, machine-checked):**
- Both division-free Cauchy–Schwarz witnesses: `w = −(B(v,v)+1)u + 2B(u,v)v` gives `B(w,w) = −4B(u,v)²` exactly; `w = B(u,u)v − B(u,v)u` gives `B(w,w) = B(u,u)(B(u,u)B(v,v) − B(u,v)²)`. **Hidden hypothesis:** these witnesses are *linear combinations with ring coefficients* — `M` must be an **R-module**, not merely a `ℤ`-module with a `ℤ`-bilinear `B`. Round 1 never states the scalar action. Over an ordered domain (char 0) the case split `B(u,u)=0` / `>0` is exhaustive under PSD.
- The CAT(0) 4-point defect identity and the Schoenberg zero-sum identity hold for **any** symmetric bilinear `B` (verified exactly on 300 random samples each) — they are pure algebra, positivity enters only for the `≥ 0` conclusion.
- Rectangular dyadic locks `τ(A₁A₂)² ≤ S₂(A₁)S₂(A₂)` and `τ(A₁A₂A₃A₄)⁴ ≤ ∏S₄(A_k)` hold on 300 random rectangular integer cycles each (shapes up to 4×4, entries in [−3,3]).
- `binary_cone_nonneg_iff` **holds over `ℤ`** (exhaustive grid `α,β,γ ∈ [−6,6]`, witnesses widened to 300): quadrant-nonnegativity of a homogeneous quadratic over an ordered domain reduces to the fraction field (clear denominators via homogeneity + density of ℚ), where completing the square needs `2,4` invertible. **Formalization obligation:** Round 3 must route the proof through `Frac(R)` explicitly — a direct `ℤ` proof by discriminant is not available; do not let the Lean proof silently assume a field.
- `S₄(A)=0 ⟹ A=0` over `ℤ` (200 random samples); `x + p^s x^d` unit-slope grid; `(O1)` witnesses (§5).

**REFUTED — equality in a general rectangular 4-cycle is NOT characterized by normality.** Cycle `A₁=[[0,1],[0,0]]`, `A₂=[[0,0],[1,0]]`, `A₃=A₁`, `A₄=A₂`: `A₁A₂A₃A₄ = [[1,0],[0,0]]`, `τ = 1`, `τ⁴ = 1`; `S₄(A_k) = tr((A_kᵀA_k)²) = 1` for all four, so `∏S₄ = 1` — **equality holds** — yet `A₁A₁ᵀ = [[1,0],[0,0]] ≠ [[0,0],[0,1]] = A₁ᵀA₁`, so `A₁` is **not normal** (it is nilpotent). Positive control: aligned rank-1 factors `A_k = c_k·[[1,0],[0,0]]` also give equality; negative control: generic random cycles are strict. **The exact equality condition is simultaneous singular-vector alignment** (common left/right singular vectors with proportional spectra — classical equality condition for generalized Hölder), *not* normality and *not* commutativity. Round 1's `power_equality`/`pair_equality` (all factors equal to a single `A`) are a different, narrower claim and may survive — but any generalization to distinct rectangular factors must use alignment, and the nilpotent cycle above must be a formal negative control.

**NEEDS-HYPOTHESIS (unstated axioms in `StarAlgebroid`):**
- `S_{2^m}(A)=0 ⟹ A=0` and the equality characterizations need **faithfulness** (`τ(X*X)=0 ⟹ X=0`, i.e. anisotropy of the trace form) — derivable downward via `Z = (A*A)^{2^{m-2}}`, `Z*Z = (A*A)^{2^{m-1}}` only if `A*A` is self-adjoint and anisotropy is an axiom. State it.
- `abstract_dyadic_root` (`U=X*X, V=Z*Z, U^{2^m}=V^{2^m} ⟹ U=V`) is true for PSD matrices (unique PSD root) but the abstract proof needs either **commutativity of `U,V`** or a **root-uniqueness axiom** — over non-commutative fibers it is not automatic, and my random sampling found only 2 colliding pairs (weak evidence; the gap is real). State the axiom or restrict to commutative fibers.
- The dyadic induction step for the cycle lock needs, coordinate-free, a monotonicity of `τ` on the positive cone plus Cauchy–Schwarz for `τ` — these must be listed as `StarAlgebroid` axioms; they are currently implicit.
- `SelfAdjointShift` over `ℤ`: distinct-eigenvalue `B`-orthogonality survives (`B(u,v)(p−q)=0 ⟹ B(u,v)=0`, domain has no zero divisors), but there is **no spectral theory over `ℤ`** (characteristic roots need not exist in `R`); only the formal pencil identities `D(x)_{ij} = (x−p_i)H_{a_i,a_j} − H_{a_i^+,a_j}` are available. Round 3 must scope `SelfAdjointShift` to formal pencil algebra over domains + definite-layer kernel laws under anisotropy, and say so.

---

## 5. Attack 5 — Obstruction quartet & exact counts (independent exact verification)

**Möbius (`O4`) — CONFIRMED, with the exact mechanism Round 1 left implicit.** Identity `φ_u(a)φ_u(b) = u + (u−1)(u−ab)/(ab+1+a+b)` verified exactly (Fractions; algebraically it is `(u+a)(u+b)/((a+1)(b+1))` on both sides). On `A_k = {2^j : k≤j≤2k}`, `u = 2^{3k}`: the count `|φ_u(A_k)²| = C(k+2,2) − ⌊k/2⌋` holds for **k=1..25** (Round 1 checked 1..19). **Mechanism (new):** the product depends on `(a+b, ab)` only, and when `ab = u` it equals `u` *identically* — `(u²+us+u)/(u+s+1) = u` — so the entire involution fiber `i+j=3k` (which has exactly `⌊k/2⌋+1` unordered pairs) collapses to the single value `u`, producing exactly `⌊k/2⌋` collisions; I verified there are **no other collisions**. The `v₂`-image has size `2k+1` (since `v₂(φ_u(2^i)) = i` exactly, denominator odd) — the flattening contrast `~k²/2` vs `2k+1` is real. Edge cases `k=1` and `ab=u` checked explicitly.

**Belyi (`O3`) — CONFIRMED by exact search, plus a uniqueness bonus.** `C_A(m) − C_B(m) = 4(1_{10∣m} − 1_{6∣m})` verified for `m ≤ 600`; `C_A(p^k) = C_B(p^k)` for all prime powers `p^k ≤ 10⁷` (and this is *exact*, not bounded: `gcd(p^k, e)` stabilizes once `p^k ≥ e`, so prime powers `≤ D` suffice); `C_A(6) = 10 < 14 = C_B(6)`. **Minimality:** I ran an exhaustive search over all multiset partition pairs for every `D ≤ 18` (agreement required at `m=1` and all prime powers `≤ D`; disagreement searched over `m ≤ lcm(parts)`, which is exhaustive by periodicity of `C_X`): **no pair exists for any `D < 18`, and at `D=18` exactly ONE pair exists — Model A's `(2,3,3,10)` vs `(1,5,6,6)`** (up to ordering). Degree 18 is not just minimal; the witness is unique. **Not verifiable:** the `Q_syz` flip "54/53 > 1 > 54/55" — `Q_syz(Φ;S)` is never defined in Round 1. Round 3 must state its exact formula before claiming the flip; the marginal data (`C_A(6)=10` vs `C_B(6)=14`) is confirmed.

**Boundary bug (new).** The iteration curvature-collision iff `v_p(C(p,2)·p^{2s}) > s+1 ⟺ (p>2 ∨ s≥2)` **fails at `s=0` for every odd prime** (LHS: `v_p(C(p,2)) = 1`, not `> 1`; RHS: true). Round 1's grid started at `s=1`, masking this. Verified mismatches at `(p,s=0)` for all odd `p ≤ 31`; the iff holds for all `s ≥ 1`. **Round 3 must add the hypothesis `s ≥ 1`.**

**`(O1)` witnesses — CONFIRMED.** `f(x) = x + p x²` is a nonlinear `v_p`-isometry (`v_p(f(x)−f(y)) = v_p(x−y)` since `1+p(x+y) ≡ 1 mod p`); the affine-forcing theorem's 4-line proof is valid over any ordered domain (needs only that `2` is cancellative — char 0 ✔; I verified the polarization step `g(x)g(y) = c²xy` and that `f=x²` violates the hypothesis); over `𝔽₂`, `A=[[1,1],[1,1]] ≠ 0` with `AᵀA = 0` ✔; `γ_p(p) = some(−1) ≺ some(0) = γ_p(1)` ✔.

**Quartet independence — REFRAME (NEEDS-REFREAMING).** `(O1)–(O4)` are not propositions in a single formal theory, so "models satisfying any 3 while failing the 4th" is a category error as stated; demanding it would itself be vocabulary smuggling. The honest formalization: four **separate counterexample certificates**, each with an explicit separation from the others: (O1) without (O2): p-adic tree rigidity (`#262`) uses an idempotent target with no indefinite form anywhere; (O2) without (O1): Krein signature `(1,−1)` over `ℤ` with Archimedean target — indefinite source, cancellative target; (O3) without (O4): the Belyi pair — multi-prime marginal ambiguity with no Möbius/annulus flattening involved; (O4) without (O3): `φ_u` on `A_k` — single-place flattening with no cross-prime marginal comparison. Each certificate is independently formalizable; their "independence" is that no certificate's *mechanism* (target idempotence / source signature / prime-lattice correlation / place-vs-order) reduces to another's.

---

## 6. Concrete architectural upgrades for Round 3 (Model A to synthesize)

1. **Retype the regime split at gauge level.** Add `Gauge N : R → Γ` with class `NonArchimedean` (`N(n·1) ⪯ 1`) vs `Archimedean` (`N(2·1) ≻ 1`); prove U1 (idempotent Γ forces non-Archimedean gauges), U2 (binomial gauge law + both corollaries), U3 (`|·|_p` vs `|·|_∞` into one `ArchTarget` as the orthogonality negative control), U4 (impossibility boundary: polarization impossible in any semiring target; CS sourced from ordered `R` only).
2. **State the trichotomy, formalize Γ₃.** `RigiditySemiring` ⟹ idempotent ∨ (non-idempotent ∧ add-cancellative) ∨ (non-idempotent ∧ ¬add-cancellative); formalize `LeadingTermSemiring` (Γ₃ above) as the regime-III witness; make `AddCancellative` an explicit Regime-II axiom; add the finite-Boolean theorem (§1 Unlock B). If you want to exclude regime III, add the natural-order axiom explicitly and say the classification is then open.
3. **Split the Hensel theorem per the §3 table:** (a) existence+uniqueness from `UnitSlopeMap` via the finite coset-bijection counting proof (constructive, decidable); (b) digit-map bijection fixing 0; (c) closed-form linear update only under digit-map linearity — automatic for `p∈{2,3}` and polynomial `H` at `k≥1`, otherwise an explicit coset-linearity hypothesis; include the p=5 `H(5q+r)=5ψ(q)+r` counterexample as a negative control proving (a)⇏(c) for `p≥5`.
4. **Fix the collision iff:** add `s ≥ 1` (counterexample at `s=0`, odd `p`).
5. **`StarAlgebroid` axiom audit:** state faithfulness/anisotropy of `τ`, positivity-cone monotonicity, `τ`-Cauchy–Schwarz, self-adjointness of `A*A`; state root-uniqueness (or commutativity) for `gram_root`/`dyadic_root`; scope `SelfAdjointShift` over domains to formal pencil identities + definite-layer kernel laws.
6. **Correct the rectangular equality characterization:** equality in `τ(A₁⋯A_{2^m})^{2^m} = ∏S_{2^m}(A_k)` for distinct factors ⟺ simultaneous singular-vector alignment — **not** normality; add the nilpotent cycle `([[0,1],[0,0]],[[0,0],[1,0]],…)` as a formal negative control.
7. **`OrderedGramSpace`:** state `M` as an `R`-module (the CS witnesses need ring scalar action); route `binary_cone_nonneg_iff` through `Frac(R)` with an explicit denominator-clearing lemma.
8. **Obstruction quartet:** formalize as four independent counterexample certificates with the §5 separations; state `Q_syz`'s exact formula before claiming the degree-18 flip; record the Belyi minimality as *exact* (prime-power stabilization + `lcm`-periodicity) with the uniqueness of the D=18 witness as a bonus theorem.
9. **Law-5 hygiene:** delete or demote Module-1 items (3)–(4) (triangle bookkeeping) — they are not load-bearing; every remaining "uniform" theorem must name the hypothesis that actually carries it (gauge class, source order, or target idempotence), per U4.

**Bottom line:** Round 1's concrete engines (Gram witnesses, dyadic locks, Möbius count, Belyi-18, unit-slope isometries) survive adversarial testing — several with bonus sharpenings (unique D=18 witness, exact collision mechanism, exact Hensel hypothesis table). But the *architecture* takes two direct hits: the target-level regime dichotomy is both **incomplete** (third regime Γ₃ exists) and **mislocated** (the operative bifurcation is gauge-level, with both regimes living inside one target). Round 3 should rebuild Module 1 around the gauge-level dichotomy + binomial gauge law, state the trichotomy with Γ₃ as witness, and adopt the §3 Hensel hypothesis table.
