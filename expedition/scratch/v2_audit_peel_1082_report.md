# Blinded V2 referee report: Erdős #1082, unconditional bound `D(P) > 79n/234`

**Target:** `scratch/erdos_portal/peel_1082_astra/` (REPORT.md, PEEL.md, UPSTREAM.md, SECOND.md, OPTIMIZATION.md, CEILING.md, SMALL.md, TORSION.md, tails/ceiling/affine tables, rational.py, integer.py, controls.py, the six Lean modules, logs).
**Date:** 18 December 2026. **Scope tag:** pure-math.

**Overall verdict: PASS.** There are **0 critical gaps** and **7 minor gaps**. All the minor gaps are about exposition or reproducibility, and none invalidates a claimed result.

I re-derived every step of the main proof (PEEL §§1–6 plus its three inputs: UPSTREAM §2 hull, UPSTREAM §3 rounding, SECOND lemma) by hand. The algebra of (13) was also checked symbolically. I re-implemented the 160 tail tests, the 75 ceiling tests, the 107 affine tests and the 11-cutoff dual witness from the *written text* in my own exact-fraction scripts. All matched the authors' numbers digit for digit. A separate blinded sub-review covered SMALL.md (G1) and TORSION.md (G3) and found no critical gap. Oracles and Lean were rebuilt on a copy in `/tmp/audit_peel1082`, since removed.

---

## 1. Main theorem `234k > 79n` (PEEL.md): PASS, unconditional

### 1.1 Dependencies
The proof path is UPSTREAM §2 → UPSTREAM §3 → SECOND → PEEL → `tails.tsv`. All are proved in the bundle:
- the hull bound H ≤ 2k+1 (Altman-type, Euclidean);
- rounding 3k ≥ n+1;
- the second-largest-distance lemma.

No preprint theorem is used. Bhowmick and Ágoston–Bhowmick are credited for ideas only. I confirmed this by tracing every cited input. BOUND.md's identity (1) is re-proved in PEEL §1.

### 1.2 Step-by-step checks

- **§1 budget.** The identity C(m,2) − 2m + 3 = (m−3)₊ + C((m−3)₊,2) + C((3−m)₊,2) holds for all m ≥ 0. I checked m = 0…6 and the general m = a+3 case. The total is n(d+1) − D. There are n − H ≥ n − 2k − 1 empty diameter cells (diameter endpoints are hull vertices by tangency), each giving 3. Also n(d+1) − 3(n−2k−1) = d(n+2)+3 = n²b₀. **(8) is correct.**
  - The empty-cell term comes from the C((3−m)₊,2) part. That part is separate from c_p = e_p + C_p, so nothing is counted twice when SECOND's e_p ≥ (2−d)₊ or (3−d)₊ is used later.
  - 234k ≤ 79n ⇔ 78(n+d) ≤ 79n ⇔ n ≥ 78d. With d ≥ 1 this already excludes every n < 78, so there is no base-case gap for small n.
- **(9) moving centroid.** The current centroid moves by at most (g_old − g)R/g ≤ ntR/g = TR from the old one. Then (1−T)/(1+T) = 1−2t exactly when T = t/(1−t), and 1−2t > 0 because T ≤ 2/15. Removing points never creates collinear triples, and each later step only uses g ≥ 2. Correct.
- **§2 radial errors.** λ₀ = 1 − A − (1 + 3Σ(1−ℓᵢ²)₊)/g follows from Σᵢ[min(1,ℓᵢ²) + (1−ℓᵢ²)₊] = k. This gives both bounds −e_x/g ≤ z_x − λ₀ ≤ q + e_x/g.
  - The cap is harmless because (1−2t)²/4 + q ≥ 1/4 − t + t² + t ≥ 1/4 (using q ≥ t/F ≥ t).
  - Disjointness of the negative parts from the parts above q (q > 0) gives J + avg(s−q)₊ ≤ η.
  - For (10), the pointwise bounds −s ≤ λ (z ≥ 0) and s ≤ 1/4 − λ give the V bound. **(10) is correct.**
- **§3 weighted count.**
  - The lower bound Σ b_xy|x−y|² ≥ 2g²A − D holds since bases have length ≤ 1.
  - K_p part: at most 2 apices per base (perpendicular bisector, no three collinear) and max(z_p,λ) ≥ λ give the bound g²V/(2λ).
  - H_p part: m·Σ xᵀH_p x with xᵀH_p x ≤ 1/4. The cost m(m−3)₊/4 = (m−3)₊ + ½C((m−3)₊,2) is at most the row's share of c_p (m_G ≤ m_pi).
  - Totals: 3gnA − 3g²r, with n/g = 1+T. **(11) is correct.**
  - (12): λ tr K_p = min(z_p, λ). Removed points have z_p ≥ (1−2t)²/4 ≥ λ, which gives λ tr U = (1+T)λ − J *exactly*. R = M − λU splits into a PSD part of trace h+J and a PSD part of trace λT. A 2×2 traceless part has Frobenius norm ≤ trace/√2, and tr(XY) = trX·trY/2 + ⟨X′,Y′⟩. **(12) is correct.**
  - (13): checked with sympy. The displayed polynomial equals 3·(12) − λ·(11) after scaling by 2F² and substituting (10). The difference is identically 0.
- **§4 one test.**
  - j ≤ Fη = Y ≤ H/F ≤ H/f = y, so x ≥ 0.
  - If l ≥ B, then (14a) gives L − y/2 > 8y/5 ≥ y, so l > y ≥ 0 and λ > 0, and (13) applies.
  - Replacing T by S and E by e lowers the expression: C is decreasing, and d/dT[C(T)l² + 3Tjl] = 3l(j − l − Tl/2) < 0.
  - Completing the square in w uses (1−9S/2) > 0 and 5x ≥ (1−9S/2)x/2.
  - The term −(F/4 − l)(Y − j) ≥ −(1/4 − B)x, since F/4 − l ≥ 0 by the cap.
  - The quadratic increases on [B,∞) because 2cB ≥ 2e + 5y.
  - I re-expanded the difference Φ(B,j,x) − Φ(L,y,0) and got exactly x[−c(B + x/4) + (2e+Ky)/2 + KB − 8y + 4x − 1/4 + B]. With c ≤ 1 and (14a), its bracket is ≥ K(L − y/2) − 1/4 − 8y ≥ 0.
  - So l < B ≤ L ≤ F(1−2t)²/4, hence λ = λ₀ (also when λ ≤ 0). **Correct.**
- **§5 charge.** U₀ = F/4 − l − p and Ω = F/4 + FA both follow from z_v = 1/4 and λ = λ₀. Ω ≤ F/2 − U₀ + Y − 2j is exactly h ≤ q + η − 2J, which does not need λ > 0.
  - I checked all four price identities φ(m) − α(m−3) + βm = (m−a)(m−a−1)/2 for a = 3,4,5,6 symbolically. Each is ≥ 0 on the integers.
  - Clipping with rᵢ ∈ [0,1] is valid in both sign cases.
  - After the shift, the coefficients are (α−β)/4 on F−f, α+β on ρ−t, and (α−3β)/2 on x. All are ≥ 0 for the four pairs; (6,2) is the boundary case. **(15) is correct.**
  - The removed point is the norm-½ point, and its *full original* row cost is charged once.
- **§6 tables.**
  - *Fixed d ≤ 5.* N = 80, 157, 234, 314 are the least n ≥ 78d with 3 | n+d. N = 390 ≤ 391 is the stated weaker value for d = 5. Q₀ and b₀ decrease in n, and t = i/n ≤ i/N.
  - The chain F²η ≤ (d − Sᵢ + (2d+3)/n)/n ≤ (d − Sᵢ + (2d+3)/N)/N = H uses the nonnegative numerator correctly.
  - Terminal step: the remaining rows' e-sum is at least SECOND (1), with h* from H ≤ 2k+1. The removed and remaining rows are disjoint.
  - B_d(n,m)/n is nondecreasing in n: it equals 2/3 − (2m + 13/3)/n for d = 1 and 1/3 − (m + 10/3)/n for d = 2, and 0 for d ≥ 3. This gives NH ≥ B_d(N,m)/N, contradicting (16).
  - *d ≥ 6.* Q₀ ≤ 1/78 + 1/468 = 7/468 and b₀ ≤ 2823/468² (matches `upper(468,6)`). In the block-area argument, previous removal intervals tile [0,t) ⊇ [0,i/M). Heights are nonincreasing, so an interval entering block i from the left carries height ≥ aᵢ. ρ = (i+1)/M ≥ t, and S ≤ 72/728 < 2/15 on the last block. The final area exceeds b ≥ b₀, contradicting (8). It handles both n < 800 and n > 800. **Correct.**
- **Inputs.**
  - UPSTREAM §2: the five-vertex comparison (similar triangles TS/SB = TQ/QR, strict triangle inequalities), the strictly increasing gap minima, the AJ+IB > AB+IJ argument, and the odd/even/H = 3,4 cases all check.
  - UPSTREAM §3 rounding: 5(n−H) ≤ n(3k−n+1) ≤ n forces n ≤ 7. For n = 4, 5, 7 the pigeonhole on H works. For n = 6, k = 2 is forced and the π/3-rotation orbit argument works.
  - SECOND lemma: the conv-U case gives a unique minimax centre. The open-semicircle case uses α, β ≤ π/3, the angle α/2 + β ≤ π/2, and the fact that three concyclic points cannot have two circumcentres. All check. Uniqueness of the exceptional point follows.

### 1.3 Independent numerics
My script `mytails.py` encodes (14), (15) and (16) from PEEL's text, using h* = N − 2(N+D)/3 − 1 − m with exact rationals. All 160 entries pass. The last column reproduces the table exactly: 218500 / 119954 / 591 / 44389 / 114145 / 26276. The minimum strict margins are small but positive in exact arithmetic (for example, the quadratic margin is 5.2·10⁻⁹ at d = 6, and the terminal margin is 591·10⁻⁹ at d = 3). Since everything is exact, these thin margins do not matter. The headline arithmetic checks too: 79/234 − 1009/3000 = 149/117000, 79/234 = 1/3 + 1/234, and n = 234 gives 80.

## 2. Ceiling 36/107 (CEILING.md, OPTIMIZATION.md §2): PASS, scoped to the scalar relaxation

- **Lower certificates.** All 75 tests pass in my re-implementation of R from CEILING.md: rows 110/113/217/500 with 9/8/16/42 tests. The minima are 51267/4518/14/542 (×10⁻⁹), and the overruns are exactly 1/3025, 13/255380, 709/3363500 and 2837/267500000.
- **Coverage.** k/n < 36/107 implies n ≥ 107d+3. That leaves d = 1 with n = 110 or n ≥ 113, and d = 2 with n ≥ 217. For d ≥ 3, Q ≤ 1/81 and b ≤ 1/107 by b(107d+3) − 1/107 = (312 − 107d)/(107(107d+3)²) ≤ 0.
- **Dual witness** at (n,k) = (107,36). Its excesses (20,19,17,15,13,11,8,5,3,1,0…) sum to 112 = n²b₀, are distinct (so t = j/n), and satisfy (2), (3) and (5) with equality. I recomputed it in unscaled variables at all 11 cutoffs and confirmed λ > 0, −η ≤ h ≤ q+η, V ≥ 0, r ≥ 0, η ≤ B ≤ Z, T < 2/9 and a strictly positive slack in (4). The slack values are 1966, 3061, …, 20283 (×10⁻⁶·F⁻¹), matching the table. Monotonicity in a across each interval holds as stated.
- **Scope.** The claim is correctly limited to the printed scalar family and is not about geometry. The document itself notes the witness violates the row-wise diameter-vacancy constraint.

## 3. Affine bound 106/315 (OPTIMIZATION.md §3): PASS

- **Four-point inequality.** Expanding with an affine dependence normalized by Σaᵢ² = 1 gives 1 = −2Σ aᵢaⱼ(1 − |xᵢ−xⱼ|²), and −2aᵢaⱼ ≤ 1. For any four points this dependence is nonzero, so there is no degeneracy.
- **Averaging.** C(m,4)/C(m−2,2) = m(m−1)/12, so B_m becomes 5m(m−1)/12. The required price is κ ≥ (19−m)/12, which is maximal at m = 4, giving κ = 5/4.
- **Propagation.** This changes 3Z/2 → 5Z/4, 6Z → 11Z/2 and 6e → 11e/2, while D_* is unchanged (its 3B comes from (5), not from (4)). I verified all of these.
- **Coverage.** Orders 107, 211, 214 are exactly the residual n ∈ [105d, 107d] with n ≡ −d (mod 3). For d ≥ 3, Q₀ ≤ 4/315 and b₀ ≤ 106/11025 (using (2d+3) ≤ d²). Every b < 1/100, so BOUND §2's positivity conditions hold.
- **Numerics.** All 107 tests pass in my script, with overruns 1/11449, 6/44521, 3/22898 and 33913/3528000000. These reproduce 87343/134767/131015/9612. Also 106/315 − 36/107 = 2/33705 > 0.

## 4. Fixes G1–G4: CLOSED

- **G1 (SMALL.md, hyperbola including n = 8).** The sub-review re-derived the quartic: leading and constant coefficients are both (a²+b²)/4, and the fourth root is u = 1/(u₁u₂u₃), confirmed exactly. It also checked:
  - the turn-sign/concyclicity dichotomy;
  - that the parallelogram's centre is the origin;
  - the antipodal shortest-distance contradiction;
  - the six-point lemma;
  - the rank = gap chain counting.
  No critical gap. A random rational search found no 8-point hyperbola subset with ≤ 3 distances. **Closed** (minor exposition: one skipped step at line 38, orders n ≤ 3 not mentioned).
- **G2 (prior-art comparison).** My own arXiv 2611.25148v1 PDF retrieval has SHA-256 d0b1f235…6 = the recorded value. The PDF contains Theorem 1 (p. 2) and cites [3] = Bhowmick hal-05864246. UPSTREAM's γ(t) monotonicity and the 1197/5000000 limit check. **Closed for the dependency question:** the proof uses neither preprint. *Minor:* HAL returned a bot-challenge HTML page to me, so the verbatim Theorem 1.1 quote is not independently reproducible here. The recorded HAL hash b304a287… equals the earlier session's retrieval.
- **G3 (TORSION.md).** The sub-review checked Kneser and Kemperman (KST) against the cited source. Both are stated correctly and their hypotheses hold where used, including that type IV means no unique-expression element. It brute-forced the key quotient lemma (A) and its strict form over all eligible pairs in groups of order ≤ 10 (0 failures). It also checked:
  - the parity of |Jᵢ|;
  - the descent of ν;
  - the persistence of an even-order τ;
  - termination;
  - the type I–IV endgames;
  - the §5 conjugate-exponent choices for l < 500;
  - both §6 endgames.
  **Closed** (minor exposition: state J ≠ G; define t* as s + j; "occupancies lift" only for elements of 𝒰; KST item numbering).
- **G4 (portable Lean).** All modules use `prelude` with `Init` imports only, with no Mathlib. `lean.sh` uses only relative paths (the controls regex for /home, /tmp, … found none). The toolchain is pinned to leanprover/lean4:v4.36.0. Projection.lean is ported to ordered commutative rings. **Closed.**

## 5. Oracles and Lean (on a copy in /tmp/audit_peel1082): PASS

- **Oracles.** `replay.sh`: RC 0, PASS in all 3 modes (isolated / optimized / warnings-as-errors) for both oracles. The negative controls reject 166/166 per oracle per mode. The positive control and `rational.py` ≡ `integer.py` ≡ `expected.log` are byte-identical.
- **AST audit (my own):**
  - 0 float/complex literals and 0 `assert` in rational.py, integer.py and controls.py;
  - no float/eval/exec/round calls;
  - integer.py has 0 true divisions;
  - rational.py divides only Fractions;
  - the only imports are stdlib (`fractions`, `csv`, `math`, `pathlib`).
- **Lean (`lean.sh`).** Rebuilt Ceiling, Tail, Scalar, Neighbor, Projection and Verify with Lean 4.36.0. `leanchecker --fresh Verify` RC=0. There are 0 `sorry`/`admit`/`axiom`/`native_decide`.
  - Axioms: the table theorems (`pass*`, `dual`, `affine800`) use none. The general lemmas (`Tail.bound`, `Scalar.*`, `Projection.*`, `Neighbor.*`) use only propext, Classical.choice and Quot.sound.
- **Lean (`lean.sh --legacy`).** Projection + ChainRanks + TailCheck rebuilt, `leanchecker --fresh` RC=0, with standard axioms. The logs match the shipped lean.log and legacy.log.
- **Encoding.** I checked that the integer `step` matches (14)–(15) after clearing denominators. For example, (C − 6gj)(2L − Y) ≥ 4g²(2E + 5Y) is 4g²·[(2c − 3S)(L − y/2) ≥ 2e + 5y]. `Scalar.weighted` matches my sympy identity for (13).
- **Scope of the formal result.** `Tail.bound` is conditional on `inputs`, which are the geometric hypotheses. As the report says, the point-set geometry is written mathematics only.

## 6. Gaps

**Critical: none.**

| ID | Severity | Location | Issue | Suggested fix |
|---|---|---|---|---|
| M1 | minor | PEEL §1, (9) | The step "ratio … at least 1−2t" skips the identity (1−T)/(1+T) = 1−2t and the use of t ≤ 1/2. | Add the one-line computation. |
| M2 | minor | PEEL §4, "first two terms can only decrease" | The T-monotonicity needs d/dT[C(T)l² + 3Tjl] = 3l(j − l − Tl/2) < 0; this is not shown. | State the derivative. |
| M3 | minor | PEEL §6, "the last inequality for d = 1, 2 follows" | B_d(n,m)/n ≥ B_d(N,m)/N is asserted, not computed. It is true: 2/3 − (2m + 13/3)/n and 1/3 − (m + 10/3)/n. | Display these formulas. |
| M4 | minor (repro) | UPSTREAM §1 / REPORT G2 | The HAL Theorem 1.1 quote is not reproducible from this host (bot challenge). It is not proof-relevant. | Archive the PDF hash with a mirror, or quote it from the TeX source. |
| M5 | minor (cross-ref) | CEILING.md "Scope" | Says 3k ≥ n+1 is "justified separately in SMALL.md". The self-contained path is UPSTREAM §§2–3, and SMALL.md's version assumes Altman. | Point to UPSTREAM §§2–3. |
| M6 | minor | SMALL.md line 38; orders n ≤ 3 | One skipped step: every chain contains the crossing step, so choose a window containing it. Trivial orders n ≤ 3 are not mentioned. | Add a sentence. |
| M7 | minor | TORSION.md l. 28, §6 l. 137, §2 property 3 | J ≠ G is implicit; t* ∉ 𝒰 needs the explicit lift s + j; "occupancies lift" holds only on 𝒰; KST item numbering. | Edit the wording. |

## 7. Residual risk and what is not covered
- The geometric core has one independent human-style referee pass (this one) and no end-to-end formalization. The Lean coverage is arithmetic plus the scalar lemmas, with geometry as hypotheses, and this is disclosed.
- The thinnest strict margins are of order 10⁻⁹–10⁻⁸ in normalized units. They are exact and verified by three independent exact implementations (two shipped oracles and mine) plus the kernel, so they carry no numerical risk.
- **Not audited in depth:** NEIGHBORS.md (the #98-conditional 29n/80 − 1/3 claim). Its Lean module compiles without holes, but it is outside this checklist.
