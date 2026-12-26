# Blinded V2 referee report: Erdős #311 "peel" upgrade

**Target:** `scratch/erdos_portal/peel_311_astra/` (REPORT.md, NEIGHBORS.md, search/FINITE.md, ideas/DUAL.md, certificate.json `b40886c1…8500`, dual.json, oracles, 3 Lean projects)
**Date:** 18 December 2026
**Verdict:** **PASS**. No critical gaps. There are 6 minor issues, all about scope or wording.

---

## 0. What was checked and how

| Item | Method |
|---|---|
| Paper proof §2–§4 (record bound) | Read line by line and re-derived (1), (2), (3), (4), (5), (6), (7), (8) by hand |
| Identity (7) / path minima | My own forward DP over all legal words, run pointwise at 42 rational q in [43/40, 1077/1000] (168 checks, 0 mismatches). I also brute-forced all 2^9·4^5 words for (9,14) at q = 1.076, which matches the DP. This uses no polynomial-dominance argument, so it is independent of both oracles and of Lean `Tables`. |
| Endpoint | Exact `Fraction` bisection of U/V = 5/(2(q+2)) to 120 bits. I also checked the bracket, the monotonicity grid and that U/V is the same as the quantity derived directly from (6). |
| Finite 69/655-record products | Recomputed degrees, the identity u₉,₁₅ + t·u₁₀,₁₆ = q⁹/2 − q¹⁴/3, the sup-penalty bounds and the cut-point test, all independently |
| Dual barrier | My own exact checker of dual.json. It checks word legality, total mass, both moments, the geometric cuts, all six slacks, the pair inequality, and the weighted (6) at (q_d, c_d). |
| #317/#311 density proofs | Re-derived every inequality, the identity in the counting step, and the induction. Checked against the live statement text (see §3). |
| Oracles / R4 | Re-ran all 4 runners on a clean copy in `/tmp/audit_peel311` and grepped both oracles for float or assert usage |
| Lean | Clean rebuild (`.lake/build` excluded from the copy). Ran the axiom audits and `leanchecker --fresh` for all 3 projects on Lean 4.33.1, grepped for placeholders and counted theorems. I also argued non-vacuity (§4). |

The scratch directory `/tmp/audit_peel311` was deleted after the run.

---

## 1. New record c_* < 0.81272134509199892

### 1.1 Fidelity to #311
The report defines δ(N) = min{|v−1| : v ∈ V_N, v ≠ 1}. The live definition, as formalized in formal-conjectures `311.lean`, is `sInf {x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 − Σ_{n∈A} 1/n|}`, and the two are equivalent. Logs are natural throughout: θ(y) = Σ log p ~ y and log L_N ~ N. The claim c_* = liminf R_N < bound is an upper bound on the liminf. It does not claim convergence or positivity, and the report says so explicitly.

### 1.2 Step-by-step audit
* **(1) pair bound.** X = e_m and Y = e_{m−1} both have denominators ≤ n_m. At an upper-half prime the labels are binary, so XY(X−Y) ≡ 0 (mod p). The product is nonzero because errors are nonzero (v ≠ 1) and record magnitudes are strict. The size is ≤ 2L³|X||Y|², which gives c(V+2N) ≤ 5N/2 + o(N). ✔
* **Nonvanishing of X∓Y±Z.** Suppose one error is a sum of the other two. Then all three are O(e^{−cN}). The two summands cannot both carry label 1, so the pair saving gives 2c ≤ 3/2, which is a contradiction. ✔
* **(2) nine-factor product.** The age weights 2V+4N+9M check out. The savings are 6 on (N/2,N], 1 on (N/3,N/2] and +1 on (M/2,N/2]. The latter uses that Y and Z have cutoffs ≤ M, so their labels are binary there. This gives the RHS (34/3)N + M/2. The quadratic and its sign at 1.075 were checked (value ≈ +0.0039, decreasing on [1,1.077]). ✔ This gives the window ℓ = 43/40 ≤ r_m ≤ 1077/1000.
* **(3) Abel-type weighted average.** The choice m_h ≥ h² with a_{m_h} ≥ e^{−m_h/h} makes any fixed initial segment negligible. The ratio ρ_h(m−k)/ρ_h(m) ∈ [e^{−2|k|/h}, e^{2|k|/h}] gives the shift rule. The signed case uses absolute values. ✔ No assumption that r_m → q.
* **Durations.** u⁹ ≈ 1.9496 < 2 < ℓ¹⁰ ≈ 2.061 and u⁵ ≈ 1.449 < 3/2 < ℓ⁶ ≈ 1.543, so b ∈ {9,10} and d ∈ {5,6}. ✔ The labels are {0,2} until 2p and {0,1,2,3} until 3p, with zero padding before birth. ✔
* **(4) moments.** These follow from the exact crossing decomposition of θ(n_m/k) − θ(n_{m−1}/k) for k = 1, 2, 3. ✔
* **(5)/(6).** Every prime in (n_m/3, n_m] has a unique birth row m−k with k < j. Each vanishing form contributes a distinct prime divisor of the nonzero integer L·f. The weights are positive on the window (Lean `weights`). The age coefficients are (n_{m+1}, n_m, n_{m−1}×4). Averaging gives (6). ✔
* **(7)+(4) ⇒ (8).** (q−1)S_min = H + q^{−b−1}G + q^{−j}F makes the moment LP trivial. I confirmed that U/V equals [T − (H + G/(2q) + F/3)/q] / (qA + B + K/q) exactly. ✔

### 1.3 Numbers (independent exact arithmetic)
* Crossing q* = 1.07608507528124968497…, which lies inside the stated bracket [1.0760850752812496849, …850]. ✔
* The method's optimum is max_q min(pair, U/V) = **0.81272134509199891934830…**.
* bound − optimum = **6.52×10⁻¹⁹ > 0**, so the boxed rational is a valid strict upper endpoint. ✔
* Compared with earlier values: baseline 0.81272439812448 − bound = 76325812027/25·10¹⁵ = 3.05303248108×10⁻⁶, which matches the report. (√25849 − 73)/108 = 0.812742981722… > bound. ✔ The decrease is strict against both.

### 1.4 The 69/655-record integer products
* Degrees: 70·P₆₄(1) = 134330 and 70·P₆₅₀(1) = 757976713988725475901370. ✔ The exponents are nonnegative integers, as both checkers confirm.
* Constraints from the #311 definition:
  * every factor is a nonzero rational, because errors ≠ 0 and the forms are nonzero by the bootstrap;
  * each prime in (n/3, n] is counted once per factor;
  * half-unit labels 2·1_p + 1_{2p} are exact modulo p for p > 9;
  * natural logs throughout;
  * all arithmetic uses exact `Fraction`/int with 0 float literals.
* Phase identity: I derived u₉,₁₅ + t·u₁₀,₁₆ = q⁹/2 − q¹⁴/3 from the three moments, with one free parameter. It is exact. ✔
* Penalty sup bounds: 3.86×10⁻⁶ for K=64 (claimed < 4×10⁻⁶) and 3.06×10⁻²² for K=650 (claimed < 2×10⁻²⁰). The cut-point test C(q_cut) + pen < a holds with margins 9.5×10⁻⁷ and 1.45×10⁻¹⁸. ✔
* **Scope (minor):** the "655-record product" fixes integer exponents only. Its derivation still uses the weighted averaging lemma (3) and subsequence limits of the phase masses (FINITE.md says so). It is not a self-contained single-window product, and it is not in Lean.

**NEW_RECORD_STATUS: VERIFIED** (paper proof complete; finite arithmetic triple-checked; analytic reduction is paper-level as disclosed).

---

## 2. Six-form dual barrier (0.8127213450919989)

* The point is q_d = 215217015056249937/2·10¹⁷ ∈ [43/40, 1077/1000] and c_d = 8127213450919989/10¹⁶.
* I checked the seven words independently:
  * all are legal: b binary labels, then 5 or 6 labels from {0,1,2,3};
  * all masses are positive integers summing to M;
  * Σπ = 1, Σπ t^b = 1/2 and Σπ t^j = 1/3 hold exactly;
  * q⁹ < 2 < q¹⁰ and q¹⁴ < 3 < q¹⁵, with the cuts in the right order.
* **Six slacks** 1 − S_f − c_d r_f are all > 0. The minimum is 1.70010×10⁻¹⁷, which is above the claimed 17/10¹⁸. The pair inequality 2c_d(q_d+2) < 5 also holds. ✔
* The certificate is exact, using integer and `Fraction` arithmetic plus a kernel `decide`.
* Lean `demand`/`budget` normalization: S_f = saving/(M·A¹⁵), and the age factors are q, 1, 1/q. I checked these against (6). ✔
* Nat-subtraction truncation in the masses is ruled out because `legal` requires mass > 0 and the total equals M.
* **Logic:** every per-form inequality holds at (q_d, c_d). So every nonnegative combination holds too, including any weights, multiplicities and row shifts. That covers the pair and nine-factor products, which are shifts of these forms. Hence no weighting of this six-form, leading-label, oldest-error relaxation can prove c_* < c_d.
* Consistency: c_d < method optimum < bound. The optimum exceeds c_d by 1.93×10⁻¹⁷ and the bound exceeds c_d by 2×10⁻¹⁷. This matches the near-optimality claim.
* **Hidden assumptions, all disclosed:**
  * the barrier applies only to the stated relaxation: six forms, leading prime digit, oldest-error size bound, PNT main term, and words not required to come from real small errors;
  * it is not a lower bound on c_*;
  * the "any fixed cofactor depth" extension (`extension`, all moduli > 22) is proven only for the leading-label relaxation.

**SIX_FORM_BARRIER_STATUS: VERIFIED (scoped to the stated relaxation).**

---

## 3. Neighbor results

**Live statements.** erdosproblems.com/311 and /317 returned HTTP 403 to automated fetch, as they did for the authors. I therefore checked against Google DeepMind formal-conjectures `311.lean` and `317.lean`:
* #311 asks whether −log δ(N)/N → c ∈ (0,1), with δ = the minimal nonzero |1 − Σ_A 1/n|.
* #317 has two parts:
  * (i) does there exist c with 0 < |Σ ε_k/k| < c/2ⁿ for every n ≥ 1?
  * (ii) the variant `claim2`, eventually |Σ ε_k/k| > 1/lcm(1..n) whenever it is nonzero. It is still open, and n = 4 is a known isolated counterexample.

### 3.1 #317: upper density of {n : L_n M(n) ≤ e^{αn}} ≤ 6α for 0 ≤ α < 1/8
* (1) signed: uv(u−v)(u+v) ≡ 0 (mod p) for labels in {−1,0,1}. It is nonzero because the magnitudes are distinct. Its size is uv(u²−v²) < L⁴x³y, so C = 1. ✔
* Normalization: s = 1 + (b−α)/2 gives sβ < 1 − α. ✔ Then βn ≤ H(n) ≤ n−1, using L_n M(n) ≥ 1 and the eventual PNT bounds. ✔
* (2): d·min H + max H ≤ (d+½)(w−1), with x the larger magnitude raised to the power d. ✔
* Counting:
  * (3a) βz ≤ t, because H(w) = H(z) ≥ βz and H(w) ≤ w−1.
  * (3b) β(dv+z) ≤ (d+½)t, because H(v) ≠ H(w) by the minimality of w and d·min + max ≥ β(dv+z).
  * The identity β[2db(z−v) − (z−t)] = 2b[…] + [1−(2d+2)b](t−βz): I expanded it and it holds term by term.
  * The induction bound is 2dbv + (z−t) ≤ 2dbz.
  * b ↓ α gives 2dα = 6α. The range limit 1/(2d+2) = 1/8 is correct. ✔
* Comparison: 6α ≤ 6α/(1−8α), with equality only at α = 0. The examples α = 1/100 → 3/50 vs 3/46 and α = 1/10 → 3/5 vs trivial 1 are arithmetically correct.
* **Relation to #317:** this is a partial density result toward variant (ii). It does not settle (i) or (ii). At α = 0 it gives only "density 0 of claim2 failures", which the cited prior bound already implies. The report states this correctly.

**ERDOS_317_UNLOCK_STATUS: VERIFIED as a partial (density) result; not a solution of #317.**

### 3.2 #311: lower density of {n : δ(n) > e^{−0.9n}} ≥ 3/5
* Unsigned (1): uv(u−v) with binary labels gives C = 2 and d = 2. This yields 4α for α < 1/6.
* At α = 1/10, the set {R_n ≥ 0.9} = {δ(n) ≤ e^{−0.9n}} has upper density ≤ 2/5, so its complement {δ(n) > e^{−0.9n}} has lower density ≥ 3/5.
* The inequality directions and the non-strict/strict boundary at e^{−0.9n} are correct, and logs are natural. ✔
* Lean `Unsigned n x := ∃ A ⊆ Icc 1 n, x = |err A| ∧ 0 < x` matches δ exactly.

**FREQUENT_3_5_STATUS: VERIFIED** (conditional in Lean only on the standard PNT limits `PrimeLimits`, which are true).

---

## 4. Oracles and Lean (clean copy in `/tmp/audit_peel311`)

| Check | Result |
|---|---|
| `verify.py` (oracle_a/oracle_b) | Both PASS in `-I -B`, `-I -O -B` and `-I -B -W error`, with 66 controls rejected per mode. `R4_PARITY=3/3 CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0`. Finite products: both PASS in 3 modes. |
| `ideas/verify_dual.py` | PASS in 3/3 modes, 63 controls rejected per mode |
| `neighbor317/verify.py` | PASS in 3/3 modes, 64 controls rejected per mode |
| `nonproduct/verify.py` | PASS in 3/3 modes, 32 controls rejected per mode |
| Manual grep of oracles | No `float`, `math.`, `assert` or log; JSON floats and constants are rejected at parse time |
| Lean version | 4.33.1 in all 3 projects |
| Record (`Peel`/`Transfer`) | Rebuild OK (Gap311, Paths, Scalar, Tables, Peel, Transfer). 17 theorems, axioms ⊆ {propext, Classical.choice, Quot.sound}. `leanchecker --fresh Transfer` RC=0. |
| Density (`Frequent`) | Rebuild OK. 21 theorems, standard axioms. `leanchecker --fresh Frequent` RC=0. |
| Dual (`Dual311`, no Mathlib) | Rebuild OK. 11 theorems, axioms ⊆ {propext, Quot.sound}; 4 use none. `leanchecker --fresh Dual311` RC=0. |
| Placeholders | 0 `sorry`/`admit`/`native_decide`/`implemented_by`/`axiom`/`opaque` in all new sources. Large checks use `decide +kernel`. |
| Count | 17 + 21 + 11 = **49** ✔ |

**Statement fidelity and non-vacuity:**
* `score` matches the six forms with weights (A,B,C₂,D,E,D) exactly. A, B, C, D and E match the report's polynomials, and C = D+E.
* `phases b d` matches the alphabets, and the semantics of `Trace`/`nextCost` give s = q^{j−1}S.
* `Counts`/`Profile` are inhabited: the dual witness at (q_d, c_d) gives legal traces, exact moments and the weighted cost inequality (I checked this; slack ≈ 1.7×10⁻¹⁵). So `record_bound` and `limit_record` are not vacuous, and they correctly conclude c_d < bound.
* `signed_density` and `unsigned_density` match the stated rows, with `UpperDensity` in eventual ε-form.
* `Dual311.extension` quantifies over all p > 22 and both starting labels.

**ORACLE_LEAN_STATUS: PASS.**

---

## 5. Gaps

**Critical: 0.**

**Minor: 6.**
1. **Live statements not fetched directly.** erdosproblems.com returns 403 to automated fetch. Fidelity was checked against formal-conjectures 311/317. NEIGHBORS.md links secondary erdosproblems.ai summaries.
2. **The #317 result targets only the lcm-threshold variant (claim2).** It does not touch the main c/2ⁿ question, and at α = 0 it adds nothing beyond the prior bound. The "unlock" label should read "partial density improvement".
3. **Prior-art comparisons not independently audited.** The bounds 6α/(1−8α), 2900/13279 and (√25849−73)/108 come from isitsolved.com preprints. Only their arithmetic was checked.
4. **Formal boundary.**
   * Lean proves the endpoint from the hypothesis structure `Counts`.
   * The following are paper-only: the PNT, record extraction, averaging lemma (3), nonvanishing of the forms, the integer-product route, and the reading of the dual masses as a barrier.
   * `Frequent` assumes PNT as `PrimeLimits`.

   All of this is disclosed in REPORT §8, so it is not hidden. It does mean "49 Lean theorems" ≠ "formal proof of the record".
5. **Wording of the 655-record row.** The integer product still relies on the weighted-average lemma and on subsequence limits. Suggest saying so in the REPORT table, not only in FINITE.md.
6. **Thin margin.** The boxed endpoint exceeds the true optimum of the method by only 6.5×10⁻¹⁹. It is exact and correct, but any re-rounding of the 17-digit decimal downward would break it. Recommend recording the exact optimum ≈ 0.812721345091998919348… alongside it.

## 6. Recommendation
Accept. The record c_* < 0.81272134509199892 is a correct, strict improvement over 0.81272439812448 and 0.812742981…. The six-form barrier is an exact and correctly scoped obstruction. The two density results are correct partial results for #317 (claim2 variant) and #311, and neither solves its problem.
