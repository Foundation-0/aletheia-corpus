Reading API keys from the system keyring (set them as environment variables to skip this)
Settings for model 'zai-glm-5-3-flash-vibe-free' are ignored: no such model is available.
All files read. Here is the audit report.

---

# Audit Report: `s243_audit` (STRIKE-0 Schur–Steklov–π Bundle)

## VERDICT: **PASS**

## SEVERITY_COUNTS: Critical **0** · High **0** · Medium **0** · Low **2**

---

## 1. Lean 4.36.0 Constructive Integrity & Non-Vacuity — PASS

- **Banned constructs:** None found in any of the 8 `.lean` files. No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`. Only `decide`/`omega`/`rfl` tactics (kernel-checked). `lake-manifest.json` has `"packages": []`; `lakefile.toml` declares no dependencies; imports are only `SchurSteklov.*` — zero Mathlib, zero external Lean deps.
- **Axiom coverage:** `VerifyAxioms.lean` issues `#print axioms` on exactly **65** theorems (13 + 9 + 14 + 6 + 6 + 17), matching every entry in the receipt's ledger one-to-one; no hidden/unchecked exported theorems. (Note: the live `lake build` / `lean VerifyAxioms.lean` runs were not re-executed in this read-only audit; the receipt's RC=0 claims are internally consistent with the source.)
- **Vacuity inspection:** No `False → P` or degenerate signatures. The headline theorems are conditional-but-instantiable, not vacuous: `all_even_n_sum_rule_and_eigenvalues` (PolyIdentity.lean:774) requires a primitive `(2M)`-th root, cancellation, and coupling hypotheses — satisfiable in `Q[x]/(Φ_N)`, and instantiated concretely in `ConcreteRings.lean`. `galois_descent_iff_1_2_3_4_6` (GaloisDescent.lean:295), `strict_galois_descent_iff_8_or_12` (GaloisDescent.lean:330), and `schur_entry_s1_rational_forces_2_3_4_6` (GaloisDescent.lean:355, with `M ≥ 2`, `a ≠ 0`) are genuine iff/bridge statements with non-degenerate hypotheses. Every module carries a concrete `nonvacuity_*` `rfl` witness.

## 2. Mathematical Exactness — PASS

- Sum rule `Σ_{odd d} csc²(πd/N) = N²/4` (i.e. `M·Σg_d = M²`), odd spectrum `2·min(m,N−m)+1`, Schur eigenvalues `μ_m = (2m+1)(N+1−2m)/(M+1)`, and diagonal `s_0 = (2M²+6M+1)/(3(M+1))` are all consistently stated in Lean and checked exactly in `verify_strike0.py` over `N ∈ {2,…,24}`.
- `N=12` ring `[109/21, −8/7, −8/21, −2/7, −8/21, −8/7]` is internally consistent: cleared by `(M+1)q² = 63` → `[327,−72,−24,−18,−24,−72] = 3·[109,−24,−8,−6,−8,−24]` (ConcreteRings.lean:236-262), matching the Python `expected_s12`. Full 6D integer eigenbasis (39, 99×2, 135×2, 147) verified by `rfl`.
- Iff classification `N ∈ {2,4,6,8,12}` from Niven–Chebyshev (`M ∈ {1,2,3,4,6}`) is exact; strict descent `{8,12}`; `N=10` obstruction is explicit (`√5` coefficient `−20 ≠ 0`, ConcreteRings.lean:296-303).
- Steklov sandwich `1+t/3 ≤ t/s ≤ 1+t/(3−t)` (SteklovEnvelope.lean:259); Archimedes envelope on `2/(π²d²)`: `49/(242d²) = 2/(22/7)²d²` and `10082/(49729d²) = 2/(223/71)²d²` — algebraically tight, correct. Euler `π²/8` sandwiches present and strict.
- Part C: `a2_u1_counterexample` (AquariusA2.lean:130) is a genuine counterexample (at `u=1`, `w=0` kills the tangency factor for any `C ≠ −1`); interior iff (`w ≠ 0`) and continuity repair are correctly stated. Ser7 `A12(a)`: `dp` vanishes through `α⁴`, `F·P_μ` at `α⁵`, `k_4` enters only at `α⁷` as `−k4·q2³`, cubic break `−k3·q2²` at `α⁵` (TaylorJet7A12.lean:262-330) — matches receipt.

## 3. Exact-Q Python Verifier — PASS

- `fractions.Fraction`/`int` only; zero `float`/`math.sin`/`math.pi`; zero bare `assert` (all checks via `require()` with named codes; self-AST audit enforces this). No `X−X==0` tautologies.
- All **9** R5 controls call the real verifier functions on domain-valid inputs (`verify_ring_sum_and_spectrum`, `verify_galois_descent_claim`, `verify_s12_exact_vector`, `verify_steklov_defect_ratio`, `verify_a2_profile_on_boundary`, `verify_a12_7jet_instance`) and expect the specific semantic error code — genuine must-fail controls, not synthetic rejections.

## 4. Prior-Art / Hygiene — PASS (with notes)

- N0/N1/N2 tags are scoped honestly; Niven, Cauchy–Basel, Archimedes, and `aquariuslab/aquarius` (`paper.tex:183, 565-569, 758`) are credited as prior art. No raw unix home paths anywhere in the bundle.

## Findings

1. **[Low]** `verify_strike0.py:24` and `verify_strike0.py:593` — docstring/section header say "Seven … R5 must-fail perturbation controls" but the suite implements and the receipt lists **9**. Documentation inconsistency only; no rigor impact.
2. **[Low]** `STRIKE0_RECEIPT.md:3` — contains internal tracking ID `track-s243-schur-steklov-pi-galois/` and the bundle ships no LICENSE/attribution file (attribution exists only inline in the receipt). Hygiene nit.

## PROMOTE_TO_F0_AND_UPSTREAM: **YES**
