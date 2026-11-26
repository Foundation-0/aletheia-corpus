# Track S130 Report: `LoopCDStrang` — Pure-`Init` `Lean 4.36.0` Constructive Proofs of Spherical Chord Self-Damping & Palindromic Strang `SU(2, Q)` BCH Quadratic Cancellation

- **Track:** `S130` (`EXP-Q26b` Part 2, Mechanizing `Track S121` Spherical & `SU(2)` Spinor Holonomy Laws)
- **Epistemic Status:** `[EXACT_PROVEN]` (`38 / 38` pure-`Init` `Lean 4.36.0` theorems, `leanchecker --fresh LoopCDStrang` `EC=0`, `0` `Classical.choice`, `0` `bv_decide`, `0` `native_decide`, `0` `sorryAx`, `0` `partial def`, `0` warnings)
- **Toolchain:** `leanprover/lean4:v4.36.0` (`"packages": []` in `lake-manifest.json`), Pure Python 3 Standard Library (`0` IEEE-754 floats in AST, `0` bare `assert`s)

---

## 1. Executive Summary & Main Constructive Theorems

`LoopCDStrang` provides a zero-dependency, pure-`Init` **`Lean 4.36.0`** formalization of all four geometric and non-Abelian Lie-holonomy theorems discovered empirically and rationally in `Track S121` (`LoopCD` latent chord guidance vs. `HoloSphere` `SU(2)` spinor holonomy). Rather than importing Mathlib, Batteries, or compiled SAT/LRAT reflection (`Std.Tactic.BVDecide`), `LoopCDStrang/IntPoly.lean` constructs a self-contained multivariate commutative-ring normalizer (`poly_eq_of_norm_eq`, depending on **`[propext]` only**) paired with an exact non-perturbative cubic-remainder jet algebra (`Jet3`: $c_0 + t c_1 + t^2 c_2 + t^3 \mathrm{rem}$ over $\mathbb{Z}$).

1. **Theorem 1 — `LoopCD` Spherical Chord Self-Damping Saturation Gap (`thm1_loopcd_chord_saturation_gap_exact`, `[propext]`):**
   - For any unit vectors $h_1, h_R \in S^{d-1}$ with half-angle tangent $s = \tan(\theta/2) = p/q > 0$ ($p, q \in \mathbb{Z}_{>0}$) and any guidance weight $\omega = u/v \ge 0$ ($u \ge 0, v > 0$), Euclidean chord extrapolation $h_{\mathrm{raw}} = (1 + \omega) h_R - \omega h_1$ followed by `RMSNorm` radial projection satisfies:
     $$\tan\alpha = \frac{\omega \sin\theta}{1 + \omega(1 - \cos\theta)} = \frac{2 \omega s}{1 + (1 + 2\omega) s^2}, \qquad \tan\!\left(\frac{\pi - \theta}{2}\right) - \tan\alpha = \frac{1 + s^2}{s\bigl(1 + (1 + 2\omega) s^2\bigr)} > 0.$$
   - Because $\tan\alpha < \cot(\theta/2) = \tan((\pi - \theta)/2)$ strictly for all $\omega \ge 0$, the total angle $\theta + \alpha < (\pi + \theta)/2 < \pi$ never crosses the chord normal or wraps past the antipode, whereas geodesic SLERP at $\theta = \pi/2, \omega = 1$ wraps to $h_{\mathrm{SLERP}} = -h_1$ (`slerp_wraps_antipode_at_90deg_vs_loopcd`, `0` axioms).
2. **Theorem 2 — Right-Ordered Palindromic Strang vs. Left-Ordered Non-Abelian `SU(2, Q)` BCH Quadratic Cancellation (`thm2a_right_strang_bch_quadratic_zero` & `thm2b_left_ordered_bch_quadratic_defect_nonzero`, `[propext]`):**
   - Proves exact `SU(2, Q)` unit-norm preservation (`cayley_su2_unit_norm_exact`) and the exact non-Abelian Cayley-BCH group homomorphism $\mathcal{C}(x \oplus_C y) = \mathcal{C}(x)\mathcal{C}(y)$ (`cayley_compose_su2_exact`) over $\mathbb{H}_{\mathbb{Q}}$.
   - Using non-perturbative `Jet3` arithmetic (`0` Taylor truncation error) for $w_1 = t a / S$, $w_R = t b / S$ ($a, b \in \mathbb{Z}^3$) and $\omega = u/v$, proves universally that right-ordered palindromic Strang extrapolation $U_R (U_1^{-1} U_R)^\omega$ (`w_R ⊕_C (ω ((-w_1) ⊕_C w_R))`) against linear Cayley guidance $w_{\mathrm{guide}} = (1 + \omega) w_R - \omega w_1$ has **identically zero degree-0, degree-1, AND degree-2 Lie-commutator defect**, factoring exactly over $\mathbb{Z}[t, S, u, v, a, b]$ as $t^3 \cdot \mathrm{rem}$ (`thm2a_right_strang_bch_quadratic_zero`).
   - Conversely, non-palindromic left ordering $(U_1^{-1} U_R)^\omega U_R$ retains an exact nonzero quadratic commutator defect $-4 v^2 u S^9 (a \times b)$ (`(0, 0, -4)` on $a = e_1, b = e_2, u = v = S = 1$; `thm2b_left_ordered_bch_quadratic_defect_nonzero`), yielding strict squared-chordal-error hierarchy $0 < E_{\mathrm{right}} < E_{\mathrm{left}}$ across dyadic scales $N \in \{1, 2, 4, 8\}$ with $> 60\times$ step-halving decay (`thm2c_dyadic_su2_chordal_hierarchy_witness`, `0` axioms).
3. **Theorem 3 — Acute-Ball Denominator Safety Floors `9/25 > 0` & `81/625 > 0` (`thm3a_acute_ball_spinor_denom_ge_9_25`, `thm3b_acute_ball_cayley_denom_ge_81_625`, `thm3c_acute_ball_81_625_tight`):**
   - Via an exact square-root-free algebraic sum-of-nonnegatives identity (`acute_ball_cayley_denom_sos_identity`, `[propext]`):
     $$625\bigl(d_a^2 d_b^2 + \|a\|^2\|b\|^2 \pm 2 d_a d_b \langle a, b\rangle\bigr) - 81 d_a^2 d_b^2 = 625\|d_b a \pm d_a b\|^2 + 9 d_a^2 \Delta_b + 9 d_b^2 \Delta_a + \Delta_a \Delta_b,$$
     where $\Delta_a = 16 d_a^2 - 25\|a\|^2 \ge 0$ and $\Delta_b = 16 d_b^2 - 25\|b\|^2 \ge 0$, proves universally that for all $\|w_1\|, \|w_R\| \le 4/5$ and all $\omega \in [0, 1]$, spinor half-tangent denominators satisfy $\ge 9/25 > 0$ and Cayley composition denominators satisfy $\ge 81/625 > 0$, achieved tightly at $w_1 = (4/5, 0, 0), w_R = (-4/5, 0, 0)$.
4. **Theorem 4 — Commutative / Collinear Exact All-Orders Collapse (`thm4a_commuting_cayley_quat_commute`, `thm4b_commutative_left_right_collapse`, `thm4c_collinear_left_right_cayley_sum_exact`):**
   - Whenever $w_1 \times w_R = (0, 0, 0)$ (in particular for any collinear pair $w_1 = \alpha e, w_R = \beta e$), quaternion Cayley rotors commute identically, right-ordered and left-ordered fractional extrapolators coincide component-for-component to all orders for every $\omega = u/v$, and at $\omega = 1$ both coincide identically with the iterated Cayley sum $(w_R \oplus_C (-w_1)) \oplus_C w_R$.

---

## 2. Cold `Lean 4.36.0` Build, `leanchecker --fresh`, & Complete Axiom Audit

Executed in a clean ephemeral directory under scrubbed CPU-only environment (`env -i CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`):

| Verification Gate | Observed Output | Status |
| :--- | :--- | :---: |
| `lake-manifest.json` | `"packages": []` (`0` Mathlib, `0` Batteries, `0` `Std.Tactic.BVDecide`) | **PASS** |
| Cold `lake build` (`10/10` jobs) | `18.738 s`, `0` errors, `0` warnings (`5` `.lean` files, `1,892` LoC) | **PASS** |
| `lake env leanchecker --fresh LoopCDStrang` | `102.530 s`, `EC = 0` (independent fresh kernel environment replay) | **PASS** |
| `lake env lean AxiomAudit.lean` | `38 / 38` public theorems: `3` zero-axiom `[]`, `29` `[propext]`, `6` `[propext, Quot.sound]` | **PASS** |
| `Classical.choice` / `_native.*` / `sorryAx` | **`0 / 38`** (`100%` constructive pure-kernel proofs) | **PASS** |

### Complete 38-Theorem Catalog (`LoopCDStrang`)

| # | Module | Public Theorem | Axiom Footprint |
| :---: | :--- | :--- | :--- |
| 1 | `IntPoly` | `evalPoly_norm` | `[propext]` |
| 2 | `IntPoly` | `poly_eq_of_norm_eq` | `[propext]` |
| 3 | `IntPoly` | `Jet3.eval_const` | `[propext]` |
| 4 | `IntPoly` | `Jet3.eval_varT` | `[propext]` |
| 5 | `IntPoly` | `Jet3.eval_neg` | `[propext]` |
| 6 | `IntPoly` | `Jet3.eval_add` | `[propext]` |
| 7 | `IntPoly` | `Jet3.eval_sub` | `[propext]` |
| 8 | `IntPoly` | `Jet3.eval_scale` | `[propext]` |
| 9 | `IntPoly` | `Jet3.eval_mul` | `[propext]` |
| 10 | `IntPoly` | `int_sq_nonneg` | `[propext]` |
| 11 | `IntPoly` | `int_sq_pos_of_pos` | `[propext]` |
| 12 | `SphereChord` | `stereo_unit_circle_exact` | `[propext]` |
| 13 | `SphereChord` | `loopcd_denom_pos` | `[propext]` |
| 14 | `SphereChord` | `loopcd_tan_alpha_trig_eq_rational` | `[propext]` |
| 15 | `SphereChord` | `loopcd_raw_norm_sq_exact` | `[propext]` |
| 16 | `SphereChord` | `thm1_loopcd_chord_saturation_gap_exact` | `[propext]` |
| 17 | `SphereChord` | `loopcd_tan_alpha_strict_mono_omega` | `[propext]` |
| 18 | `SphereChord` | `slerp_wraps_antipode_at_90deg_vs_loopcd` | `[]` (zero axioms) |
| 19 | `QuatStrang` | `quat_mul_assoc` | `[propext]` |
| 20 | `QuatStrang` | `palindromic_conjugation_identity` | `[propext]` |
| 21 | `QuatStrang` | `quat_norm_sq_mul` | `[propext]` |
| 22 | `QuatStrang` | `normSq3_nonneg` | `[propext]` |
| 23 | `QuatStrang` | `cayley_su2_unit_norm_exact` | `[propext]` |
| 24 | `QuatStrang` | `cayley_compose_su2_exact` | `[propext, Quot.sound]` |
| 25 | `QuatStrang` | `rightStrangDefectJet_eval_eq` | `[propext]` |
| 26 | `QuatStrang` | `leftOrderedDefectJet_eval_eq` | `[propext]` |
| 27 | `QuatStrang` | `thm2a_right_strang_bch_quadratic_zero` | `[propext]` |
| 28 | `QuatStrang` | `thm2b_left_ordered_bch_quadratic_defect_nonzero` | `[propext]` |
| 29 | `QuatStrang` | `thm2c_dyadic_su2_chordal_hierarchy_witness` | `[]` (zero axioms) |
| 30 | `QuatStrang` | `acute_ball_cayley_denom_sos_identity` | `[propext]` |
| 31 | `QuatStrang` | `acute_ball_closed_under_unit_omega` | `[propext]` |
| 32 | `QuatStrang` | `thm3a_acute_ball_spinor_denom_ge_9_25` | `[propext, Quot.sound]` |
| 33 | `QuatStrang` | `thm3b_acute_ball_cayley_denom_ge_81_625` | `[propext, Quot.sound]` |
| 34 | `QuatStrang` | `thm3c_acute_ball_81_625_tight` | `[]` (zero axioms) |
| 35 | `QuatStrang` | `cayley_comp_commutator_exact` | `[propext]` |
| 36 | `QuatStrang` | `thm4a_commuting_cayley_quat_commute` | `[propext, Quot.sound]` |
| 37 | `QuatStrang` | `thm4b_commutative_left_right_collapse` | `[propext, Quot.sound]` |
| 38 | `QuatStrang` | `thm4c_collinear_left_right_cayley_sum_exact` | `[propext, Quot.sound]` |

---

## 3. Pure-$\mathbb{Q}$ Verification, 3-Mode `-I` Determinism, & `100.0%` Mutation Receipts

1. **3-Mode Isolated `-I` Determinism (`verify_s130_loopcd_strang.py`):**
   - `-I -B -W error`, `-I -B`, and `-I -O -B` emit byte-identical JSON (`stdout_sha256 = 2f05663e4349dde34f1b39fc9596e4db5f623222d9743d7a708ddf9d9bde67ef`, `payload_sha256 = 783da945b0e8adea6514f79b64966b3f6870ad542660cc1a4bcbeea43be3a88c`).
   - `test_verify_s130_loopcd_strang_r5.py` passes `5 / 5 OK` across all 3 isolated `-I` modes (`0.52 s`), and `test_s130_live_leanchecker.py` passes cold end-to-end `lake build` + `leanchecker --fresh LoopCDStrang` + `AxiomAudit.lean` (`1 / 1 OK`, `114.84 s`).
2. **Mutation Testing (`--max-mutants 0`, Zero Floats in AST, Zero Bare Asserts):**
   - Default `aletheia mutate`: **`81 / 81 = 100.0%` killed (`survived = 0`, `truncated = False`, `null_mutant = passed`)**.
   - `--guards require_ok` `aletheia mutate`: **`81 / 81 = 100.0%` killed (`survived = 0`, `truncated = False`, `null_mutant = passed`)**.
   - Whole-file AST `BoolOp` (`and` $\leftrightarrow$ `or`) sweep: **`7 / 7 = 100.0%` killed (`survived = 0`)**.

---

## 4. Deliverable File SHA-256 Manifest (`0` `.lake/` / `.olean` / `__pycache__` Residue)

| Relative Path | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `lean/lean-toolchain` | `1` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lean/lakefile.toml` | `6` | `110` | `aae789c28d8021d751bf40bfb3fd72d9e82bf793218cf03b2f53cf83a0f83a67` |
| `lean/lake-manifest.json` | `5` | `118` | `f664f84ffe4b7ee66a9e116d7c6a1d62d55d429830c8432501a439bdbc36c511` |
| `lean/LoopCDStrang.lean` | `3` | `91` | `cd067e930862bf628fe88aad30bbbffb00bf0375c0c9f34034c0c55e70b07006` |
| `lean/LoopCDStrang/IntPoly.lean` | `402` | `16,281` | `5c2ceb678d00239739b7e3483cde7cf0b8a8c8653cd0f993547385d09c42c972` |
| `lean/LoopCDStrang/SphereChord.lean` | `249` | `11,821` | `bc9a572944dca892d251986b3d7c61071d84f55c9805464da8445d366793fb81` |
| `lean/LoopCDStrang/QuatStrang.lean` | `1,193` | `66,564` | `13609d348ee5933097b8dc0091b6a843f4fba83b68c6d95229b827c0fba91a19` |
| `lean/AxiomAudit.lean` | `45` | `2,273` | `43775e2730b1c7d8c464c45ad79461367a3971a662fa93e557fe7b86f2232d6e` |
| `lean/axiom_audit.log` | `38` | `2,776` | `6fca3614e110110e1b427ea6d0e57b84742128ba3cb1008a8a3c0235fc22b1a8` |
| `verify_s130_loopcd_strang.py` | `565` | `23,740` | `1e2cecc81aa8547681b4405232346492e6d24d99323ed810ae3c6006050816d9` |
| `test_verify_s130_loopcd_strang_r5.py` | `291` | `16,684` | `aa9445fe09bb0eb5c19a3ad61ec41b6e97dcecc077d19ac2ef433a24df302bd7` |
| `test_s130_live_leanchecker.py` | `28` | `889` | `c8a8d6c314cc0d018b32cfe46ca62472d8de31185228c3f0365e9fd294c23b5a` |
