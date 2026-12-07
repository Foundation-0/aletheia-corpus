# Track S21h (`EXP-Q19`): Exact-Rational Witness to Pure-`Init` Lean `4.36.0` Certificate Compiler for `Foundation-0/point-charges#6`

## 1. Executive Summary

- **Objective:** Close the formal-verification compilation gap tracked by `Foundation-0/point-charges#6` by building a deterministic, zero-float, zero-external-dependency (`pure Init`) compiler that translates exact-rational point-charge witnesses from `S20a`, `S21d`, `S21g`, `S140`, and `S119` into a standalone Lean `4.36.0` certificate module (`PointChargesExactCert.lean`) verified both by live `lean` (`0` warnings, `0` errors) and by an independent cold kernel replay (`leanchecker --fresh`, exit code `0`).
- **Headline Result:**
  - **22 / 22 theorems kernel-checked** in pure `Init` (`leanprover/lean4:v4.36.0`, **0 external packages**, **0 Mathlib**, **0 `Classical.choice`**, **0 `bv_decide`**, **0 `native_decide`**, **0 `sorryAx`**, **0 warnings**, **`leanchecker --fresh EC=0`**):
    - **14 universal (`∀`) theorems (`t01`–`t14`)** covering exact Coulomb Hessian tracelessness, arbitrary-charge Earnshaw non-definiteness, planar off-plane confinement & curvature signs, general $3\times 3$ Lagrange congruence quadratic-form identity & Morse index $1$/$2$ certificates, axis-aligned box disjointness, exact rational $1/\sqrt{r^2}$ bracket monotonicity, Al-Bīrūnī *Istīʿāb* stereographic $S^2(\mathbb{Q})$ unit-sphere & chord-distance identities, `HoloSphere` Cayley $S^3(\mathbb{Q})$ unit-norm & equatorial reduction, the $n=3$ isosceles cubic cancellation & Pythagorean roots, and the Law-5 regular-tetrahedron $S^2(\mathbb{Q})$ $\sqrt{3}\notin\mathbb{Q}$ obstruction.
    - **8 compiled witness theorems (`t15`–`t22`)** emitted directly from canonical exact-rational JSON (`s21h_witness_pack.json`) — **7 of 8 with literally zero axioms (`∅`)** and 1 (`t21`) using only `[propext]`.
  - **Deterministic Verification Gates:** `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical parity on `--standalone`, `--check --offline --json`, and `test_s21h_point_charges_lean_r5.py` (under `env -i PATH=/usr/bin:/bin HOME=/nonexistent`); **`152 / 152 = 100.0%`** mutation kill rate (`aletheia mutate --max-mutants 0 --workers 4 --timeout 25`, both default and `--guards require_ok`, `0` survived, `truncated: false`); `aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --strict-unseeded` **`PASS` (`0` findings)**.

---

## 2. Upstream Landscape (`SOP-9` Inspection of `Foundation-0/point-charges`)

Live read-only inspection of public repository `Foundation-0/point-charges` (`isPrivate: false`):
- **Issue `#6`** calls for mechanized formal verification of exact electrostatic equilibrium and counterexample certificates.
- **PR `#17` (MERGED)** added a Mathlib `v4.18.0` statement-only draft (`formal/PointCharges.lean`) with `0` proved theorems; `formal/README.md` explicitly identifies exact rational witness encoding and proved kernel replay as the next milestone.
- **PR `#25` (MERGED)** landed the `n = 6, 7, 8` Maxwell counterexample witnesses (including `n = 8` with `51 > 49` certified equilibrium boxes); **PR `#26` (OPEN)** stages the `n = 3` exact Weierstrass incenter & planar confinement theorems.
- **What Track S21h adds:** Rather than requiring multi-gigabyte Mathlib builds or real-analysis axioms, `compile_point_charges_lean_cert.py` compiles exact cleared-denominator integer & rational certificates directly into **pure-`Init` Lean `4.36.0`** (`740` lines, compiles in `~5 s`, passes cold `leanchecker --fresh`).

---

## 3. Cross-Track & Historical Operator Bridges (`SOP-16` Verified Interposition)

Graph interposition (`tools/epistemic_rag_graph.py --interpose --verify-operators --top-k 10`) confirmed exact shared algebraic operators linking this compiler to existing verified tracks and historical mathematical traditions:

| Bridge Target | Shared Operator | Formalized Theorem(s) in `PointChargesExactCert.lean` |
|---|---|---|
| `track-s140` / Al-Bīrūnī *Istīʿāb* | Rational stereographic parametrization $\sigma : \mathbb{Q}^2 \to S^2(\mathbb{Q})$ and rational chord-distance formula | `t10_biruni_stereographic_unit_sphere`, `t11_biruni_stereographic_chord_distance_sq`, `t22_compiled_biruni_s140_holosphere_s119_bridges` |
| `track-s119` / `holosphere/HoloSphereInvariants.lean` | Rational Cayley lift $C : \mathbb{Q}^3 \to S^3(\mathbb{Q})$ (`cayley_su2_unitary`) whose equatorial slice $w_3 = 0$ reproduces Al-Bīrūnī $S^2(\mathbb{Q})$ | `t12_holosphere_cayley_s3_unit_norm_and_equatorial_bridge`, `t22_compiled_biruni_s140_holosphere_s119_bridges` |
| `track-s20a` (`n = 2, 4`) & `track-s21d` (`n = 8`) | Exact outward-rounded $2^{40}$ integer-grid box disjointness, site avoidance, and Poincaré–Hopf Morse counts (`11 > 9`, `51 > 49`) | `t08_disjoint_boxes_no_common_point`, `t19_compiled_s20a_n4_eleven_disjointness_and_morse`, `t20_compiled_s21d_n8_fiftyone_disjointness_and_morse` |
| `track-s21g` (`n = 3`) & `T4` (*Fangcheng*) | Exact rational Weierstrass incenter equilibria, cleared-denominator integer linear/Hessian arithmetic, and off-plane $z$-confinement | `t01`–`t07`, `t13`, `t15`–`t18` |

---

## 4. Exact 22-Theorem Inventory (`PointChargesExactCert.lean`)

Every theorem below was verified live by Lean `4.36.0` (`#print axioms`) and re-checked from scratch by `leanchecker --fresh` (`EC=0`).

### 4.1 Fourteen Universal (`∀`) Theorems (`t01`–`t14`)

| # | Theorem Name | Exact Statement Proved in Lean `4.36.0` | Axioms |
|---|---|---|---|
| `t01` | `t01_coulomb_single_hessian_trace_zero` | `∀ w dx dy dz : Int, symTrace (coulombSingleHessian w dx dy dz) = 0` | `[propext, Quot.sound]` |
| `t02` | `t02_earnshaw_total_hessian_trace_zero` | `∀ terms : List CoulombTermZ, symTrace (totalCoulombHessian terms) = 0` (structural induction) | `[propext, Quot.sound]` |
| `t03` | `t03_earnshaw_no_strict_definite_quadform` | `∀ h : Sym3Z, symTrace h = 0 →` quadratic form is neither strictly positive definite nor strictly negative definite on nonzero `Vec3Z` | `[propext, Quot.sound]` |
| `t04` | `t04_planar_offplane_force_and_z_curvature` | `∀ z ws, allPosNonEmpty ws →` `(z > 0 → planarForceZ < 0) ∧ (z < 0 → planarForceZ > 0) ∧ planarHessZZ < 0 ∧ 0 < planarInPlaneTrace` | `[propext, Quot.sound]` |
| `t05` | `t05_lagrange_congruence_quadform_identity` | `∀ s h u, quadFormSym h (matVec s u) = quadFormSym (congruenceSym s h) u` | `[propext, Quot.sound]` |
| `t06` | `t06_lagrange_diagonal_morse_index2_witness` | `∀ s h d1 d2 d3`, congruence to `diag(d1, d2, d3)` with `d1 > 0, d2 < 0, d3 < 0` yields `Q(s e1) > 0, Q(s e2) < 0, Q(s e3) < 0` | `[propext, Quot.sound]` |
| `t07` | `t07_lagrange_diagonal_morse_index1_witness` | `∀ s h d1 d2 d3`, congruence to `diag(d1, d2, d3)` with `d1 > 0, d2 > 0, d3 < 0` yields `Q(s e1) > 0, Q(s e2) > 0, Q(s e3) < 0` | `[propext, Quot.sound]` |
| `t08` | `t08_disjoint_boxes_no_common_point` | `∀ b1 b2, boxDisjoint b1 b2 = true → ∀ x : Vec3Z, ¬(inBox x b1 ∧ inBox x b2)` | `[propext, Quot.sound]` |
| `t09` | `t09_inv_sqrt_bracket_order_preservation` | `∀ ln ld un ud r2n r2d : Nat, 0 < r2d → ln^2 r2d ≤ r2n ld^2 → r2n ud^2 ≤ un^2 r2d → ln ud ≤ un ld` | `[propext, Quot.sound]` |
| `t10` | `t10_biruni_stereographic_unit_sphere` | `∀ un ud vn vd : Int`, cleared-denominator stereographic coordinates satisfy $a^2 + b^2 + c^2 = d^2$ | `[propext, Quot.sound]` |
| `t11` | `t11_biruni_stereographic_chord_distance_sq` | `∀ u1 v1 u2 v2 : Int`, cleared-denominator chord distance identity $dx^2 + dy^2 + dz^2 = 4((u_1-u_2)^2 + (v_1-v_2)^2) d_1 d_2$ | `[propext, Quot.sound]` |
| `t12` | `t12_holosphere_cayley_s3_unit_norm_and_equatorial_bridge` | `∀ w1 w2 w3 : Int`, Cayley $S^3$ unit-norm identity $(1-s)^2 + \sum (2 w_k)^2 = (1+s)^2$ and equatorial sign relation $1 - s_2 = -(s_2 - 1)$ | `[propext, Quot.sound]` |
| `t13` | `t13_n3_isosceles_cubic_cancellation_and_pythagorean_roots` | `∀ h y k : Int`, exact algebraic factorization $(h-y)(h-3y)(1+y^2) - 3y^2(h-y)^2 = (h-y)(h - 3y - 2hy^2)$ and rational root family $h = 3k/(k^2-2)$ | `[propext, Quot.sound]` |
| `t14` | `t14_regular_tetrahedron_s2q_sqrt3_obstruction` | `∀ a b : Nat, 0 < b → 3 * (b * b) ≠ a * a` (strong-induction descent proving $\sqrt{3} \notin \mathbb{Q}$) | `[propext, Quot.sound]` |

### 4.2 Eight Compiled Exact-Rational Witness Theorems (`t15`–`t22`)

| # | Theorem Name | Compiled Exact Witness Checked in Lean Kernel | Axioms |
|---|---|---|---|
| `t15` | `t15_compiled_n2_analytic_equilibrium_and_hessian` | `n = 2` equal-charge analytic equilibrium (`diag(4, -2, -2)`, $\det = 16 \neq 0$, Morse index `2`) | `∅` (none) |
| `t16` | `t16_compiled_n3_weierstrass_incenter_iso_acute` | `n = 3` acute isosceles Weierstrass incenter (`v=(1/3,1/3,1/7)`, `diag(384/625, 384/625, -768/625)`, Morse index `1`) | `∅` (none) |
| `t17` | `t17_compiled_n3_weierstrass_incenter_scalene` | `n = 3` scalene Weierstrass incenter (`v=(1/4,1/5,5/14)`, `diag(30780/48841, 30780/48841, -61560/48841)`, Morse index `1`) | `∅` (none) |
| `t18` | `t18_compiled_n3_pythagorean_off_plane_confinement` | `n = 3` Pythagorean planar triangle at $z = 4$ ($r_k = 5$ exact, $V_z = -12/125 < 0$, $H_{zz} < 0$) | `∅` (none) |
| `t19` | `t19_compiled_s20a_n4_eleven_disjointness_and_morse` | `S20a` `n = 4`: `11` outward-rounded $2^{40}$ boxes, `55/55` pairwise disjoint, `44/44` site-avoiding, `m1=4, m2=7`, $m_2 - m_1 = 3$, `11 > 9` | `∅` (none) |
| `t20` | `t20_compiled_s21d_n8_fiftyone_disjointness_and_morse` | `S21d` `n = 8`: `51` outward-rounded $2^{40}$ boxes, `1,275/1,275` pairwise disjoint, `408/408` site-avoiding, `m1=22, m2=29`, $m_2 - m_1 = 7$, `51 > 49` | `∅` (none) |
| `t21` | `t21_compiled_thomson_s2q_energy_dominance` | Exact $S^2(\mathbb{Q})$ Thomson energy comparison: `N=4` rational near-tetrahedron ($E_2 = 83825/36864 > 9/4$) vs equatorial square ($E_2 = 5/2$) + strict 12-bit $E_1$ bracket separation; `N=6` regular octahedron ($E_2 = 27/4$) vs equatorial 6-gon ($E_2 = 2641/288$) + strict $E_1$ bracket separation | `[propext]` |
| `t22` | `t22_compiled_biruni_s140_holosphere_s119_bridges` | `S140` stereographic pairs on $S^2(\mathbb{Q})$ with exact rational chord-squared match + `S119` Cayley $S^3(\mathbb{Q})$ norm-1 point `(-37/325, 144/325, -192/325, 216/325)` & equatorial $w_3 = 0$ identity | `∅` (none) |

---

## 5. Honest Law-4 / Law-5 Scope Boundaries & Obstructions

1. **Regular Tetrahedron $S^2(\mathbb{Q})$ Obstruction (`t14`):** A regular tetrahedron inscribed in the unit sphere $S^2 \subset \mathbb{R}^3$ has signed volume $\frac{8}{9\sqrt{3}} \notin \mathbb{Q}$, whereas any four points in $S^2(\mathbb{Q})$ span a rational volume $\det/6 \in \mathbb{Q}$. Theorem `t14` proves $\forall a, b \in \mathbb{N}, b > 0 \implies 3b^2 \neq a^2$ in pure `Init`, so no rational regular tetrahedron exists on $S^2(\mathbb{Q})$; accordingly `t21` uses a verified rational near-tetrahedron on $S^2(\mathbb{Q})$ ($E_2 = 83825/36864 \approx 2.2739 > 9/4 = 2.25$, strictly below the equatorial square $5/2 = 2.50$) alongside the exact rational regular octahedron for $N=6$ ($E_2 = 27/4 < 2641/288$).
2. **Scope of `t19` and `t20` (Exact Box Geometry vs. Interval Krawczyk Existence):** `PointChargesExactCert.lean` formally verifies in Lean's kernel that the outward-rounded $2^{40}$ integer-grid enclosures of the `11` (`n=4`) and `51` (`n=8`) equilibrium boxes are strictly pairwise disjoint (`t08` + `t19`/`t20`), strictly avoid all charge sites, and satisfy the Poincaré–Hopf Morse-index count ($m_2 - m_1 = n - 1$) exceeding Maxwell's $(n-1)^2$ bound (`11 > 9`, `51 > 49`). The analytic Krawczyk contraction proof that each individual box contains a unique root of $\nabla V = 0$ over $\mathbb{R}^3$ is certified by the upstream outward-rounded interval verifiers (`S20a`, `S21d`) and is **not** re-proved in real analysis inside pure-`Init` Lean.
3. **Scope of `t06` / `t07`:** `t06` and `t07` certify Morse-index sign witnesses from any integer congruence matrix $S$ diagonalizing $H$ ($S^\top H S = \mathrm{diag}(d_1, d_2, d_3)$), with non-degeneracy checked via $\det(H) \neq 0$ in `t15`–`t17`. General real Sylvester inertia over $\mathbb{R}^3$ is outside pure-`Init` arithmetic.
4. **Compute & Environment:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU touch). No hardware energy or power claims are made (`energy_power_status: UNCONTROLLED_LAPTOP_NOT_CLAIMED`).

---

## 6. Verification Receipts & Exact Artifact SHA-256 Manifest

- **Live Lean `4.36.0` + `leanchecker --fresh` Verification:**
  - `compile_point_charges_lean_cert.py --check --json` -> `valid: true`, `theorems_verified: 22`, `live_lean_checked: true`, `leanchecker_fresh_ec: 0`, `allowed_axioms: ["Quot.sound", "propext"]`.
- **3-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `--standalone` stdout SHA-256 (all 3 modes identical & equal to on-disk `point_charges_lean_cert.json`): `59af5e20b17ec403d9479f9f50882cef1efd7cb7f72a1057dce826b3a658a780`
  - `--check --offline --json` stdout SHA-256 (all 3 modes identical): `957949c998969e3874850fb776f274734cf21904932a899c3ecd653d68dd0942`
  - `test_s21h_point_charges_lean_r5.py` under `env -i PATH=/usr/bin:/bin HOME=/nonexistent`: `7/7 OK` ×3 (`0` skips, `0` bare asserts, `0` AST floats).
- **Mutation & Static Audit Gates:**
  - `aletheia mutate compile_point_charges_lean_cert.py --work-root . --add-cwd --max-mutants 0 --timeout 25 --workers 4`: **`152 / 152 = 100.0%` KILLED** (`0` survived, `truncated: false`) on BOTH default mode and `--guards require_ok`.
  - `aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --strict-unseeded`: **`PASS`** (`0` findings across Lean source, `lakefile.toml`, Python sources, JSON artifacts, and ancestor permissions).
- **Pinned Certificate Digests (`point_charges_lean_cert.json`, `0o600`):**
  - `payload_sha256`: `8fe0127d0c2cd5fe69fb0c82234bc99f8feed5b6fff8995b03b9f52326167460`
  - `certificate_sha256`: `e66ba92eeb201efbc95826ff384b485dbccf29970b597158f4e88dcdcacc551a`

| File | SHA-256 |
|---|---|
| `compile_point_charges_lean_cert.py` | `716bec63cf9b5cc6ba95c2d190d5794fa1ba9fa86aacec7fa126cfa9bd42633b` |
| `test_s21h_point_charges_lean_r5.py` | `9df1b36e703fd23bd8d173201476f79af475d7b0df9f6bf6b2b2abc2720e31be` |
| `s21h_witness_pack.json` | `de6859573f75e5978c093f1e64b721625cf658bbba15d977b2a9ea786a721bc8` |
| `PointChargesExactCert.lean` | `d19ed01a71d1d984f2cca093c7fb558ef0f2ea89d777013291d22942c55d46a3` |
| `lakefile.toml` | `ff0109adfc74de0f8ac4893b143656917fccfae0f4c5d9d86c9389e0fc1e0666` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `point_charges_lean_cert.json` | `59af5e20b17ec403d9479f9f50882cef1efd7cb7f72a1057dce826b3a658a780` |
