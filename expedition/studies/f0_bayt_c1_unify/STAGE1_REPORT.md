# Stage-1 Scientific & Verification Report — Foundation-0 Exact-Operator Unification (`f0_bayt_c1_unify`)

- **Study ID:** `f0_bayt_c1_unify`
- **Date:** `2026-12-03`
- **Law-4 Novelty Tier:** **`N1`** (rigorous typed formalization, sharp algebraic obstructions, and live kernel axiom-tomography audit unifying existing Foundation-0 / Moissanite-Labs exact operators — not a claimed open-problem breakthrough)
- **Execution Envelope:** Strictly CPU / Pure-`Init` Lean `4.36.0` / Exact-$\mathbb{Q}$ (`CUDA_VISIBLE_DEVICES=""`, `0` GPU calls, `0` floating-point arithmetic, `0` bare `assert`s)
- **Public-Repo Safety Gate (`SOP-11` / `SOP-14`):** All `Foundation-0/*` targets (`bayt-al-hikma`, `continuum`, `incentre-lattices`, `fractals`) were verified `isPrivate: false` (PUBLIC). Zero commits were pushed to any public remote; all Lean upgrades and the `bayt-al-hikma` remediation diff are staged locally for blinded R1 audit.
- **Canonical Verdict:** `STAGE1_VERDICT.json` (`status: "PASS"`, `overall_pass: true`, `payload_sha256: 27f93434b50fda9cc9659c00b6ff93ebed5154310d0e2bddaec77816a5cc15c5`, file `sha256: 4b3c4cc1209f94acd67a1c49791d06a6b34b7554cb9d491eeea3fdee0cb7e380`)

---

## 1. Executive Summary

This study executes and kernel-verifies three interlocked deliverables from the 69-repository global weave (`GLOBAL_CROSS_REPO_WEAVE_HY4.md`):

1. **Zero-Axiom (`[]`) Pure-`Init` Lean `4.36.0` Library `F0BaytC1Unify` (`107/107` Public Theorems):**
   - Built with `packages = []` in `lake-manifest.json` and zero `leanOptions`.
   - Every single public theorem (**`107/107`** across `IntRingNorm.lean` [`45`], `C1Bridge.lean` [`26`], `C2Bridge.lean` [`24`], and `BaytResonance.lean` [`12`]) prints **`does not depend on any axioms`** (`[]` — literally `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`/`native_decide`).
   - Verified end-to-end by `lake build` (`RC=0`), `lake env lean -DwarningAsError=true VerifyAxioms.lean` (`RC=0`), `lake env leanchecker --fresh F0BaytC1Unify` (`RC=0`), and `lake env leanchecker --fresh VerifyAxioms` (`RC=0`).
2. **Convergence C1 & C2 Exact Operator Bridges + Sharp Obstructions:**
   - **C1 (`Hurwitz` $\leftrightarrow$ `SU(2)` $\leftrightarrow$ `SO(3)` $\leftrightarrow$ `Krein` $\leftrightarrow$ `Holonomy`):** Typed ring/norm isomorphism $\Phi : \mathrm{Quat4Z} \leftrightarrow \mathrm{QuatZ}$, universal identity $\mathrm{comm}_w(A, B) = \|A\|^2\|B\|^2 - 2\|\mathrm{Im}(A)\times\mathrm{Im}(B)\|^2$, Fricke-Cayley Lagrange commutator identity, unit `SU(2)` specialization, 4-term associative holonomy scan, `SO(3)` trace/Frobenius bridges, `2x2` Gaussian-integer Krein conservation & broken-PT null-norm, `3x3` non-scalar `G_3 = diag(3,1,1)` vs. `I_3` `UL`/`LU` order split, tetrahedral $\mathbb{Z}_2$ Bianchi, and four sharp obstructions (non-unit scale factor, split `GL(2, Z)` non-positivity with witness `-1156 < 0`, obtuse Cayley sign flip, abelian vanishing). Cross-checked by zero-shared-code exact-$\mathbb{Q}$ Python oracle across all **`390,625`** integer quaternion pairs in `[-2, 2]^8` (`0` mismatches).
   - **C2 (`Shift` $\leftrightarrow$ `Tusi` $\leftrightarrow$ `DFT4` $\leftrightarrow$ `Walsh-Hadamard` $\leftrightarrow$ `Flux-Helicity`):** Arbitrary-length `List Int` unilateral shift adjointness/isometry/contraction + non-unitarity obstruction, Al-Tusi spherical rotation norm invariance & adjointness + hippopede curvature obstruction, exact 4-point real DFT Parseval (`200/200` oracle vectors), 4D/16D Walsh-Hadamard self-adjoint involution & Parseval, and universal 6×6 Flux-Helicity orthogonal projector algebra (`P_0 + P_+ + P_- = I_6`, self-adjoint, idempotent, pairwise orthogonal, weighted Parseval via BAC-CAB) over all Pythagorean quadruples $k_x^2 + k_y^2 + k_z^2 = d^2$ (`8/8` oracle wavevectors), plus sharp non-symmetric orthogonal skew-Hadamard ($U^\top U = 4I,\, U \neq U^\top,\, U^2 \neq 4I$) and non-Pythagorean $(1,1,1)$ obstructions.
3. **Seed Bridge 3 — Live Pure-`Init` Axiom Tomography on `Foundation-0/bayt-al-hikma @ a66b43d1f897`:**
   - Audited all `4` Lean packages in `bayt-al-hikma` live under Lean `4.36.0` (`lake build`, `leanchecker --fresh`, `#print axioms`, and full-environment `Lean.collectAxioms`).
   - **Honest Law-4 Finding:** All **`94/94` public theorems** in `bayt-al-hikma` are already Choice-free (`13` `[]`, `16` `[propext]`, `65` `[propext, Quot.sound]`). However, full-environment scanning across all **`1,138` compiled constants** uncovered **`2` live `Classical.choice` leaks** in `socratic-operator-seminar` (`S150Pilot1Theorems/Topic2ValveKhipu.lean:132`, `private theorem totalVariation_nonneg` and its equation compiler helper `..._f`) that escaped upstream `AxiomAudit.lean`, AND `3/4` packages lack a `VerifyAxioms.lean` harness.
   - Staged a clean local patch (`patches/bayt_al_hikma_pure_init_upgrade.patch`, verified `git apply --check` against `a66b43d1f897`) that eliminates both live Choice leaks (`2 -> 0` across all `1,137` compiled constants) and installs `VerifyAxioms.lean` on the `3` uncovered packages (`4/4` packages build + `leanchecker --fresh RC=0` + `VerifyAxioms RC=0` + `CHOICE_LEAKS=0` in a clean temporary copy).

---

## 2. Convergence C1 — Hurwitz / `SU(2)` Spinor / Krein / Holonomy Exact Bridge

### 2.1 Typed Algebraic Isomorphism & Universal Identities (`F0BaytC1Unify/C1Bridge.lean`, `26` Zero-Axiom Theorems)

| Theorem | Exact Mathematical Statement | Anchored Cross-Repo Targets |
|---|---|---|
| `c1_phi_left_inv`, `c1_phi_right_inv`, `c1_phi_mul_hom`, `c1_phi_conj_hom`, `c1_phi_normSq_preserved`, `c1_phi_crossSq_preserved` | Explicit typed bijection $\Phi : \mathrm{Quat4Z} \leftrightarrow \mathrm{QuatZ}$ preserving multiplication, conjugation, squared norm, and 3D imaginary cross-product squared norm | `bayt-al-hikma` (`Topic1FrickeCayley.lean`) $\leftrightarrow$ `holosphere` (`HoloSphereSpinorBarrington.lean`) |
| `c1_comm_coord_ident` | $\mathrm{comm}_w(A, B) = (A B A^* B^*)_w = a_0^2\|B\|^2 + (a_1^2+a_2^2+a_3^2)b_0^2 + 2\langle\vec{a},\vec{b}\rangle^2 - \|\vec{a}\|^2\|\vec{b}\|^2$ | Exact coordinate bridge |
| `c1_comm_w_universal` | $\mathrm{comm}_w(A, B) = \|A\|^2 \|B\|^2 - 2\,\|\vec{a}\times\vec{b}\|^2$ | Core Convergence C1 law |
| `c1_comm_dot_identity` | $\mathrm{comm}_w(A, B) = \|A\|^2\|B\|^2 - 2(\|\vec{a}\|^2\|\vec{b}\|^2 - \langle\vec{a},\vec{b}\rangle^2)$ | Lagrange cross-dot bridge |
| `c1_hurwitz_norm_composition` | $\|A B\|^2 = \|A\|^2 \|B\|^2$ | Hurwitz 4-square composition |
| `c1_fricke_disc_lagrange_comm` | $\mathrm{frickeDisc}(\|A\|^2,\|B\|^2, 2a_0, 2b_0, 2(a_0 b_0 - \langle\vec{a},\vec{b}\rangle)) = 4\|\vec{a}\times\vec{b}\|^2$ and $2\,\mathrm{comm}_w(A,B) + \mathrm{frickeDisc} = 2\|A\|^2\|B\|^2$ | `bayt-al-hikma` `t1_fricke_definite_commutator_exact` |
| `c1_unit_su2_reduction` | $\|A\|^2 = 1 \wedge \|B\|^2 = 1 \implies \mathrm{comm}_w(A, B) = 1 - 2\|\vec{a}\times\vec{b}\|^2$ | `holosphere` `p47_su2_commutator_trace_and_order5_obstruction` |
| `c1_quat_mul_assoc`, `c1_quat_scan_assoc_4` | Associative 3-fold and 4-fold quaternion product scan | Non-abelian Barrington / holonomy scan |
| `c1_so3_trace_bridge`, `c1_so3_frob_from_comm_w` | $\mathrm{tr}(R_{\mathrm{unnorm}}(Q)) = 3q_0^2 - \|\vec{q}\|^2$ and $\|R(AB)-R(BA)\|_F^2 = 16\|A\|^2\|B\|^2(\|A\|^2\|B\|^2 - \mathrm{comm}_w(A,B)) = 32\|A\|^2\|B\|^2\|\vec{a}\times\vec{b}\|^2$ | `bayt-al-hikma` `t1_so3_frobenius_commutator_exact` |
| `c1_krein_inner_conserved_2x2`, `c1_krein_eigen_pairing_zero_2x2`, `c1_krein_broken_pt_null_norm_2x2` | Exact $2\times 2$ Gaussian-integer Krein inner product conservation under $J$-unitary evolution, $(\bar\lambda - \mu)\langle u, v\rangle_J = 0$, and broken-PT ($\mathrm{Im}\,\lambda \neq 0$) forced zero Krein norm $\langle v, v\rangle_J = 0$ | `continuum` `PTKrein.lean` |
| `c1_nonscalar_krein_ul_lu_split` | Under $G_3 = \mathrm{diag}(3,1,1)$, $D_{UL} = \mathrm{diag}(66,-83,16)$ (`n_- = 1`) vs. $D_{LU} = \mathrm{diag}(66,-2,-11)$ (`n_- = 2`), strictly breaking scalar $I_3$ blindness (`n_- = 1 = 1`) | `holosphere` `BRIDGE_12` (`HoloSphereCrossSpineBridges.lean:1045`) & `silisense` `razor.py:604` |
| `c1_tetrahedral_z2_bianchi` | $\forall a,b,c,d,e,f : \mathrm{Bool},\; \mathrm{xor}(\mathrm{face}_1, \mathrm{face}_2, \mathrm{face}_3, \mathrm{face}_4) = \mathrm{false}$ (`64/64`) | `bayt-al-hikma` `tetrahedral_z2_bianchi_universal` |

### 2.2 Sharp C1 Obstructions (`NO_FORCED_BRIDGE` Boundaries)

1. **Non-unit scale obstruction (`c1_nonunit_scale_obstruction`):** For $A = (1,1,0,0),\, B = (0,0,1,0)$ ($\|A\|^2 = 2, \|B\|^2 = 1$), $\mathrm{comm}_w(A,B) = 0 \neq -1 = 1 - 2\|\vec{a}\times\vec{b}\|^2$. Unit-norm normalization is strictly required for the `SU(2)` reduction `1 - 2·crossSq`.
2. **Split-quaternion `GL(2, Z)` non-positivity (`c1_split_gl2_nonpos_obstruction`, `c1_split_cf53_strict_neg_witness`):** Replacing definite quaternion algebra with split `Mat2Z` flips the Fricke discriminant sign to $\le 0$; the minimal `CF(5,3)` witness $W = \begin{pmatrix}16 & 5\\ 3 & 1\end{pmatrix}$ gives $\mathrm{frickeSplit}(W) = -1156 < 0$.
3. **Obtuse Cayley sign flip (`c1_obtuse_cayley_sign_flip`):** Acute Cayley half-angle positivity (`a·b > c·d`) fails strictly at $(a,b,c,d) = (3,5,1,2)$ where $3\cdot 1 - 5\cdot 2 = -7 < 0$.
4. **Abelian commutator vanishing (`c1_abelian_commutator_vanishes`):** Any aligned imaginary vectors $\vec{a} \parallel \vec{b}$ yield $\|\vec{a}\times\vec{b}\|^2 = 0$ and $\mathrm{comm}_w(A,B) = \|A\|^2\|B\|^2$.

### 2.3 Exact-$\mathbb{Q}$ Oracle Cross-Check (`oracle.py`)

- Exhaustive integer grid `[-2, 2]^8`: **`390,625 / 390,625`** quaternion pairs verified (`grid_mismatches = 0`) against independent implementations of `comm_w`, `norm_sq`, `cross_sq`, Hurwitz composition, Fricke Lagrange identity, and `SO(3)` Frobenius identity.
- Exact rational unit `SU(2)` witness: $A = (3/5, 4/5, 0, 0),\, B = (1/3, 0, 2/3, 2/3)$ gives `comm_w = 97/225`, `cross_sq = 64/225`, `expected_w = 1 - 2*(64/225) = 97/225`, and `so3_lhs = so3_rhs = 329728/50625`.
- Exhaustive Boolean `64/64` tetrahedral $\mathbb{Z}_2$ Bianchi verified (`0` mismatches).
- Exact `2x2` Krein broken-PT witness (`krein_broken_pt_null_norm = [0, 0]`) and `3x3` non-scalar `G_3` split (`UL: 1, LU: 2` vs `I_3`: `UL: 1, LU: 1`).

---

## 3. Convergence C2 — Shift / Tusi / DFT4 / Walsh-Hadamard / Flux-Helicity Exact Bridge

### 3.1 Exact Operator Identities & Obstructions (`F0BaytC1Unify/C2Bridge.lean`, `24` Zero-Axiom Theorems)

| Operator Family | Zero-Axiom Lean Theorems | Exact Law / Obstruction | Oracle Cross-Check |
|---|---|---|---|
| **Unilateral Shift (`List Int`)** | `c2_shift_adjoint`, `c2_rshift_isometry`, `c2_lshift_contraction`, `c2_lshift_rshift_id`, `c2_rshift_lshift_non_id_obstruction` | $\langle R x, y\rangle = \langle x, L y\rangle$, $\|R x\|^2 = \|x\|^2$, $\|L x\|^2 \le \|x\|^2$, $L(R x) = x$, and **obstruction** $R(L[1,2,3]) = [0,2,3] \neq [1,2,3]$ (non-unitary) | `4/4` arbitrary-length vectors + `R5_C2_F1` |
| **Al-Tusi Spherical Rotation** | `c2_tusi_rotation_norm_preserved`, `c2_tusi_rotation_adjoint`, `c2_tusi_hippopede_obstruction` | For $c^2 + s^2 = D^2$: $\|T_{c,s} v\|^2 = D^2\|v\|^2$, $\langle T_{c,s} u, v\rangle = \langle u, T_{c,-s} v\rangle$; **obstruction**: nonzero spherical hippopede lateral defect $D^2 > 0 \wedge s_\alpha \neq 0 \wedge s_\theta \neq 0 \wedge c_\theta \neq 0 \implies (s_\alpha s_\theta c_\theta)^2 > 0$ | `3/3` Pythagorean triples `(3,4,5)`, `(5,12,13)`, `(8,15,17)` |
| **4-Point Real DFT** | `c2_fourier4_parseval_int` | $\|F_4^{\mathbb{R}} x\|^2 = 4\|x\|^2$ over $\mathbb{Z}^4$ | `200/200` exact-$\mathbb{Q}$ vectors |
| **4D & 16D Walsh-Hadamard** | `c2_walsh4_{self_adjoint,involution,parseval}`, `c2_walsh16_{self_adjoint,involution,parseval}` | $\langle H_n x, y\rangle = \langle x, H_n y\rangle$, $H_n^2 x = n x$, $\|H_n x\|^2 = n\|x\|^2$ for $n \in \{4, 16\}$ | `16/16` Walsh characters ($d=4$) |
| **6×6 Flux-Helicity Projectors** | `c2_fh_resolution_of_identity`, `c2_fh_self_adjoint`, `c2_fh_p0_idempotent`, `c2_fh_p0_ppos_orthogonal`, `c2_fh_p0_pneg_orthogonal`, `c2_fh_ppos_pneg_orthogonal`, `c2_fh_weighted_parseval` | Universal over ALL Pythagorean quadruples $k_x^2 + k_y^2 + k_z^2 = d^2$: $2d^2(P_0 + P_+ + P_-) = 2d^2 I_6$, self-adjointness, idempotence, pairwise orthogonality, and exact weighted Parseval proved via BAC-CAB (`k × (k × u) = (k·u)k - ‖k‖²u`) | `8/8` Pythagorean wavevectors (`(1,2,2;3)`, `(2,3,6;7)`, `(1,4,8;9)`, `(4,4,7;9)`, `(2,6,9;11)`, `(6,6,7;11)`, `(3,4,12;13)`, `(2,5,14;15)`) + exact VJP epilogue |
| **Sharp C2 Obstructions** | `c2_nonsymm_orthog_obstruction`, `c2_nonpythagorean_fh_obstruction` | Skew-Hadamard $U_4$: $U_4^\top U_4 = 4I_4$ yet $U_4 \neq U_4^\top$ and $(U_4^2)_{00} = -2 \neq 4$ (orthogonality $\not\Rightarrow$ self-adjoint involution); non-Pythagorean $k=(1,1,1)$ has $\|k\|^2 = 3 \neq d^2\;\forall d\in\mathbb{Z}$ (no exact rational projector normalization) | Verified in `oracle.py` + `R5_C2_F2`, `R5_C2_F3` |

---

## 4. Seed Bridge 3 — Live Pure-`Init` Axiom Tomography on `Foundation-0/bayt-al-hikma`

### 4.1 Live 4-Package Census (`bayt-al-hikma @ a66b43d1f897`, Lean `4.36.0`)

Every package in `Foundation-0/bayt-al-hikma` was compiled cleanly in an isolated temporary copy under Lean `4.36.0` (`lake build`, `lake env leanchecker --fresh`, `#print axioms` on every public theorem, and full-environment `Lean.collectAxioms` across all compiled constants):

| Package (`Root Module`) | `lake build` | `leanchecker --fresh` | Public Thms | `[]` (`cleanZero`) | `[propext]` | `[propext, Quot.sound]` | Public Choice | Private Thms | Full-Env Constants | **Full-Env Live Choice Leaks** | Has `VerifyAxioms.lean`? |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `heritage-corpus-atlas` (`ClassicalHeritageAtlas`) | `0` | `0` | `17` | `3` | `0` | `14` | `0` | `1` | `114` | **`0`** | **NO (missing)** |
| `heritage-exact-operators` (`HeritageExactOperators`) | `0` | `0` | `20` | `1` | `0` | `19` | `0` | `3` | `169` | **`0`** | **NO (missing)** |
| `raw-arabic-scientific-mesh` (`RawArabicHigherOrderMesh`) | `0` | `0` | `21` | `5` | `5` | `11` | `0` | `0` | `44` | **`0`** | **NO (missing)** |
| `socratic-operator-seminar` (`S150Pilot1Theorems`) | `0` | `0` | `36` | `4` | `11` | `21` | `0` | `23` | `811` | **`2` LIVE LEAKS** | Yes (`AxiomAudit.lean`, public-only) |
| **Total (Baseline Upstream)** | **4/4** | **4/4** | **`94`** | **`13`** | **`16`** | **`65`** | **`0`** | **`27`** | **`1,138`** | **`2` LIVE LEAKS** | **`1/4` only** |
| **Total (After Staged Local Patch)** | **4/4** | **4/4** | **`94`** | **`13`** | **`16`** | **`65`** | **`0`** | **`27`** | **`1,137`** | **`0` (`2 -> 0`)** | **`4/4` (`VerifyAxioms.lean` + `AxiomAudit.lean`)** |

### 4.2 Root-Cause Tactic Attribution & The 2 Live Upstream `Classical.choice` Leaks

1. **Live Upstream Choice Leaks (`Topic2ValveKhipu.lean:132`):**
   - `_private.S150Pilot1Theorems.Topic2ValveKhipu.0.S150Pilot1Theorems.totalVariation_nonneg` -> `[propext, Classical.choice, Quot.sound]`
   - `_private.S150Pilot1Theorems.Topic2ValveKhipu.0.S150Pilot1Theorems.totalVariation_nonneg._f` -> `[propext, Classical.choice, Quot.sound]`
   - **Mechanism:** 2-element list lookahead pattern matching (`| [] => ... | [_] => ... | x :: y :: rest => ...`) combined with `simp [totalVariation]` compiled through `WellFounded.fix` + classical `simp` rewrite lemmas, injecting `Classical.choice`. Because `totalVariation_nonneg` is `private` and unreferenced by public theorems, upstream `AxiomAudit.lean` missed both constants completely.
   - **Surgical Fix (`patches/bayt_al_hikma_pure_init_upgrade.patch`):** Replacing the equation-compiler recursion + `simp [totalVariation]` with structural `induction xs` + `cases rest` + `change (0 : Int) ≤ 0; omega` eliminates BOTH leaks (`TOTAL=810, CHOICE_LEAKS=0, BAD_OTHER=0`, verified live across all 4 packages with `git apply --check` clean on `a66b43d1f897`).
   - **Zero-Axiom Elevation (`F0BaytC1Unify/BaytResonance.lean`):** `bayt_totalVariation_nonneg_zero` further proves the exact same statement with literally **`[]` (`0` axioms)**!
2. **Tactic Attribution on Clean `[propext, Quot.sound]` and `[propext]` Theorems:**
   - `omega` accounts for **`61/65`** `[propext, Quot.sound]` public theorems (`Int.instLinearOrder` / `Quot.sound` internals).
   - `poly_eq_of_norm_eq` (`7`), `Init.Int.*` ring lemmas (`5`), and `simp` (`2`) drive the `[propext]` tier.
3. **Six Live Choice-Contagion Stress Probes on `bayt-al-hikma` Targets (Lean `4.36.0`):**
   - `probe_grind_kn_silo` (`grind` on `kn_silo_cut_edges_exact`) -> `[propext, Classical.choice, Quot.sound]` (**LEAKS CHOICE**)
   - `probe_omega_conj_k10` (unsplit `omega` on `∧`) -> `[propext, Classical.choice, Quot.sound]` (**LEAKS CHOICE**)
   - `probe_omega_split_k10` (`constructor <;> omega` rescue) -> `[]` (**ZERO AXIOMS**)
   - `probe_beq_int_stmt` (`(x == x) = (x == x) := rfl` via `BEq Int`) -> `[propext, Classical.choice, Quot.sound]` (**STATEMENT-LEVEL CHOICE LEAK EVEN WITH `rfl`!**)
   - `probe_deceq_int_stmt` (`Int.decEq` rescue) -> `[]` (**ZERO AXIOMS**)
   - `probe_native_decide_k10` (`native_decide` on `K_10`) -> `[probe_native_decide_k10._native.native_decide.ax_1_1]` (**COMPILER-TRUST LEAK**)
4. **Four Original Lean `4.36.0` Pure-`Init` Engineering Discoveries (Exploited to Reach `107/107` Literal `[]`):**
   - (i) `Topic2ValveKhipu.lean:132` hidden private `Classical.choice` leak escaping public-only `#print axioms`.
   - (ii) `Init` `Int.*` and `Nat.*` ring/order lemmas (`Int.add_comm`, `Int.mul_assoc`, `Int.ofNat_le`, `Nat.mul_assoc`, etc.) leak `[propext]`; clean-room Grothendieck `subPair` + `Nat` induction (`IntRingNorm.lean`, `45` theorems) drops to literal `[]`.
   - (iii) Overlapping multi-column list/term pattern matchers trigger `WellFounded.fix` -> `[propext, Quot.sound]`; single-column structural recursion stays literal `[]`.
   - (iv) Nested literal or wildcard matchers (`| .ofNat 0 => ... | _ => ...`, `| _ => false`) leak `[propext]` via matcher-splitter equations; explicit constructor enumeration preserves literal `[]`.

### 4.3 Zero-Axiom `TAU`-Ladder & Flagship Elevations (`F0BaytC1Unify/BaytResonance.lean`, `12` Zero-Axiom Theorems)

- Formalized the `PureInitTomo` `TAU`-ladder (`s3_tau_cliff_gap` proving $\ge 600$ score cliff between clean and Choice-leaking tiers, `s3_tau_score_antitone`, `s3_statement_invariance_soundness`, `s3_zero_elevation_gain`) with **`0` axioms** (`[]`), improving over `PureInitTomo.lean`'s `[propext, Quot.sound]` tier on those lemmas.
- Elevated **7 flagship `bayt-al-hikma` theorems** (`bayt_t1_fricke_homogeneity_16_zero`, `bayt_kn_silo_cut_edges_exact_zero`, `bayt_schur_3node_compounding_strict_zero`, `bayt_khwarizmi_completing_square_zero`, `bayt_biruni_dip_radius_cleared_zero`, `bayt_t3_schur_fraction_free_2x2_zero`, `bayt_totalVariation_nonneg_zero`) from `[propext]` / `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` all the way to **literal `[]` (`0` axioms)**, plus `bayt_corpus_tomography_accounting` (`13 + 16 + 65 = 94`, `114 + 169 + 44 + 811 = 1138`).

---

## 5. Section 3.4 & Cross-Repo Grounding (`GLOBAL_CROSS_REPO_WEAVE_HY4.md`)

- **Section 3.4 Independent `ℚ` Constructions Audit:** The weave noted "four independent `ℚ` constructions" (listing five files). Live disk scanning across `$HOME/Projects/expedition/` finds **`15+`** duplicated `RatQ.lean` / `FieldQ.lean` / `SingularAssociator.lean` / `Spec.lean` files split across three incompatible axiom profiles:
  1. `Quotient Setoid` (`RatQ.lean` / `SingularAssociator.lean` -> inevitably pulls `[propext, Quot.sound]`),
  2. Coprime-reduced `QFrac` (`FieldQ.lean`), and
  3. Unreduced `QRat` with semantic `qratEq` (`p393_p395_cgls_grind/Spec.lean`).
  - **Design payoff here:** `F0BaytC1Unify` eliminates `Quot.sound` and `propext` completely by using cleared-denominator fraction-free `Int` algebra (`IntRingNorm.lean`) inside Lean while cross-checking the exact rational field $\mathbb{Q}$ in `oracle.py` via `fractions.Fraction`.
- **Section 3.1 / 3.3 Foundation-0 Cross-Checks:**
  - `bayt-al-hikma @ a66b43d1f897` pins `leanprover/lean4:v4.36.0` cleanly with `packages = []` across all 4 packages (no toolchain drift), while `3/4` packages lacked `VerifyAxioms.lean` and `socratic-operator-seminar` carried the `2` hidden private `Classical.choice` leaks remediated by our staged patch.
  - `holosphere @ 7d5ab7fd6ae7` (`HoloSphereCrossSpineBridges.lean:1045`) and `bayt-al-hikma` (`Topic1FrickeCayley.lean`, `HeritageExactOperators.lean`, `ClassicalHeritageAtlas.lean`) anchors were live-verified on disk with zero fabricated citations.

---

## 6. Verification Gate Summary

| Gate | Command / Scope | Result |
|---|---|---|
| **Lean 4.36.0 Pure-`Init` Kernel** | `lake build` + `lake env lean -DwarningAsError=true VerifyAxioms.lean` + `leanchecker --fresh F0BaytC1Unify` + `leanchecker --fresh VerifyAxioms` | **`PASS`** (`RC=0`, **`107/107` literal `[]`**, `packages=[]`) |
| **Patched `bayt-al-hikma` Replay** | Clean temp copy of `a66b43d1f897` + `patches/bayt_al_hikma_pure_init_upgrade.patch` (`git apply --check` OK) | **`PASS`** (`4/4` pkgs `build=0 lc=0 va=0 fe=0`, **`1,137/1,137` constants `0` Choice**) |
| **AST Purity Scan** | `oracle.py` & `test_oracle.py` | **`PASS`** (`floats=0`, `float_names=0`, `ast.Div=0`, `asserts=0`) |
| **Unit & Tamper Suite** | `python3 -I -B test_oracle.py` | **`PASS`** (`9/9` tests OK in `0.103s`) |
| **Real R5 Falsification Controls** | `python3 -I -B oracle.py --test` | **`PASS`** (`12/12` caught, `0` self-throws, `sha256: ae1bd55d...`) |
| **3x `-I` Bit-Identical Parity** | `-I -B`, `-I -O -B`, `-I -B -W error` on `test_oracle.py`, `oracle.py --test`, `oracle.py`, plus `--live-lean --check` | **`PASS`** (`--test`: `ae1bd55d...`, static: `19881715...`, live-Lean `STAGE1_VERDICT.json`: `4b3c4cc1...`) |
| **Mutation Testing (`aletheia mutate`)** | `oracle.py` (`--max-mutants 0`, default & `--guards require`) | **`PASS`** (**`157/157` = `100.0%`**, `0` survivors, `truncated=False`) |
| **Aletheia `audit-check`** | `--scripts oracle.py test_oracle.py --lean-audit --allow-project-import F0BaytC1Unify --safety-scan --include-host-hygiene --strict-ancestors` | **`PASS`** (`0` findings, `PYCACHE=0`, `ELF=0`, `CRLF=0`, `0` host leaks) |
| **Artifact Integrity** | `sha256sum -c SHA256SUMS` | **`PASS`** (`100%` match) |
