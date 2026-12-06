Context grounded: I read `scratch/BRIEF_OMNI_ROLLER_OPERATORS.md` and `studies/omni-roller-operators-v1/PREREGISTRATION.md` (the Lean file is not yet written; audit is against the locked prereg formulas). No files touched. Peer review follows.

# SOP-11 Peer Audit — `EXP-OMNI-ROLLER-OPERATORS-V1`

## Task 1 — Core construction audit

### 1.1 Mecanum: all identities CONFIRMED, two caveats
- `M Mᵀ = 4·I₃` (rows pairwise orthogonal, norm² 4) ⇒ `J J⁺ = (1/4)M Mᵀ = I₃`. All 4 Moore–Penrose equations follow: `JJ⁺J=J`, `J⁺JJ⁺=J⁺` trivially; `JJ⁺=I₃` symmetric; `J⁺J = MᵀM/4` symmetric. Also `J⁺ = Jᵀ(JJᵀ)⁻¹ = (Mᵀ/4)·4I = Mᵀ` ✓ (true pseudoinverse, not just a right inverse).
- `M n0 = 0` ✓, `(Mᵀv)·n0 = vᵀ(M n0) = 0` ⇒ `‖J⁺v + αn0‖² = ‖J⁺v‖² + 4α²`, and `‖J⁺v‖² = vᵀMMᵀv = 4(v_x²+v_y²+w̃²)` ✓.
- `MᵀM = [[3,1,1,−1],[1,3,−1,1],[1,−1,3,1],[−1,1,1,3]]`; `MᵀM + n0n0ᵀ = 4I₄` ✓; idempotence via `(MᵀM)² = Mᵀ(MMᵀ)M = 4MᵀM` ✓; `P_row P_ker = 0` via `M n0 = 0` ✓.
- **PC-WSC isomorphism holds exactly**: `U_row = Mᵀ/2` has `UᵀU = MMᵀ/4 = I₃`, so `P_b = UUᵀ = P_row`, `P_null = I−P_b = P_ker`, all entries in `(1/4)ℤ`. ⚠ **Caveat A**: the identity `P_b = U_bU_bᵀ` requires the PC-WSC basis to be *orthonormal*; if `U_b` is merely full-column-rank, `P_b = U_b(U_bᵀU_b)⁻¹U_bᵀ` and the claimed literal isomorphism fails. State orthonormality as a hypothesis in the Lean theorem. ⚠ **Caveat B**: Pythagoras holds in the *scaled* twist `(v_x,v_y,w̃=Lω)`; with raw `ω` the energy is `4(v_x²+v_y²+L²ω²)` and `Mᵀ` is no longer the minimum-norm inverse. Lock `w̃` everywhere.
- Honesty note: `αn0` in Mecanum spins passive rollers; `4α²` is actuator effort, not literal ground slip. Label it "parasitic actuation energy" to keep Law-5 clean.

### 1.2 3-omni: CONFIRMED, exact inverse and energy
- `A = [[0,2,2],[−s,−1,2],[s,−1,2]]`, `det A = 8s + 4s = 12s` ✓ (sign **+**).
- Float-free forward map: `w = (w1+w2+w3)/6`, `v_y = (2w1−w2−w3)/6`, `v_x = (w3−w2)/(2s)`; in `ℤ[s]/(s²−3)`, `1/s = s/3`, so `v_x = s(w3−w2)/6` — closed exact ring arithmetic ✓.
- Energy: columns of `A` are pairwise orthogonal, `AᵀA = diag(2s², 6, 12)` ⇒ `w1²+w2²+w3² = 2s²v_x² + 6v_y² + 12w²`; at `s²=3`: `6(v_x²+v_y²+2w²)` ✓ (no cross terms).
- Notes: (i) `s²=3` is exactly the translation-isotropy condition `2s²=6`; full isotropy incl. yaw would need arm `L=√2` (here yaw weight 12 vs 6, condition `√2`) — don't claim full isotropy. (ii) `A` is square: **no nullspace** for 3-omni; the R2 redundancy theorem is vacuous there — keep it 4-wheel only. (iii) `s=0` obstruction is division-free: rows 2 and 3 become identical, so any target with `w2≠w3` is unreachable — use this as the constructive witness, not `det=0` alone.

### 1.3 Preload vs Kamm: **prereg criterion is WRONG in both directions** (highest-value finding)
Key reduction: with `σ=(+,−,−,+)`, `u_i = u*_i + σ_iα = σ_i(α − c_i)` where `c_i = −σ_i u*_i = (−u1*, u2*, u3*, −u4*)`. Since `|σ_i|=1`:
**|u_i(α)| = |α − c_i|** — the whole problem is 1-D point placement.
- Kamm (1-D): `max_i|α−c_i| ≤ F` ⇔ `α ∈ [Mx−F, m+F]`, `m = min c_i`, `Mx = max c_i`; nonempty iff `Mx−m ≤ 2F`. Prereg's `α_max = m+F` ✓, but it **omits `α_min = Mx−F`**.
- Deadzone-free: `min_i|α−c_i| > b`. Feasible set = `[Mx−F, m+F] \ ⋃_i [c_i−b, c_i+b]` — **a union of up to 5 intervals, not one interval**. Exact general answer; "closed-form `[α_min,α_max]`" is only valid when the removed intervals don't disconnect the window.
- Diagonal witness `u*=(0,2,0,2)`, `c=(0,2,0,2)`: window `[2−F, F]`; with `F=3, b=1/4` the feasible set is `[−1,−1/4) ∪ (1/4,7/4) ∪ (9/4,3]` — **three components**. Prereg's `(b, 2−b)` misses the negative and outer (`α>2+b`) branches.
- **Falsification pair for the prereg rule "`α_max < b` ⇒ infeasible"** (both exact-ℚ, both realizable `u* = Mᵀv`):
  - `v=(11/4,0,0)`, `b=1/2`, `F=3`: prereg declares empty window (`α_max=1/4 < b`), yet `α=0` gives all `|u_i|=11/4 > b` — **feasible, no preload needed**. The rule conflates "preload needed" with "preload feasible".
  - `v=(1/2,1/2,0)` ⇒ `u*=(0,1/2,0,1/2)`, `b=3/4`, `F=1`: `α_max=1 > b` (prereg: feasible), but window `[0,1]` and `max_α min(|α|,|α−1|) = 1/2 < b` — **infeasible**. Correct criterion for the symmetric family `u*=(0,U,0,U)`: feasible iff `b < U/2 ≤ F`.
- **Forced-negative witness**: `v=(−1,−1,0)` ⇒ `u*=(0,−2,0,−2)`, `c=(0,−2,0,−2)`, `F=1`, `b=1/4`: window `[−1,−1]`, unique `α=−1` (`u=(−1,−1,1,−1)`, all on Kamm boundary); every `α>0` saturates wheels 2,4 (`|−2−α|>1`). Naive positive-only preload fails catastrophically here.
- Design rule: minimax-optimal `α* = (m+Mx)/2` achieves `max_i|u_i| = (Mx−m)/2` (half the spread) — provable via `|α−c_i|+|α−c_j| ≥ |c_i−c_j|`.
- 2-D Kamm: with lateral `f_i`, ceilings are heterogeneous `F_i² = F²−f_i²`; use the squared form `(α−c_i)² + f_i² ≤ F²` directly (exact over ℚ), never a scalar `F_max` shortcut. Boundary semantics: deadzone exclusion is **open** (`>b`), Kamm is **closed** (`≤F`) — keep endpoint bookkeeping explicit in tests.

### 1.4 Hex bed: CONFIRMED, three precision notes
- `d² = (2Δq+Δr)² + 3Δr² = 4(Δq²+ΔqΔr+Δr²)` ✓ (nearest neighbors all 4). Rosette `I = 6·4 = 24` ✓ in scaled units (unit spacing ⇒ `I=6`; state the scale).
- Zero radial stretch ✓ by skew-symmetry of `J90`, exact over `ℤ[√3]`. ⚠ Radial-only checks are blind to `ω → −ω`; add the tangential identity `(v_c−v_c')·J90(x_c−x_c') = ω·d²` and check ≥3 independent pair directions (symmetric gradient has 3 DOF; one axis of pairs misses shear).
- ⚠ Torque identity `Σ x_rel × v_c = ωI` requires `x̄_P =` **discrete cell centroid**; an offset payload center leaves `Σ x_rel ≠ 0` and leaks translation into torque. Also: absolute velocities live in `ℤ + √3ℤ` mixed; only **relative** quantities (`Δv`, scrub, `d²`) are pure integers (`‖Δv‖² = 4ω²(Δq²+ΔqΔr+Δr²)`). Assert integrality only on relatives.
- Overlap bound ✓ (Apollonius). Division-free Lean form: `2‖w−v1‖² + 2‖w−v2‖² = ‖2w−v1−v2‖² + ‖v1−v2‖²`. For `K>2` sharing a cell, the sharp bound is the variance identity `Σ_k‖w−v_k‖² = K‖w−v̄‖² + Σ_k‖v_k−v̄‖²` — the pairwise `½‖v1−v2‖²` is only the `K=2` case.

## Task 2 — Eight sharp pure-`Init` `[]` theorems (all ℤ / `ZExpr`-normalizable)

1. **`mecanum_gram_MP`**: `M Mᵀ = 4I₃` ⇒ all four Moore–Penrose equations for `(M/4, Mᵀ)`, stated denominator-clear: `M Mᵀ M = 4M`, `Mᵀ M Mᵀ = 4Mᵀ`, plus symmetry. One Gram identity generates the whole MP algebra.
2. **`min_slip_iff`**: `∀ v:ℤ³, α:ℤ, ‖Mᵀv + αn0‖² = 4‖v‖² + 4α²`, with equality iff `α=0` via a sum-of-squares-zero lemma over `Int` (needs `Int` order lemmas, no choice).
3. **`int_parseval`**: `∀ u:ℤ⁴, 4‖u‖² = ‖Mu‖² + (n0·u)²` — exact integer Parseval for the 3+1 row/kernel split (sharper than entrywise projector checks; implies `P_row+P_ker=I` energetically).
4. **`omni3_ring`**: over pairs `(a,b) ↦ a+b·s`, `s²=3`: `det = 12s`, `6s·(fwd∘inv) = 6s·I` as normalized polynomial identities, `AᵀA = diag(2s²,6,12)`; plus division-free collinear witness `s=0 ⇒ ∀u, w2(u)=w3(u)`.
5. **`preload_distance`**: `|u*_i + σ_iα| = |α − c_i|` for `σ_i²=1`; and minimax bound `2·max_i|α−c_i| ≥ max c − min c` with equality at the midpoint (integer triangle inequality, no division).
6. **`kamm_helly_1d`**: heterogeneous ceilings: `∃α, ∀i, |α−c_i| ≤ F_i` ⇔ `∀i,j, c_i−c_j ≤ F_i+F_j`, witnessed constructively by `α₀ = max_i(c_i−F_i)`; corollary: squared 2-D margin monotonicity `f² ≤ g² ⇒ F²−g² ≤ F²−f²`.
7. **`eisenstein_norm_mult`**: `(q1²+q1r1+r1²)(q2²+q2r2+r2²) = Q²+QR+R²` with `Q=q1q2−r1r2`, `R=q1r2+q2r1−r1r2` (hex-lattice Brahmagupta identity), plus 60°-rotation isometry `N(−r, q+r) = N(q,r)` — explains rosette `I=24` by orbit symmetry.
8. **`cayley_homogeneous`**: `x·v=0 ∧ ‖x‖²=‖v‖² ⇒ ‖(1−t²)x + 2t·v‖² = (1+t²)²‖x‖²` over `ℤ^d` — the exact denominator-clear sphere-preservation behind the SiliSphere retraction (avoids needing rational unit vectors).

⚠ Toolkit warning: `propext`, `Quot.sound`, `Classical.choice` are core axioms; `simp`/`omega`-style automation can silently pull them in. Mirror the proof fragments already achieving literal `[]` in `F1HypercarOperators.lean` (reflective `ZExpr` + explicit `Int` lemmas + `decide`), and gate every theorem with live `#print axioms`.

## Task 3 — Four weak spots & hardening

1. **R1 path-class scope + float quarantine**. `L_lb²=4Rδ` is a bound for the *2-arc family*, not a universal bounded-curvature optimum (Reeds–Shepp with reversals changes constants); the commutator constant in "shift ≤ κε²" must be verified against exact integration, and the admissible path class (reversals allowed? curvature-only?) stated in the prereg. **Internal tension**: KG-OR-2/3/4 demand `1e-6`/`1e-12`/RMSE float metrics while KG-OR-6 demands a zero-float AST closed world — resolve via an explicit allowlisted numerics module or rational (ℚ-Taylor/RK) integration, and keep the `Θ(ε⁻¹)` claim on the exact-ℚ side.
2. **R3 scalar Kamm ceiling under lateral load**. Hardening: (a) implement feasibility as `∃α ∈ [Mx−F, m+F], min_i|α−c_i| > b` (interval-union, §1.3), never `α_max < b`; (b) add the two falsification witnesses of §1.3 as R5 controls (rule says infeasible-but-feasible and feasible-but-infeasible); (c) add the forced-negative witness `v=(−1,−1,0), F=1`; (d) add lateral control `f_perp=(0,F/2,0,F/2)` where the scalar formula admits an `α` that violates `u²+f² ≤ F²`; (e) test the outer branch `α>2+b` and `b≥1` (inner window empty, outer alive).
3. **R4 Euler drift vs exact SE(2)**. Explicit Euler inflates radius² by `(1+h²ω²)` per step (`≈e^{Nh²ω²}` cumulative) — pairwise stretch checks on *integrated* positions will fail or, worse, pass only because they're checked on commanded fields. Hardening: assert zero stretch on the field each step (exact ℚ), and integrate rotation with the **rational Cayley update** `x' = ((1−t²)x + 2t·J90 x)/(1+t²)`, `t=hω/2` — exactly norm-preserving over ℚ by `(1−t²)²+4t²=(1+t²)²` (theorem 8), zero drift for all N. Add a cell-handoff witness: when a payload's footprint changes cells mid-sort, recompute the discrete centroid or the torque identity leaks (§1.4).
4. **R5 matched-null fairness**. Energy-matching alone is insufficient: a shuffle preserving `Σ‖v_c‖²` can inject nonzero mean velocity/angular momentum the programmed arm doesn't have, confounding tracking-error comparisons. Match (i) total energy, (ii) per-footprint mean velocity and angular momentum, (iii) per-cell speed multiset; energy-match the uniform-belt control too. Compare overlap scrub against the exact floor `½‖v1−v2‖²`, not just 0. Add a **wrong-null control** `ñ=(1,1,−1,−1)`: `Mñ = (0,0,−4)ᵀ` — plausible-looking but produces pure yaw drift `w̃=−1`; a controller with an `n0` sign/order bug passes energy checks but fails this instantly.

**Verdict**: core algebra (1.1, 1.2, 1.4) is sound with the stated precision fixes; the R3 preload feasibility criterion in `PREREGISTRATION.md` §KG-OR-4 is mathematically incorrect in both directions and should be amended to the distance-placement criterion **before** benchmarks are run, with the two exact-ℚ counterexamples added as locked R5 controls.
