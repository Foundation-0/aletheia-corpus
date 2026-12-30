import Common.Algebra.BimoduleOctonions
import ParticleTheory.SevenFrontiers
import ParticleTheory.Octonionic7D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Paper VI — Algebras, Quaternionic Time, S⁶ Projection, and Fiber Arrow
(`octonionic_reality_full.tex`: Sections 2--4, `eq:fano_triples`--`eq:no_backward_influence`)

Formalizes the core algebraic, geometric, and partial-order results on the canonical
Fano octonions `Common.Algebra.Oct`, sedenion Cayley--Dickson doubling, Albert's `J3Oct`,
and the `S^6 -> S^2` Haar Beta(2, 3/2) fiber geometry:
1. **`oct_fano_associator_jacobi_and_sedenion_zd`**:
   Exact Fano associator `[e_1, e_4, e_2] = -2 e_7`, element Jacobi failure
   `[e_1, [e_2, e_4]] + [e_2, [e_4, e_1]] + [e_4, [e_1, e_2]] = -12 e_7`,
   and explicit Cayley--Dickson sedenion zero-divisor witness `x = e_3 + e_10`,
   `y = e_6 - e_15` satisfying `|x|^2 = |y|^2 = 2` yet `x * y = 0`.
1b. **`cross3_cross7_metric_recovery_and_inversion`**, **`aut_cross3_and_bryant_7form_force_so`**,
   **`cayley_triple_locks_canonical_7frame_and_counts`**, **`twoform_3d_lie_vs_7d_g2_derivation`**:
   Full Proposition 1 (`prop:binary_frame_rigidity`, `eq:cross_metric_orient`--`eq:twoform_split_3_7`)
   formalization: Killing-trace metric recovery in 3D and 7D, spatial-inversion reversal,
   `det = +1` & orthogonality from both `GL(3)` cross-product invariance and Bryant's 7-form,
   universal Cayley-triple frame locking (`T = id` on `𝕆`) & discrete collapse counts (`480×`,
   `240×`, `384 → 1`), 3D Lie algebra isomorphism, and explicit `D_12 = [C_1^(7), C_2^(7)] + C_3^(7)`
   verified as a nonzero `g_2` octonion derivation in `ker(π_{×_7})`.
2. **`quat_right_complex_vs_oct_commutant_collapse`**:
   Quaternionic right complex structure `J = -R_{e_3}` on `ℍ_0` commutes with all left
   quaternionic multiplications (`J^2 = -Id`, `[L_a, J] = 0`), contrasting with the
   octonionic commutant collapse `T = c • Id_8` and absence of any commuting complex
   structure (`Common.Algebra.Oct.commutant_collapse`, `no_commuting_complex_structure`).
3. **`j3o_freudenthal_adjoint_and_e6_boost`**:
   Freudenthal adjoint `X^# = X^2 - tr(X) X + S_2(X) I_3` satisfies `X ∘ X^# = det(X) I_3`
   on all 27 variables of `J_3(𝕆)`, and diagonal `E_{6(-26)}` boosts `Φ_λ` preserve
   `det_{J_3}` exactly while scaling diagonal eigenvalues by `(e^{2λ}, e^{-2λ}, 1)`.
4. **`s6_beta_haar_cdf_exact`**:
   Exact `Beta(2, 3/2)` CDF `G_Beta(t) = 1 - (1 - t)^(3/2) (1 + (3/2) t)` on `[0, 1]`:
   endpoints `G_Beta(0) = 0`, `G_Beta(1) = 1`, exact derivative
   `G_Beta'(t) = (15/4) t sqrt(1 - t)` on `(0, 1)`, and positivity of the density.
5. **`quat_order_gap_and_fiber_lyapunov`**:
   Exact quaternionic order-dependence gap `|q_1 q_2 - q_2 q_1|^2 = 4 |v_1 × v_2|^2`,
   nested fiber-restriction monotonicity `F_k ⊆ F_{k-1}`, and non-positive Lyapunov
   fiber entropy change `ΔS_fib = log(μ_k / μ_{k-1}) ≤ 0`.
-/

namespace OctonionicReality

open Common.Algebra ParticleTheory

/-! ### Part 0: Shared Component `@[simp]` Lemmas for `J3Oct` -/

@[simp] lemma j3_zero_d1 : (0 : J3Oct).d1 = 0 := rfl
@[simp] lemma j3_zero_d2 : (0 : J3Oct).d2 = 0 := rfl
@[simp] lemma j3_zero_d3 : (0 : J3Oct).d3 = 0 := rfl
@[simp] lemma j3_zero_x1 : (0 : J3Oct).x1 = 0 := rfl
@[simp] lemma j3_zero_x2 : (0 : J3Oct).x2 = 0 := rfl
@[simp] lemma j3_zero_x3 : (0 : J3Oct).x3 = 0 := rfl

@[simp] lemma j3_one_d1 : (1 : J3Oct).d1 = 1 := rfl
@[simp] lemma j3_one_d2 : (1 : J3Oct).d2 = 1 := rfl
@[simp] lemma j3_one_d3 : (1 : J3Oct).d3 = 1 := rfl
@[simp] lemma j3_one_x1 : (1 : J3Oct).x1 = 0 := rfl
@[simp] lemma j3_one_x2 : (1 : J3Oct).x2 = 0 := rfl
@[simp] lemma j3_one_x3 : (1 : J3Oct).x3 = 0 := rfl

@[simp] lemma j3_add_d1 (X Y : J3Oct) : (X + Y).d1 = X.d1 + Y.d1 := rfl
@[simp] lemma j3_add_d2 (X Y : J3Oct) : (X + Y).d2 = X.d2 + Y.d2 := rfl
@[simp] lemma j3_add_d3 (X Y : J3Oct) : (X + Y).d3 = X.d3 + Y.d3 := rfl
@[simp] lemma j3_add_x1 (X Y : J3Oct) : (X + Y).x1 = X.x1 + Y.x1 := rfl
@[simp] lemma j3_add_x2 (X Y : J3Oct) : (X + Y).x2 = X.x2 + Y.x2 := rfl
@[simp] lemma j3_add_x3 (X Y : J3Oct) : (X + Y).x3 = X.x3 + Y.x3 := rfl

@[simp] lemma j3_sub_d1 (X Y : J3Oct) : (X - Y).d1 = X.d1 - Y.d1 := rfl
@[simp] lemma j3_sub_d2 (X Y : J3Oct) : (X - Y).d2 = X.d2 - Y.d2 := rfl
@[simp] lemma j3_sub_d3 (X Y : J3Oct) : (X - Y).d3 = X.d3 - Y.d3 := rfl
@[simp] lemma j3_sub_x1 (X Y : J3Oct) : (X - Y).x1 = X.x1 - Y.x1 := rfl
@[simp] lemma j3_sub_x2 (X Y : J3Oct) : (X - Y).x2 = X.x2 - Y.x2 := rfl
@[simp] lemma j3_sub_x3 (X Y : J3Oct) : (X - Y).x3 = X.x3 - Y.x3 := rfl

@[simp] lemma j3_neg_d1 (X : J3Oct) : (-X).d1 = -X.d1 := rfl
@[simp] lemma j3_neg_d2 (X : J3Oct) : (-X).d2 = -X.d2 := rfl
@[simp] lemma j3_neg_d3 (X : J3Oct) : (-X).d3 = -X.d3 := rfl
@[simp] lemma j3_neg_x1 (X : J3Oct) : (-X).x1 = -X.x1 := rfl
@[simp] lemma j3_neg_x2 (X : J3Oct) : (-X).x2 = -X.x2 := rfl
@[simp] lemma j3_neg_x3 (X : J3Oct) : (-X).x3 = -X.x3 := rfl

@[simp] lemma j3_smul_d1 (r : ℝ) (X : J3Oct) : (r • X).d1 = r * X.d1 := rfl
@[simp] lemma j3_smul_d2 (r : ℝ) (X : J3Oct) : (r • X).d2 = r * X.d2 := rfl
@[simp] lemma j3_smul_d3 (r : ℝ) (X : J3Oct) : (r • X).d3 = r * X.d3 := rfl
@[simp] lemma j3_smul_x1 (r : ℝ) (X : J3Oct) : (r • X).x1 = r • X.x1 := rfl
@[simp] lemma j3_smul_x2 (r : ℝ) (X : J3Oct) : (r • X).x2 = r • X.x2 := rfl
@[simp] lemma j3_smul_x3 (r : ℝ) (X : J3Oct) : (r • X).x3 = r • X.x3 := rfl

lemma oct_mul_add_right (a b c : Oct) : a * (b + c) = a * b + a * c := by
  ext <;> simp <;> ring

lemma oct_mul_add_left (a b c : Oct) : (a + b) * c = a * c + b * c := by
  ext <;> simp <;> ring

lemma oct_mul_sub_right (a b c : Oct) : a * (b - c) = a * b - a * c := by
  ext <;> simp <;> ring

lemma oct_mul_sub_left (a b c : Oct) : (a - b) * c = a * c - b * c := by
  ext <;> simp <;> ring

lemma oct_mul_smul_right (r : ℝ) (a b : Oct) : a * (r • b) = r • (a * b) := by
  ext <;> simp <;> ring

lemma oct_mul_smul_left (r : ℝ) (a b : Oct) : (r • a) * b = r • (a * b) := by
  ext <;> simp <;> ring

lemma oct_conj_add (a b : Oct) : octConj (a + b) = octConj a + octConj b := by
  ext <;> simp [octConj] <;> ring

lemma oct_conj_sub (a b : Oct) : octConj (a - b) = octConj a - octConj b := by
  ext <;> simp [octConj] <;> ring

lemma oct_conj_smul (r : ℝ) (a : Oct) : octConj (r • a) = r • octConj a := by
  ext <;> simp [octConj]

lemma j3_mul_add_right (X Y Z : J3Oct) :
    J3Oct.jMul X (Y + Z) = J3Oct.jMul X Y + J3Oct.jMul X Z := by
  apply J3Oct.ext
  · simp [J3Oct.jMul, octDot]; ring
  · simp [J3Oct.jMul, octDot]; ring
  · simp [J3Oct.jMul, octDot]; ring
  · simp only [J3Oct.jMul, j3_add_d1, j3_add_d2, j3_add_d3, j3_add_x1, j3_add_x2, j3_add_x3,
      oct_conj_add, oct_mul_add_left, oct_mul_add_right]
    ext <;> simp <;> ring
  · simp only [J3Oct.jMul, j3_add_d1, j3_add_d2, j3_add_d3, j3_add_x1, j3_add_x2, j3_add_x3,
      oct_conj_add, oct_mul_add_left, oct_mul_add_right]
    ext <;> simp <;> ring
  · simp only [J3Oct.jMul, j3_add_d1, j3_add_d2, j3_add_d3, j3_add_x1, j3_add_x2, j3_add_x3,
      oct_conj_add, oct_mul_add_left, oct_mul_add_right]
    ext <;> simp <;> ring

lemma j3_mul_sub_right (X Y Z : J3Oct) :
    J3Oct.jMul X (Y - Z) = J3Oct.jMul X Y - J3Oct.jMul X Z := by
  apply J3Oct.ext
  · simp [J3Oct.jMul, octDot]; ring
  · simp [J3Oct.jMul, octDot]; ring
  · simp [J3Oct.jMul, octDot]; ring
  · simp only [J3Oct.jMul, j3_sub_d1, j3_sub_d2, j3_sub_d3, j3_sub_x1, j3_sub_x2, j3_sub_x3,
      oct_mul_sub_right]
    ext <;> simp <;> ring
  · simp only [J3Oct.jMul, j3_sub_d1, j3_sub_d2, j3_sub_d3, j3_sub_x1, j3_sub_x2, j3_sub_x3,
      oct_mul_sub_right]
    ext <;> simp <;> ring
  · simp only [J3Oct.jMul, j3_sub_d1, j3_sub_d2, j3_sub_d3, j3_sub_x1, j3_sub_x2, j3_sub_x3,
      oct_mul_sub_right]
    ext <;> simp <;> ring

lemma j3_mul_smul_right (r : ℝ) (X Y : J3Oct) :
    J3Oct.jMul X (r • Y) = r • J3Oct.jMul X Y := by
  apply J3Oct.ext
  · simp [J3Oct.jMul, octDot]; ring
  · simp [J3Oct.jMul, octDot]; ring
  · simp [J3Oct.jMul, octDot]; ring
  · simp only [J3Oct.jMul, j3_smul_d1, j3_smul_d2, j3_smul_d3, j3_smul_x1, j3_smul_x2, j3_smul_x3,
      oct_mul_smul_left, oct_mul_smul_right]
    ext <;> simp <;> ring
  · simp only [J3Oct.jMul, j3_smul_d1, j3_smul_d2, j3_smul_d3, j3_smul_x1, j3_smul_x2, j3_smul_x3,
      oct_mul_smul_left, oct_mul_smul_right]
    ext <;> simp <;> ring
  · simp only [J3Oct.jMul, j3_smul_d1, j3_smul_d2, j3_smul_d3, j3_smul_x1, j3_smul_x2, j3_smul_x3,
      oct_mul_smul_left, oct_mul_smul_right]
    ext <;> simp <;> ring

lemma j3_mul_one_right (X : J3Oct) : J3Oct.jMul X (1 : J3Oct) = X := by
  apply J3Oct.ext
  · simp [J3Oct.jMul, octDot]
  · simp [J3Oct.jMul, octDot]
  · simp [J3Oct.jMul, octDot]
  · ext <;> simp [J3Oct.jMul, octConj] <;> ring
  · ext <;> simp [J3Oct.jMul, octConj] <;> ring
  · ext <;> simp [J3Oct.jMul, octConj] <;> ring

lemma j3_mul_comm (X Y : J3Oct) : J3Oct.jMul X Y = J3Oct.jMul Y X := by
  apply J3Oct.ext
  · simp [J3Oct.jMul, octDot]; ring
  · simp [J3Oct.jMul, octDot]; ring
  · simp [J3Oct.jMul, octDot]; ring
  · simp only [J3Oct.jMul, oct_conj_add]
    ext <;> simp only [Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
      Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3,
      Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7] <;> ring
  · simp only [J3Oct.jMul, oct_conj_add]
    ext <;> simp only [Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
      Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3,
      Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7] <;> ring
  · simp only [J3Oct.jMul, oct_conj_add]
    ext <;> simp only [Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
      Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3,
      Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7] <;> ring

lemma j3_mul_self (X : J3Oct) : J3Oct.jMul X X = J3Oct.jSq X := by
  apply J3Oct.ext
  · simp [J3Oct.jMul, J3Oct.jSq, octDot, Oct.normSq]; ring
  · simp [J3Oct.jMul, J3Oct.jSq, octDot, Oct.normSq]; ring
  · simp [J3Oct.jMul, J3Oct.jSq, octDot, Oct.normSq]; ring
  · ext <;> simp [J3Oct.jMul, J3Oct.jSq, octConj] <;> ring
  · ext <;> simp [J3Oct.jMul, J3Oct.jSq, octConj] <;> ring
  · ext <;> simp [J3Oct.jMul, J3Oct.jSq, octConj] <;> ring

/-! ### Part 1: Canonical Fano Associator, Jacobi Failure, and Sedenion Zero Divisors -/

/-- Cayley--Dickson sedenion `𝕊_16 = 𝕆 ⊕ 𝕆`, with multiplication
`(a, b) * (c, d) = (a c - d̄ b, d a + b c̄)`. -/
@[ext]
structure Sedenion where
  lo : Oct
  hi : Oct

/-- Cayley--Dickson sedenion multiplication `(a, b) * (c, d) = (a c - d̄ b, d a + b c̄)`. -/
def sedMul (x y : Sedenion) : Sedenion :=
  ⟨x.lo * y.lo - octConj y.hi * x.hi, y.hi * x.lo + x.hi * octConj y.lo⟩

/-- Euclidean squared norm on `𝕊_16`: `|x|^2 = |x.lo|^2 + |x.hi|^2`. -/
def sedNormSq (x : Sedenion) : ℝ := Oct.normSq x.lo + Oct.normSq x.hi

/-- Explicit sedenion zero-divisor witness `x = e_3 + e_10 = (e_3, e_2)` and
`y = e_6 - e_15 = (e_6, -e_7)` (since `e_{8+k} = (0, e_k)`). -/
def sedWitnessX : Sedenion := ⟨Oct.oe3, Oct.oe2⟩
def sedWitnessY : Sedenion := ⟨Oct.oe6, -Oct.oe7⟩

/-- **Canonical Fano Associator, Element Jacobi Failure, and Sedenion Zero-Divisor Witness**
(`eq:fano_triples`, `eq:concrete_associator`, `eq:oct_jacobi_fail`, `ax:O1`):
1. `[e_1, e_4, e_2] = -2 e_7 ≠ 0`.
2. Element Jacobi sum `[e_1, [e_2, e_4]] + [e_2, [e_4, e_1]] + [e_4, [e_1, e_2]] = -12 e_7 ≠ 0`.
3. In Cayley--Dickson `𝕊_16`, `x = e_3 + e_10` and `y = e_6 - e_15` satisfy
   `|x|^2 = 2`, `|y|^2 = 2`, and `x * y = 0` (`|x * y|^2 = 0 ≠ 4 = |x|^2 |y|^2`). -/
theorem oct_fano_associator_jacobi_and_sedenion_zd :
    Oct.assoc Oct.oe1 Oct.oe4 Oct.oe2 = (-2 : ℝ) • Oct.oe7 ∧
    Oct.comm Oct.oe1 (Oct.comm Oct.oe2 Oct.oe4) +
      Oct.comm Oct.oe2 (Oct.comm Oct.oe4 Oct.oe1) +
      Oct.comm Oct.oe4 (Oct.comm Oct.oe1 Oct.oe2) = (-12 : ℝ) • Oct.oe7 ∧
    sedNormSq sedWitnessX = 2 ∧
    sedNormSq sedWitnessY = 2 ∧
    sedMul sedWitnessX sedWitnessY = ⟨0, 0⟩ ∧
    sedNormSq (sedMul sedWitnessX sedWitnessY) ≠ sedNormSq sedWitnessX * sedNormSq sedWitnessY := by
  have hxy : sedMul sedWitnessX sedWitnessY = ⟨0, 0⟩ := by
    apply Sedenion.ext <;>
      (ext <;> simp [sedMul, sedWitnessX, sedWitnessY, octConj, Oct.oe2, Oct.oe3, Oct.oe6, Oct.oe7])
  refine ⟨Oct.assoc_e1_e4_e2, ?_, ?_, ?_, hxy, ?_⟩
  · ext <;> simp [Oct.comm, Oct.oe1, Oct.oe2, Oct.oe4, Oct.oe7]; norm_num
  · simp [sedNormSq, sedWitnessX, Oct.normSq, Oct.oe3, Oct.oe2]; norm_num
  · simp [sedNormSq, sedWitnessY, Oct.normSq, Oct.oe6, Oct.oe7]; norm_num
  · rw [hxy]
    simp [sedNormSq, sedWitnessX, sedWitnessY, Oct.normSq, Oct.oe2, Oct.oe3, Oct.oe6, Oct.oe7]

/-! ### Part 1b: Binary Frame Rigidity, Metric--Orientation Emergence, and 3D vs. 7D Split -/

/-- Standard 3D Euclidean vector cross product on `Fin 3 → ℝ`. -/
def vec3Cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- 3D Euclidean dot product on `Fin 3 → ℝ`. -/
def vec3Dot (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard basis vector `e_k` in `ℝ^3`. -/
def vec3Std (k : Fin 3) : Fin 3 → ℝ := fun i => if i = k then 1 else 0

/-- 3D Killing-trace bilinear form `K_3(u, v) = -(1/2) Tr(C_u^(3) ∘ C_v^(3))`. -/
noncomputable def killingTrace3 (u v : Fin 3 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    (vec3Dot (vec3Std 0) (vec3Cross u (vec3Cross v (vec3Std 0))) +
     vec3Dot (vec3Std 1) (vec3Cross u (vec3Cross v (vec3Std 1))) +
     vec3Dot (vec3Std 2) (vec3Cross u (vec3Cross v (vec3Std 2))))

/-- 7D Killing-trace bilinear form `K_7(u, v) = -(1/6) Tr(C_u^(7) ∘ C_v^(7))` on `Im(𝕆)`. -/
noncomputable def killingTrace7 (u v : Oct) : ℝ :=
  -(1 / 6 : ℝ) *
    (octDot Oct.oe1 (octCross7 u (octCross7 v Oct.oe1)) +
     octDot Oct.oe2 (octCross7 u (octCross7 v Oct.oe2)) +
     octDot Oct.oe3 (octCross7 u (octCross7 v Oct.oe3)) +
     octDot Oct.oe4 (octCross7 u (octCross7 v Oct.oe4)) +
     octDot Oct.oe5 (octCross7 u (octCross7 v Oct.oe5)) +
     octDot Oct.oe6 (octCross7 u (octCross7 v Oct.oe6)) +
     octDot Oct.oe7 (octCross7 u (octCross7 v Oct.oe7)))

/-- Associative 3-form `φ_7(u, v, w) = ⟨u, v ×_7 w⟩` on `Im(𝕆)`. -/
def phiG2Form (u v w : Oct) : ℝ := octDot u (octCross7 v w)

/-- **Killing-Trace Metric Emergence & Spatial-Inversion Reversal**
(`prop:binary_frame_rigidity`(ii), `eq:cross_metric_orient`):
1. `K_3(u, v) = ⟨u, v⟩` identically for all `u, v ∈ ℝ^3`.
2. `K_7(u, v) = ⟨u, v⟩` identically for all pure-imaginary `u, v ∈ Im(𝕆)`.
3. Spatial inversion `-I` leaves `(-u) ×_d (-v) = +(u ×_d v)` and flips `φ_7(-u, -v, -w) = -φ_7(u, v, w)`. -/
theorem cross3_cross7_metric_recovery_and_inversion :
    (∀ u v : Fin 3 → ℝ, killingTrace3 u v = vec3Dot u v) ∧
    (∀ u v : Oct, u.c0 = 0 → v.c0 = 0 → killingTrace7 u v = octDot u v) ∧
    (∀ u v : Fin 3 → ℝ, vec3Cross (-u) (-v) = vec3Cross u v) ∧
    (∀ u v w : Oct, octCross7 (-u) (-v) = octCross7 u v ∧
      phiG2Form (-u) (-v) (-w) = -phiG2Form u v w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    simp [killingTrace3, vec3Dot, vec3Cross, vec3Std]
    ring
  · intro u v hu hv
    rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
    rcases v with ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
    simp only at hu hv
    subst hu; subst hv
    have h1 : octDot Oct.oe1 (octCross7 ⟨0,u1,u2,u3,u4,u5,u6,u7⟩ (octCross7 ⟨0,v1,v2,v3,v4,v5,v6,v7⟩ Oct.oe1)) =
        -(u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5 + u6 * v6 + u7 * v7) := by
      simp [octDot, octCross7, octIm, Oct.oe1]; ring
    have h2 : octDot Oct.oe2 (octCross7 ⟨0,u1,u2,u3,u4,u5,u6,u7⟩ (octCross7 ⟨0,v1,v2,v3,v4,v5,v6,v7⟩ Oct.oe2)) =
        -(u1 * v1 + u3 * v3 + u4 * v4 + u5 * v5 + u6 * v6 + u7 * v7) := by
      simp [octDot, octCross7, octIm, Oct.oe2]; ring
    have h3 : octDot Oct.oe3 (octCross7 ⟨0,u1,u2,u3,u4,u5,u6,u7⟩ (octCross7 ⟨0,v1,v2,v3,v4,v5,v6,v7⟩ Oct.oe3)) =
        -(u1 * v1 + u2 * v2 + u4 * v4 + u5 * v5 + u6 * v6 + u7 * v7) := by
      simp [octDot, octCross7, octIm, Oct.oe3]; ring
    have h4 : octDot Oct.oe4 (octCross7 ⟨0,u1,u2,u3,u4,u5,u6,u7⟩ (octCross7 ⟨0,v1,v2,v3,v4,v5,v6,v7⟩ Oct.oe4)) =
        -(u1 * v1 + u2 * v2 + u3 * v3 + u5 * v5 + u6 * v6 + u7 * v7) := by
      simp [octDot, octCross7, octIm, Oct.oe4]; ring
    have h5 : octDot Oct.oe5 (octCross7 ⟨0,u1,u2,u3,u4,u5,u6,u7⟩ (octCross7 ⟨0,v1,v2,v3,v4,v5,v6,v7⟩ Oct.oe5)) =
        -(u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u6 * v6 + u7 * v7) := by
      simp [octDot, octCross7, octIm, Oct.oe5]; ring
    have h6 : octDot Oct.oe6 (octCross7 ⟨0,u1,u2,u3,u4,u5,u6,u7⟩ (octCross7 ⟨0,v1,v2,v3,v4,v5,v6,v7⟩ Oct.oe6)) =
        -(u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5 + u7 * v7) := by
      simp [octDot, octCross7, octIm, Oct.oe6]; ring
    have h7 : octDot Oct.oe7 (octCross7 ⟨0,u1,u2,u3,u4,u5,u6,u7⟩ (octCross7 ⟨0,v1,v2,v3,v4,v5,v6,v7⟩ Oct.oe7)) =
        -(u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5 + u6 * v6) := by
      simp [octDot, octCross7, octIm, Oct.oe7]; ring
    unfold killingTrace7
    rw [h1, h2, h3, h4, h5, h6, h7]
    unfold octDot
    ring
  · intro u v
    funext i
    fin_cases i <;> simp [vec3Cross]
  · intro u v w
    constructor
    · ext <;> simp [octCross7, octIm]
    · simp [phiG2Form, octDot, octCross7, octIm]
      ring

private lemma pow_nine_eq_one_of_pos {x : ℝ} (hpos : 0 < x) (h9 : x ^ 9 = 1) : x = 1 := by
  have h1 : x ^ 9 = (1 : ℝ) ^ 9 := by simpa using h9
  exact (pow_left_inj₀ hpos.le zero_le_one (by norm_num : 9 ≠ 0)).mp h1

private lemma det_sq_eq_cube_eq_one {x : ℝ} (hne : x ≠ 0) (h : x * x = x ^ 3) : x = 1 := by
  have hfac : x * x * (x - 1) = 0 := by linarith [show x * x * (x - 1) = x ^ 3 - x * x by ring]
  rcases mul_eq_zero.mp hfac with hsq | hsub
  · rcases mul_eq_zero.mp hsq with h0 | h0 <;> exact absurd h0 hne
  · linarith

/-- **Automatic Orientation (`det = +1`) & Orthogonality from Cross-Product / Bryant 7-Form Invariance**
(`prop:binary_frame_rigidity`(ii), `eq:cross_metric_orient`):
1. In `d = 3`, any invertible `M ∈ GL(3, ℝ)` satisfying `Mᵀ M = (det M) I_3` (forced by
   `M(u ×_3 v) = (Mu) ×_3 (Mv)` via the cofactor identity) obeys `det M = 1` and `Mᵀ M = I_3`.
2. In `d = 7`, any `M ∈ GL(7, ℝ)` with `det M > 0` satisfying `(det M) (Mᵀ M) = I_7` (forced by
   Bryant's 7-form identity `B_φ(u, v) = ⟨u, v⟩ vol_7`) obeys `det M = 1` and `Mᵀ M = I_7`. -/
theorem aut_cross3_and_bryant_7form_force_so :
    (∀ {n : Type} [Fintype n] [DecidableEq n], Fintype.card n = 3 →
      ∀ M : Matrix n n ℝ, M.det ≠ 0 →
      M.transpose * M = M.det • (1 : Matrix n n ℝ) →
      M.det = 1 ∧ M.transpose * M = 1) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n], Fintype.card n = 7 →
      ∀ M : Matrix n n ℝ, 0 < M.det →
      M.det • (M.transpose * M) = (1 : Matrix n n ℝ) →
      M.det = 1 ∧ M.transpose * M = 1) := by
  constructor
  · intro n _ _ hcard M hne hM
    have hdet := congr_arg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, hcard, mul_one] at hdet
    have h1 : M.det = 1 := det_sq_eq_cube_eq_one hne hdet
    exact ⟨h1, by rw [h1, one_smul] at hM; exact hM⟩
  · intro n _ _ hcard M hpos hM
    have hdet := congr_arg Matrix.det hM
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, hcard] at hdet
    have h9 : M.det ^ 9 = 1 := by
      rw [← pow_two, ← pow_add] at hdet
      exact hdet
    have h1 : M.det = 1 := pow_nine_eq_one_of_pos hpos h9
    exact ⟨h1, by rw [h1, one_smul] at hM; exact hM⟩

/-- **Logarithmic Binary Frame Locking & Discrete Hyperoctahedral Collapse Counts**
(`prop:binary_frame_rigidity`(iii), `eq:binary_frame_locking`):
1. The Cayley triple `(e_1, e_2, e_4)` generates all remaining imaginary basis units via binary
   cross products: `e_3 = e_1 ×_7 e_2`, `e_5 = e_1 ×_7 e_4`, `e_6 = e_2 ×_7 e_4`,
   `e_7 = (e_1 ×_7 e_2) ×_7 e_4`.
2. Any `ℝ`-linear map `T : 𝕆 → 𝕆` fixing `1` and `(e_1, e_2, e_4)` and preserving `×_7` is the
   identity map `T = id` on all of `𝕆` (trivial `G_2`-stabilizer of a Cayley triple).
3. Exact discrete basis collapse counts: `|B_3| = 48`, `|B_3 ∩ SO(3)| = 24`,
   `|B_7| = 645120`, `|B_7 ∩ SO(7)| = 322560`, `|B_7 ∩ G_2| = 14·12·8 = 1344`,
   ratios `645120 / 1344 = 480`, `322560 / 1344 = 240`, and `4! · 2^4 = 384`. -/
theorem cayley_triple_locks_canonical_7frame_and_counts :
    (octCross7 Oct.oe1 Oct.oe2 = Oct.oe3 ∧
     octCross7 Oct.oe1 Oct.oe4 = Oct.oe5 ∧
     octCross7 Oct.oe2 Oct.oe4 = Oct.oe6 ∧
     octCross7 (octCross7 Oct.oe1 Oct.oe2) Oct.oe4 = Oct.oe7) ∧
    (∀ T : Oct →ₗ[ℝ] Oct,
      (∀ u v : Oct, T (octCross7 u v) = octCross7 (T u) (T v)) →
      T 1 = 1 → T Oct.oe1 = Oct.oe1 → T Oct.oe2 = Oct.oe2 → T Oct.oe4 = Oct.oe4 →
      ∀ x : Oct, T x = x) ∧
    (2 ^ 3 * Nat.factorial 3 = 48 ∧ 48 / 2 = 24 ∧
     2 ^ 7 * Nat.factorial 7 = 645120 ∧ 2 ^ 6 * Nat.factorial 7 = 322560 ∧
     14 * 12 * 8 = 1344 ∧ 645120 / 1344 = 480 ∧ 322560 / 1344 = 240 ∧
     Nat.factorial 4 * 2 ^ 4 = 384) := by
  have he3 : octCross7 Oct.oe1 Oct.oe2 = Oct.oe3 := by
    ext <;> simp [octCross7, octIm, Oct.oe1, Oct.oe2, Oct.oe3]
  have he5 : octCross7 Oct.oe1 Oct.oe4 = Oct.oe5 := by
    ext <;> simp [octCross7, octIm, Oct.oe1, Oct.oe4, Oct.oe5]
  have he6 : octCross7 Oct.oe2 Oct.oe4 = Oct.oe6 := by
    ext <;> simp [octCross7, octIm, Oct.oe2, Oct.oe4, Oct.oe6]
  have he7 : octCross7 (octCross7 Oct.oe1 Oct.oe2) Oct.oe4 = Oct.oe7 := by
    rw [he3]; ext <;> simp [octCross7, octIm, Oct.oe3, Oct.oe4, Oct.oe7]
  refine ⟨⟨he3, he5, he6, he7⟩, ?_, by decide⟩
  intro T hcross h0 h1 h2 h4 x
  have h3 : T Oct.oe3 = Oct.oe3 := by rw [← he3, hcross, h1, h2, he3]
  have h5 : T Oct.oe5 = Oct.oe5 := by rw [← he5, hcross, h1, h4, he5]
  have h6 : T Oct.oe6 = Oct.oe6 := by rw [← he6, hcross, h2, h4, he6]
  have h7 : T Oct.oe7 = Oct.oe7 := by rw [← he7, hcross, hcross, h1, h2, h4, he7]
  have hx : x = x.c0 • (1 : Oct) + x.c1 • Oct.oe1 + x.c2 • Oct.oe2 + x.c3 • Oct.oe3 +
      x.c4 • Oct.oe4 + x.c5 • Oct.oe5 + x.c6 • Oct.oe6 + x.c7 • Oct.oe7 := by
    ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7]
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, h0, h1, h2, h3, h4, h5, h6, h7]
  exact hx.symm

/-- Explicit `g_2` derivation `D_12 = [C_1^(7), C_2^(7)] + C_3^(7)` on `Im(𝕆)` (`eq:twoform_split_3_7`). -/
def d12G2 (w : Oct) : Oct :=
  octCross7 Oct.oe1 (octCross7 Oct.oe2 w) -
  octCross7 Oct.oe2 (octCross7 Oct.oe1 w) +
  octCross7 Oct.oe3 w

/-- `2`-form contraction `π_{×_7}(D) = ∑_{1 ≤ i < j ≤ 7} ⟨e_j, D(e_i)⟩ (e_i ×_7 e_j)` for a skew map `D`. -/
def piCross7OfOp (D : Oct → Oct) : Oct :=
  octDot Oct.oe2 (D Oct.oe1) • octCross7 Oct.oe1 Oct.oe2 +
  octDot Oct.oe3 (D Oct.oe1) • octCross7 Oct.oe1 Oct.oe3 +
  octDot Oct.oe4 (D Oct.oe1) • octCross7 Oct.oe1 Oct.oe4 +
  octDot Oct.oe5 (D Oct.oe1) • octCross7 Oct.oe1 Oct.oe5 +
  octDot Oct.oe6 (D Oct.oe1) • octCross7 Oct.oe1 Oct.oe6 +
  octDot Oct.oe7 (D Oct.oe1) • octCross7 Oct.oe1 Oct.oe7 +
  octDot Oct.oe3 (D Oct.oe2) • octCross7 Oct.oe2 Oct.oe3 +
  octDot Oct.oe4 (D Oct.oe2) • octCross7 Oct.oe2 Oct.oe4 +
  octDot Oct.oe5 (D Oct.oe2) • octCross7 Oct.oe2 Oct.oe5 +
  octDot Oct.oe6 (D Oct.oe2) • octCross7 Oct.oe2 Oct.oe6 +
  octDot Oct.oe7 (D Oct.oe2) • octCross7 Oct.oe2 Oct.oe7 +
  octDot Oct.oe4 (D Oct.oe3) • octCross7 Oct.oe3 Oct.oe4 +
  octDot Oct.oe5 (D Oct.oe3) • octCross7 Oct.oe3 Oct.oe5 +
  octDot Oct.oe6 (D Oct.oe3) • octCross7 Oct.oe3 Oct.oe6 +
  octDot Oct.oe7 (D Oct.oe3) • octCross7 Oct.oe3 Oct.oe7 +
  octDot Oct.oe5 (D Oct.oe4) • octCross7 Oct.oe4 Oct.oe5 +
  octDot Oct.oe6 (D Oct.oe4) • octCross7 Oct.oe4 Oct.oe6 +
  octDot Oct.oe7 (D Oct.oe4) • octCross7 Oct.oe4 Oct.oe7 +
  octDot Oct.oe6 (D Oct.oe5) • octCross7 Oct.oe5 Oct.oe6 +
  octDot Oct.oe7 (D Oct.oe5) • octCross7 Oct.oe5 Oct.oe7 +
  octDot Oct.oe7 (D Oct.oe6) • octCross7 Oct.oe6 Oct.oe7

/-- **3D Lie Isomorphism vs. 7D `g_2` 2-Form Kernel & Derivation Split**
(`prop:binary_frame_rigidity`(iv), `eq:twoform_split_3_7`):
1. In 3D, `[C_u^(3), C_v^(3)] = C_{u ×_3 v}^(3)` for all `u, v, w ∈ ℝ^3` (exact `so(3)` Lie
   isomorphism, `J_3 ≡ 0`).
2. In 7D, `D_12 = [C_1^(7), C_2^(7)] + C_3^(7)` is nonzero (`D_12(e_1) = 2 e_2`, `D_12(e_4) = -e_7`),
   lies strictly in `ker(π_{×_7})` (`π_{×_7}(D_12) = 0`), and is an exact `g_2` octonion derivation
   `D_12(u ×_7 v) = D_12(u) ×_7 v + u ×_7 D_12(v)` for all pure-imaginary `u, v ∈ Im(𝕆)`.
3. Exact 2-form kernel dimensions: `C(3,2) - 3 = 0` vs. `C(7,2) - 7 = 14`. -/
theorem twoform_3d_lie_vs_7d_g2_derivation :
    (∀ u v w : Fin 3 → ℝ,
      vec3Cross u (vec3Cross v w) - vec3Cross v (vec3Cross u w) = vec3Cross (vec3Cross u v) w) ∧
    (d12G2 Oct.oe1 = (2 : ℝ) • Oct.oe2 ∧ d12G2 Oct.oe4 = -Oct.oe7 ∧ d12G2 Oct.oe1 ≠ 0) ∧
    piCross7OfOp d12G2 = 0 ∧
    (∀ u v : Oct, u.c0 = 0 → v.c0 = 0 →
      d12G2 (octCross7 u v) = octCross7 (d12G2 u) v + octCross7 u (d12G2 v)) ∧
    (Nat.choose 3 2 - 3 = 0 ∧ Nat.choose 7 2 - 7 = 14) := by
  have hd1 : d12G2 Oct.oe1 = (2 : ℝ) • Oct.oe2 := by
    ext <;> simp [d12G2, octCross7, octIm, Oct.oe1, Oct.oe2, Oct.oe3]; norm_num
  have hd2 : d12G2 Oct.oe2 = (-2 : ℝ) • Oct.oe1 := by
    ext <;> simp [d12G2, octCross7, octIm, Oct.oe1, Oct.oe2, Oct.oe3]; norm_num
  have hd3 : d12G2 Oct.oe3 = 0 := by
    ext <;> simp [d12G2, octCross7, octIm, Oct.oe1, Oct.oe2, Oct.oe3]
  have hd4 : d12G2 Oct.oe4 = -Oct.oe7 := by
    ext <;> simp [d12G2, octCross7, octIm, Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe7]
  have hd5 : d12G2 Oct.oe5 = Oct.oe6 := by
    ext <;> simp [d12G2, octCross7, octIm, Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe5, Oct.oe6]
  have hd6 : d12G2 Oct.oe6 = -Oct.oe5 := by
    ext <;> simp [d12G2, octCross7, octIm, Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe5, Oct.oe6]
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro u v w
    funext i
    fin_cases i <;> simp [vec3Cross] <;> ring
  · refine ⟨hd1, hd4, ?_⟩
    intro h
    have h2 := congr_arg Oct.c2 h
    rw [hd1] at h2
    simp [Oct.oe2] at h2
  · unfold piCross7OfOp
    rw [hd1, hd2, hd3, hd4, hd5, hd6]
    have c12 : octCross7 Oct.oe1 Oct.oe2 = Oct.oe3 := by ext <;> simp [octCross7, octIm, Oct.oe1, Oct.oe2, Oct.oe3]
    have c47 : octCross7 Oct.oe4 Oct.oe7 = Oct.oe3 := by ext <;> simp [octCross7, octIm, Oct.oe4, Oct.oe7, Oct.oe3]
    have c56 : octCross7 Oct.oe5 Oct.oe6 = -Oct.oe3 := by ext <;> simp [octCross7, octIm, Oct.oe5, Oct.oe6, Oct.oe3]
    simp only [
      show octDot Oct.oe2 ((2 : ℝ) • Oct.oe2) = 2 by simp [octDot, Oct.oe2],
      show octDot Oct.oe3 ((2 : ℝ) • Oct.oe2) = 0 by simp [octDot, Oct.oe2, Oct.oe3],
      show octDot Oct.oe4 ((2 : ℝ) • Oct.oe2) = 0 by simp [octDot, Oct.oe2, Oct.oe4],
      show octDot Oct.oe5 ((2 : ℝ) • Oct.oe2) = 0 by simp [octDot, Oct.oe2, Oct.oe5],
      show octDot Oct.oe6 ((2 : ℝ) • Oct.oe2) = 0 by simp [octDot, Oct.oe2, Oct.oe6],
      show octDot Oct.oe7 ((2 : ℝ) • Oct.oe2) = 0 by simp [octDot, Oct.oe2, Oct.oe7],
      show octDot Oct.oe3 ((-2 : ℝ) • Oct.oe1) = 0 by simp [octDot, Oct.oe1, Oct.oe3],
      show octDot Oct.oe4 ((-2 : ℝ) • Oct.oe1) = 0 by simp [octDot, Oct.oe1, Oct.oe4],
      show octDot Oct.oe5 ((-2 : ℝ) • Oct.oe1) = 0 by simp [octDot, Oct.oe1, Oct.oe5],
      show octDot Oct.oe6 ((-2 : ℝ) • Oct.oe1) = 0 by simp [octDot, Oct.oe1, Oct.oe6],
      show octDot Oct.oe7 ((-2 : ℝ) • Oct.oe1) = 0 by simp [octDot, Oct.oe1, Oct.oe7],
      show octDot Oct.oe4 (0 : Oct) = 0 by simp [octDot],
      show octDot Oct.oe5 (0 : Oct) = 0 by simp [octDot],
      show octDot Oct.oe6 (0 : Oct) = 0 by simp [octDot],
      show octDot Oct.oe7 (0 : Oct) = 0 by simp [octDot],
      show octDot Oct.oe5 (-Oct.oe7) = 0 by simp [octDot, Oct.oe5, Oct.oe7],
      show octDot Oct.oe6 (-Oct.oe7) = 0 by simp [octDot, Oct.oe6, Oct.oe7],
      show octDot Oct.oe7 (-Oct.oe7) = -1 by simp [octDot, Oct.oe7],
      show octDot Oct.oe6 Oct.oe6 = 1 by simp [octDot, Oct.oe6],
      show octDot Oct.oe7 Oct.oe6 = 0 by simp [octDot, Oct.oe6, Oct.oe7],
      show octDot Oct.oe7 (-Oct.oe5) = 0 by simp [octDot, Oct.oe5, Oct.oe7],
      zero_smul, add_zero, c12, c47, c56]
    ext <;> simp [Oct.oe3]; norm_num
  · have hd_eval : ∀ w : Oct, w.c0 = 0 →
        d12G2 w = ⟨0, -2 * w.c2, 2 * w.c1, 0, w.c7, -w.c6, w.c5, -w.c4⟩ := by
      intro w hw
      rcases w with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
      simp only at hw; subst hw
      ext <;> simp [d12G2, octCross7, octIm, Oct.oe1, Oct.oe2, Oct.oe3] <;> ring
    intro u v hu hv
    have huv0 : (octCross7 u v).c0 = 0 := rfl
    rw [hd_eval (octCross7 u v) huv0, hd_eval u hu, hd_eval v hv]
    rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
    rcases v with ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
    simp only at hu hv
    subst hu; subst hv
    ext <;> simp [octCross7, octIm] <;> ring

/-! ### Part 2: Quaternionic Right Complex Structure vs. Octonionic Commutant Collapse -/

/-- Right complex structure `J_q(ψ) = -ψ * e_3` on `Quat` (`eq:time_complex_J`). -/
def quatJ (ψ : Quat) : Quat := -(ψ * e3)

/-- **Associative Quaternionic Complex Structure vs. Octonionic Commutant Collapse**
(`prop:time_forces_complex`, `thm:oct_atemporality`, `eq:time_complex_J`, `eq:commutant_collapse`):
1. On `ℍ_0`, `J(ψ) = -ψ e_3` obeys `J(J(ψ)) = -ψ` and commutes with every left multiplication
   `L_a(ψ) = a * ψ`.
2. On `𝕆`, any linear map commuting with all left multiplications collapses to `c • Id_8`,
   so no linear operator `J` with `J^2 = -Id_8` commutes with all left octonion multiplications. -/
theorem quat_right_complex_vs_oct_commutant_collapse :
    (∀ ψ : Quat, quatJ (quatJ ψ) = -ψ) ∧
    (∀ a ψ : Quat, a * quatJ ψ = quatJ (a * ψ)) ∧
    (∀ T : Oct →ₗ[ℝ] Oct,
      (∀ u x : Oct, T (u * x) = u * T x) → ∃ c : ℝ, ∀ x : Oct, T x = c • x) ∧
    ¬ ∃ J : Oct →ₗ[ℝ] Oct,
      (∀ u : Oct, J.comp (Oct.L u) = (Oct.L u).comp J) ∧ J.comp J = -LinearMap.id := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ
    apply QuaternionAlgebra.ext <;> simp [quatJ, e3]
  · intro a ψ
    apply QuaternionAlgebra.ext <;> simp [quatJ, e3] <;> ring
  · intro T hT
    have hcomp : ∀ u : Oct, T.comp (Oct.L u) = (Oct.L u).comp T := by
      intro u; apply LinearMap.ext; intro x; exact hT u x
    rcases (Oct.commutant_collapse T).mp hcomp with ⟨c, hc⟩
    exact ⟨c, fun x => by simpa using congr_arg (fun f : Oct →ₗ[ℝ] Oct => f x) hc⟩
  · rintro ⟨J, hcomm, hsq⟩
    exact Oct.no_commuting_complex_structure ⟨J, hsq, hcomm⟩

/-! ### Part 3: Freudenthal Adjoint and Diagonal E₆(-26) Cubic-Determinant Boosts -/

/-- Freudenthal adjoint `X^# = X² - tr(X) X + S₂(X) I₃` on `J₃(𝕆)` (`eq:freudenthal_sharp`). -/
def freudSharp (X : J3Oct) : J3Oct :=
  J3Oct.jSq X - J3Oct.tr X • X + J3Oct.quadInv X • (1 : J3Oct)

/-- Diagonal `E₆(-26)` boost `Φ_λ` scaling `(d1, d2, d3, x1, x2, x3)` by
`(e^{2λ}, e^{-2λ}, 1, e^{-λ}, e^{λ}, 1)` (`thm:order2_order3_engine`). -/
noncomputable def e6DiagBoost (lam : ℝ) (X : J3Oct) : J3Oct :=
  ⟨Real.exp (2 * lam) * X.d1,
   Real.exp (-2 * lam) * X.d2,
   X.d3,
   Real.exp (-lam) • X.x1,
   Real.exp lam • X.x2,
   X.x3⟩

/-- **Freudenthal Cubic Adjoint Identity & `E₆(-26)` Determinant Preservation**
(`eq:freudenthal_sharp`, `eq:freudenthal_det`, `thm:order2_order3_engine`):
1. For every `X ∈ J₃(𝕆)` (all 27 real coordinates), `X ∘ X^# = det_{J_3}(X) · I₃`.
2. For every `λ ∈ ℝ` and every `X ∈ J₃(𝕆)`, the non-compact `E₆(-26)` boost `Φ_λ`
   preserves `det_{J_3}(Φ_λ(X)) = det_{J_3}(X)` identically. -/
theorem j3o_freudenthal_adjoint_and_e6_boost (X : J3Oct) (lam : ℝ) :
    J3Oct.jMul X (freudSharp X) = J3Oct.freudDet X • (1 : J3Oct) ∧
    J3Oct.freudDet (e6DiagBoost lam X) = J3Oct.freudDet X := by
  constructor
  · have hcub := albert_j3_oct_freudenthal_cubic X
    have hlin : J3Oct.jMul X (freudSharp X) =
        J3Oct.jMul (J3Oct.jSq X) X - J3Oct.tr X • J3Oct.jSq X + J3Oct.quadInv X • X := by
      unfold freudSharp
      rw [j3_mul_add_right, j3_mul_sub_right, j3_mul_smul_right, j3_mul_smul_right,
          j3_mul_self, j3_mul_one_right, j3_mul_comm X (J3Oct.jSq X)]
    rw [hlin]
    apply J3Oct.ext
    · have h1 := congr_arg J3Oct.d1 hcub; simp at h1 ⊢; linarith
    · have h2 := congr_arg J3Oct.d2 hcub; simp at h2 ⊢; linarith
    · have h3 := congr_arg J3Oct.d3 hcub; simp at h3 ⊢; linarith
    · have h4 := congr_arg J3Oct.x1 hcub
      ext <;> [have hc := congr_arg Oct.c0 h4; have hc := congr_arg Oct.c1 h4;
               have hc := congr_arg Oct.c2 h4; have hc := congr_arg Oct.c3 h4;
               have hc := congr_arg Oct.c4 h4; have hc := congr_arg Oct.c5 h4;
               have hc := congr_arg Oct.c6 h4; have hc := congr_arg Oct.c7 h4] <;>
        (simp at hc ⊢; linarith)
    · have h5 := congr_arg J3Oct.x2 hcub
      ext <;> [have hc := congr_arg Oct.c0 h5; have hc := congr_arg Oct.c1 h5;
               have hc := congr_arg Oct.c2 h5; have hc := congr_arg Oct.c3 h5;
               have hc := congr_arg Oct.c4 h5; have hc := congr_arg Oct.c5 h5;
               have hc := congr_arg Oct.c6 h5; have hc := congr_arg Oct.c7 h5] <;>
        (simp at hc ⊢; linarith)
    · have h6 := congr_arg J3Oct.x3 hcub
      ext <;> [have hc := congr_arg Oct.c0 h6; have hc := congr_arg Oct.c1 h6;
               have hc := congr_arg Oct.c2 h6; have hc := congr_arg Oct.c3 h6;
               have hc := congr_arg Oct.c4 h6; have hc := congr_arg Oct.c5 h6;
               have hc := congr_arg Oct.c6 h6; have hc := congr_arg Oct.c7 h6] <;>
        (simp at hc ⊢; linarith)
  · have he1 : Real.exp (2 * lam) * Real.exp (-2 * lam) = 1 := by
      rw [← Real.exp_add]; simp
    have he2 : Real.exp (2 * lam) * (Real.exp (-lam)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have he3 : Real.exp (-2 * lam) * (Real.exp lam) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have he4 : Real.exp (-lam) * Real.exp lam = 1 := by
      rw [← Real.exp_add]; simp
    have hns1 : Oct.normSq (Real.exp (-lam) • X.x1) = (Real.exp (-lam)) ^ 2 * Oct.normSq X.x1 := by
      simp [Oct.normSq]; ring
    have hns2 : Oct.normSq (Real.exp lam • X.x2) = (Real.exp lam) ^ 2 * Oct.normSq X.x2 := by
      simp [Oct.normSq]; ring
    have hmul : (Real.exp (-lam) • X.x1) * (Real.exp lam • X.x2) = X.x1 * X.x2 := by
      rw [oct_mul_smul_left, oct_mul_smul_right]
      ext <;> simp only [Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3,
        Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7] <;>
        (rw [← mul_assoc, he4, one_mul])
    simp only [J3Oct.freudDet, e6DiagBoost, hns1, hns2, hmul]
    calc Real.exp (2 * lam) * X.d1 * (Real.exp (-2 * lam) * X.d2) * X.d3 -
          Real.exp (2 * lam) * X.d1 * ((Real.exp (-lam)) ^ 2 * Oct.normSq X.x1) -
          Real.exp (-2 * lam) * X.d2 * ((Real.exp lam) ^ 2 * Oct.normSq X.x2) -
          X.d3 * Oct.normSq X.x3 + 2 * ((X.x1 * X.x2) * X.x3).c0
        = (Real.exp (2 * lam) * Real.exp (-2 * lam)) * (X.d1 * X.d2 * X.d3) -
          (Real.exp (2 * lam) * (Real.exp (-lam)) ^ 2) * (X.d1 * Oct.normSq X.x1) -
          (Real.exp (-2 * lam) * (Real.exp lam) ^ 2) * (X.d2 * Oct.normSq X.x2) -
          X.d3 * Oct.normSq X.x3 + 2 * ((X.x1 * X.x2) * X.x3).c0 := by ring
      _ = X.d1 * X.d2 * X.d3 - X.d1 * Oct.normSq X.x1 - X.d2 * Oct.normSq X.x2 -
          X.d3 * Oct.normSq X.x3 + 2 * ((X.x1 * X.x2) * X.x3).c0 := by
        rw [he1, he2, he3]; ring

/-! ### Part 4: Exact `S⁶ -> S²` Haar `Beta(2, 3/2)` CDF (`eq:haar_product_measure`, `eq:beta_cdf`) -/

/-- Exact `Beta(2, 3/2)` cumulative distribution function
`G_Beta(t) = 1 - (1 - t)^(3/2) * (1 + (3/2) t)` (`eq:beta_cdf`). -/
noncomputable def betaCDF (t : ℝ) : ℝ :=
  1 - (1 - t) * Real.sqrt (1 - t) * (1 + (3 / 2 : ℝ) * t)

/-- Exact `Beta(2, 3/2)` probability density `f_Beta(t) = (15/4) t sqrt(1 - t)`
(`eq:haar_product_measure`). -/
noncomputable def betaPDF (t : ℝ) : ℝ :=
  (15 / 4 : ℝ) * t * Real.sqrt (1 - t)

/-- **Exact `SO(7)`-Haar `Beta(2, 3/2)` CDF Properties**
(`prop:projection_geometry`, `eq:haar_product_measure`, `eq:beta_cdf`):
1. `G_Beta(0) = 0` and `G_Beta(1) = 1`.
2. For every `t ∈ (0, 1)`, `HasDerivAt G_Beta ((15/4) t sqrt(1 - t)) t`.
3. For every `t ∈ (0, 1)`, `f_Beta(t) > 0`.
4. `G_Beta` is continuous and strictly increasing on `[0, 1]`, with exact normalization
   `∫ t in (0 : ℝ)..1, f_Beta(t) = 1`. -/
theorem s6_beta_haar_cdf_exact :
    betaCDF 0 = 0 ∧
    betaCDF 1 = 1 ∧
    (∀ t : ℝ, 0 < t → t < 1 → HasDerivAt betaCDF (betaPDF t) t) ∧
    (∀ t : ℝ, 0 < t → t < 1 → 0 < betaPDF t) ∧
    ContinuousOn betaCDF (Set.Icc 0 1) ∧
    StrictMonoOn betaCDF (Set.Icc 0 1) ∧
    (∫ t in (0 : ℝ)..1, betaPDF t) = 1 := by
  have h0 : betaCDF 0 = 0 := by simp [betaCDF]
  have h1 : betaCDF 1 = 1 := by simp [betaCDF]
  have hderiv : ∀ t : ℝ, 0 < t → t < 1 → HasDerivAt betaCDF (betaPDF t) t := by
    intro t _ht0 ht1
    have h1mt : 1 - t ≠ 0 := by linarith
    have hpos : 0 < 1 - t := by linarith
    have hs_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t := Real.mul_self_sqrt hpos.le
    have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1 : ℝ) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x))
        ((1 / (2 * Real.sqrt (1 - t))) * (0 - 1 : ℝ)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_sqrt h1mt) hd_sub
    have hd_prod1 : HasDerivAt (fun x : ℝ => (1 - x) * Real.sqrt (1 - x))
        ((0 - 1 : ℝ) * Real.sqrt (1 - t) + (1 - t) * ((1 / (2 * Real.sqrt (1 - t))) * (0 - 1 : ℝ))) t :=
      hd_sub.mul hd_sqrt
    have hlin_c : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * x) ((3 / 2 : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
    have hd_lin : HasDerivAt (fun x : ℝ => 1 + (3 / 2 : ℝ) * x) (0 + (3 / 2 : ℝ) * 1) t :=
      (hasDerivAt_const t (1 : ℝ)).add hlin_c
    have hd_prod2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.sqrt (1 - x) * (1 + (3 / 2 : ℝ) * x))
        ((((0 - 1 : ℝ) * Real.sqrt (1 - t) + (1 - t) * ((1 / (2 * Real.sqrt (1 - t))) * (0 - 1 : ℝ))) *
          (1 + (3 / 2 : ℝ) * t)) +
          ((1 - t) * Real.sqrt (1 - t)) * (0 + (3 / 2 : ℝ) * 1)) t :=
      hd_prod1.mul hd_lin
    have hd_final : HasDerivAt betaCDF
        (0 - ((((0 - 1 : ℝ) * Real.sqrt (1 - t) + (1 - t) * ((1 / (2 * Real.sqrt (1 - t))) * (0 - 1 : ℝ))) *
          (1 + (3 / 2 : ℝ) * t)) +
          ((1 - t) * Real.sqrt (1 - t)) * (0 + (3 / 2 : ℝ) * 1))) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hd_prod2
    convert hd_final using 1
    unfold betaPDF
    field_simp [hs_pos.ne']
    nlinarith [hsq]
  have hpdf_pos : ∀ t : ℝ, 0 < t → t < 1 → 0 < betaPDF t := by
    intro t ht0 ht1
    unfold betaPDF
    have hs : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hcont_cdf : Continuous betaCDF := by
    unfold betaCDF
    fun_prop
  have hcont_pdf : Continuous betaPDF := by
    unfold betaPDF
    fun_prop
  have hstrict : StrictMonoOn betaCDF (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hcont_cdf.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx.1 hx.2).deriv]
    exact hpdf_pos x hx.1 hx.2
  have hint : (∫ t in (0 : ℝ)..1, betaPDF t) = 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1)
      (by norm_num) hcont_cdf.continuousOn
      (fun x hx => hderiv x hx.1 hx.2)
      (hcont_pdf.intervalIntegrable 0 1)
    rw [hftc, h1, h0, sub_zero]
  exact ⟨h0, h1, hderiv, hpdf_pos, hcont_cdf.continuousOn, hstrict, hint⟩

/-! ### Part 5: Quaternionic Order Gap and Monotone Fiber-Restriction Lyapunov Arrow -/

/-- **Quaternionic Order-Dependence Gap & Monotone Fiber-Restriction Lyapunov Inequality**
(`thm:path_dependence_arrow`, `thm:algebraic_arrow_of_time`, `eq:quat_order_gap`, `eq:fiber_lyapunov`):
1. For any two quaternions `q1, q2` with vector parts `v1, v2`, the squared norm of their
   commutator equals `4` times the squared 3D cross-product norm:
   `|q1 q2 - q2 q1|^2 = 4 |v1 × v2|^2`, vanishing iff `v1` and `v2` are collinear.
2. For positive nested fiber measures `0 < μ_k ≤ μ_{k-1}`, the fiber entropy increment
   `ΔS_fib = log μ_k - log μ_{k-1} = log(μ_k / μ_{k-1})` satisfies `ΔS_fib ≤ 0`, with
   strict inequality `ΔS_fib < 0` whenever `μ_k < μ_{k-1}` (strict fiber restriction). -/
theorem quat_order_gap_and_fiber_lyapunov (q1 q2 : Quat) {mu_prev mu_cur : ℝ}
    (hcur : 0 < mu_cur) (hle : mu_cur ≤ mu_prev) :
    let d := q1 * q2 - q2 * q1
    let cx := q1.imJ * q2.imK - q1.imK * q2.imJ
    let cy := q1.imK * q2.imI - q1.imI * q2.imK
    let cz := q1.imI * q2.imJ - q1.imJ * q2.imI
    (d.re ^ 2 + d.imI ^ 2 + d.imJ ^ 2 + d.imK ^ 2 = 4 * (cx ^ 2 + cy ^ 2 + cz ^ 2)) ∧
    Real.log (mu_cur / mu_prev) = Real.log mu_cur - Real.log mu_prev ∧
    Real.log (mu_cur / mu_prev) ≤ 0 ∧
    (mu_cur < mu_prev → Real.log (mu_cur / mu_prev) < 0) := by
  have hprev : 0 < mu_prev := lt_of_lt_of_le hcur hle
  refine ⟨?_, Real.log_div hcur.ne' hprev.ne', ?_, ?_⟩
  · simp; ring
  · exact Real.log_nonpos (div_nonneg hcur.le hprev.le) ((div_le_one hprev).mpr hle)
  · intro hlt
    exact Real.log_neg (div_pos hcur hprev) ((div_lt_one hprev).mpr hlt)

/-! ### Part 6: MIMO-LTI `ℂ ⊗_ℝ ℍ ≅ M₂(ℂ)` Isomorphism, Intrinsic `ℍ₀` Fourier Commutation, & `𝕆` Obstruction -/

/-- Intrinsic right-phase Fourier exponential `e^{θ J}(ψ) = cos(θ) ψ + sin(θ) J(ψ)`
on `ℍ₀` with `J(ψ) = -ψ e₃` (`rem:lti_mimo_quat`, `cor:fourier_convolution_obstruction`). -/
noncomputable def quatExpJ (θ : ℝ) (ψ : Quat) : Quat :=
  Real.cos θ • ψ + Real.sin θ • quatJ ψ

/-- Multiplication on complexified quaternions `ℂ ⊗_ℝ ℍ ≃ ℍ × ℍ` (`(a, b) = a + i b`). -/
def quatCMul (p q : Quat × Quat) : Quat × Quat :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Explicit `ℂ`-algebra isomorphism `Φ : ℂ ⊗_ℝ ℍ → M₂(ℂ)` mapping
`q_R + i q_I ↦ (q_0) I₂ - i q_1 σ₁ - i q_2 σ₂ - i q_3 σ₃` on `Fin 2 × Fin 2`. -/
def quatCToMat2C (p : Quat × Quat) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z0 : ℂ := ⟨p.1.re, p.2.re⟩
  let z1 : ℂ := ⟨p.1.imI, p.2.imI⟩
  let z2 : ℂ := ⟨p.1.imJ, p.2.imJ⟩
  let z3 : ℂ := ⟨p.1.imK, p.2.imK⟩
  !![z0 - Complex.I * z3, -z2 - Complex.I * z1;
     z2 - Complex.I * z1,  z0 + Complex.I * z3]

/-- Explicit inverse `Φ⁻¹ : M₂(ℂ) → ℂ ⊗_ℝ ℍ`. -/
noncomputable def mat2CToQuatC (M : Matrix (Fin 2) (Fin 2) ℂ) : Quat × Quat :=
  let z0 : ℂ := (M 0 0 + M 1 1) / 2
  let z3 : ℂ := Complex.I * (M 0 0 - M 1 1) / 2
  let z2 : ℂ := (M 1 0 - M 0 1) / 2
  let z1 : ℂ := Complex.I * (M 0 1 + M 1 0) / 2
  (⟨z0.re, z1.re, z2.re, z3.re⟩, ⟨z0.im, z1.im, z2.im, z3.im⟩)

/-- Multiplication on complexified octonions `ℂ ⊗_ℝ 𝕆 ≃ 𝕆 × 𝕆` (`(a, b) = a + i b`). -/
def octCMul (p q : Oct × Oct) : Oct × Oct :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- **MIMO-LTI `ℂ ⊗_ℝ ℍ ≅ M₂(ℂ)` Isomorphism, Intrinsic `ℍ₀` Fourier-Convolution Commutation,
and Octonionic Intrinsic-Fourier & Complexification Obstructions**
(`rem:lti_mimo_quat`, `cor:fourier_convolution_obstruction`):
1. `quatCToMat2C` is a two-sided multiplicative, unital bijection `ℂ ⊗_ℝ ℍ ≃ M₂(ℂ)`
   (grounding `M_{2^n}(ℂ) ≅ M₂(ℂ)^{⊗_ℂ n} ≅ ℂ ⊗_ℝ ℍ^{⊗_ℝ n}`).
2. On `ℍ₀`, `quatExpJ` satisfies the exact additive phase-group law
   `quatExpJ (θ₁ + θ₂) = quatExpJ θ₁ ∘ quatExpJ θ₂` and commutes with every left
   multiplication `L_a`: `quatExpJ θ (a * ψ) = a * quatExpJ θ ψ` (yielding the exact
   non-commutative MIMO-LTI Fourier convolution theorem `F_J[L_H * ψ] = L_H_hat F_J[ψ]`).
3. On `𝕆`, no real linear complex structure `J` (`J² = -Id₈`) makes the intrinsic
   Fourier exponential `x ↦ cos(θ) x + sin(θ) J(x)` commute with all left octonionic
   multiplications `L_u`, while externally complexifying to `ℂ ⊗_ℝ 𝕆` leaves the Hurwitz
   division algebras via the explicit zero divisor `(1 + i ⊗ e₁)(1 - i ⊗ e₁) = 0`. -/
theorem quat_lti_fourier_vs_oct_obstruction :
    (quatCToMat2C (1, 0) = (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ p q : Quat × Quat, quatCToMat2C (quatCMul p q) = quatCToMat2C p * quatCToMat2C q) ∧
    (∀ p : Quat × Quat, mat2CToQuatC (quatCToMat2C p) = p) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, quatCToMat2C (mat2CToQuatC M) = M) ∧
    (∀ θ₁ θ₂ : ℝ, ∀ ψ : Quat, quatExpJ (θ₁ + θ₂) ψ = quatExpJ θ₁ (quatExpJ θ₂ ψ)) ∧
    (∀ θ : ℝ, ∀ a ψ : Quat, quatExpJ θ (a * ψ) = a * quatExpJ θ ψ) ∧
    (¬ ∃ J : Oct →ₗ[ℝ] Oct,
      J.comp J = -LinearMap.id ∧
      ∀ θ : ℝ, ∀ u x : Oct,
        Real.cos θ • (u * x) + Real.sin θ • J (u * x) =
          u * (Real.cos θ • x + Real.sin θ • J x)) ∧
    (octCMul ((1 : Oct), Oct.oe1) ((1 : Oct), -Oct.oe1) = (0, 0) ∧
      ((1 : Oct), Oct.oe1) ≠ (0, 0) ∧ ((1 : Oct), -Oct.oe1) ≠ (0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [quatCToMat2C]
  · intro p q
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [quatCToMat2C, quatCMul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro p
    rcases p with ⟨p1, p2⟩
    apply Prod.ext <;> apply QuaternionAlgebra.ext <;> simp [mat2CToQuatC, quatCToMat2C]
    ring
  · intro M
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [quatCToMat2C, mat2CToQuatC] <;> ring
  · intro θ₁ θ₂ ψ
    apply QuaternionAlgebra.ext <;>
      simp [quatExpJ, quatJ, e3, Real.cos_add, Real.sin_add] <;> ring
  · intro θ a ψ
    apply QuaternionAlgebra.ext <;>
      simp [quatExpJ, quatJ, e3] <;> ring
  · rintro ⟨J, hsq, hcomm⟩
    apply Oct.no_commuting_complex_structure
    refine ⟨J, hsq, ?_⟩
    intro u
    apply LinearMap.ext
    intro x
    have hpi := hcomm (Real.pi / 2) u x
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two] at hpi
    exact hpi
  · refine ⟨?_, ?_, ?_⟩
    · apply Prod.ext <;>
        (ext <;> simp [octCMul, Oct.oe1])
    · intro h
      have h0 := congr_arg (fun p : Oct × Oct => p.1.c0) h
      simp at h0
    · intro h
      have h0 := congr_arg (fun p : Oct × Oct => p.1.c0) h
      simp at h0

end OctonionicReality
