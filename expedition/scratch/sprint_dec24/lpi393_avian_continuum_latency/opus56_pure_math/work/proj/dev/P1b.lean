import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
open scoped Matrix
namespace AvianSync
abbrev V3 := Fin 3 → ℝ

/-! se(3) -/
/-- Lie bracket of se(3) on pairs (a, b), a dual to the spin, b dual to the heading. -/
def se3Bracket (x y : V3 × V3) : V3 × V3 :=
  (x.1 ⨯₃ y.1, x.1 ⨯₃ y.2 - y.1 ⨯₃ x.2)

theorem se3Bracket_skew (x y : V3 × V3) : se3Bracket x y = -se3Bracket y x := by
  ext k <;> fin_cases k <;> simp [se3Bracket, cross_apply] <;> ring

theorem se3Bracket_jacobi (x y z : V3 × V3) :
    se3Bracket x (se3Bracket y z) + se3Bracket y (se3Bracket z x)
      + se3Bracket z (se3Bracket x y) = 0 := by
  ext k <;> fin_cases k <;> simp [se3Bracket, cross_apply] <;> ring

/-- Lie-Poisson bracket at the state (s, v) of two observables with gradients
`(Fs, Fv)` and `(Gs, Gv)`. -/
def lpBracket (s v : V3) (F G : V3 × V3) : ℝ :=
  s ⬝ᵥ (se3Bracket F G).1 + v ⬝ᵥ (se3Bracket F G).2

/-- Hamiltonian vector field of an observable with gradient `(Hs, Hv)`. -/
def hamField (s v : V3) (H : V3 × V3) : V3 × V3 :=
  (H.1 ⨯₃ s + H.2 ⨯₃ v, H.1 ⨯₃ v)

theorem hamField_generates_bracket (s v : V3) (F H : V3 × V3) :
    lpBracket s v F H = F.1 ⬝ᵥ (hamField s v H).1 + F.2 ⬝ᵥ (hamField s v H).2 := by
  simp [lpBracket, hamField, se3Bracket, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

theorem lpBracket_skew (s v : V3) (F G : V3 × V3) :
    lpBracket s v F G = -lpBracket s v G F := by
  simp [lpBracket, se3Bracket, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

theorem reversible_power_zero (s v : V3) (H : V3 × V3) : lpBracket s v H H = 0 := by
  simp [lpBracket, se3Bracket, dotProduct]

/-- `|v|^2` (gradient `(0, 2v)`) and `s.v` (gradient `(v, s)`) are Casimirs. -/
theorem casimir_heading_norm (s v : V3) (F : V3 × V3) :
    lpBracket s v F (0, (2 : ℝ) • v) = 0 := by
  simp [lpBracket, se3Bracket, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

theorem casimir_spin_dot_heading (s v : V3) (F : V3 × V3) :
    lpBracket s v F (v, s) = 0 := by
  simp [lpBracket, se3Bracket, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- With `H = |s|^2/(2 chi) - v.h` the field is the undamped spin equation. -/
theorem hamField_is_ism (χ : ℝ) (s v h : V3) :
    hamField s v (χ⁻¹ • s, -h) = (v ⨯₃ h, χ⁻¹ • (s ⨯₃ v)) := by
  ext k <;> fin_cases k <;> simp [hamField, cross_apply] <;> ring

/-! Friction with bath energy -/
/-- Friction operator on covectors `(a, e)` of the fibre `(s, bath energy)`. -/
noncomputable def friction (η T χ : ℝ) (s : V3) (x : V3 × ℝ) : V3 × ℝ :=
  ((η * T) • (x.1 - (x.2 / χ) • s), -(η * T / χ) * (s ⬝ᵥ (x.1 - (x.2 / χ) • s)))

theorem friction_symm (η T χ : ℝ) (s : V3) (x y : V3 × ℝ) :
    y.1 ⬝ᵥ (friction η T χ s x).1 + y.2 * (friction η T χ s x).2
      = x.1 ⬝ᵥ (friction η T χ s y).1 + x.2 * (friction η T χ s y).2 := by
  simp [friction, dotProduct, Fin.sum_univ_three]
  ring

theorem friction_quadratic (η T χ : ℝ) (s : V3) (x : V3 × ℝ) :
    x.1 ⬝ᵥ (friction η T χ s x).1 + x.2 * (friction η T χ s x).2
      = η * T * ((x.1 - (x.2 / χ) • s) ⬝ᵥ (x.1 - (x.2 / χ) • s)) := by
  simp [friction, dotProduct, Fin.sum_univ_three]
  ring

theorem friction_psd {η T : ℝ} (hη : 0 ≤ η) (hT : 0 ≤ T) (χ : ℝ) (s : V3) (x : V3 × ℝ) :
    0 ≤ x.1 ⬝ᵥ (friction η T χ s x).1 + x.2 * (friction η T χ s x).2 := by
  rw [friction_quadratic]
  refine mul_nonneg (mul_nonneg hη hT) ?_
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg ((x.1 - (x.2 / χ) • s) 0),
    mul_self_nonneg ((x.1 - (x.2 / χ) • s) 1), mul_self_nonneg ((x.1 - (x.2 / χ) • s) 2)]

/-- Degeneracy: friction annihilates the gradient `(s/chi, 1)` of total energy. -/
theorem friction_energy_degenerate (η T χ : ℝ) (s : V3) :
    friction η T χ s (χ⁻¹ • s, 1) = 0 := by
  ext k
  · fin_cases k <;> simp [friction]
  · simp [friction]

/-- Friction applied to the entropy gradient `(0, 1/T)`. -/
theorem friction_entropy_drive (η χ : ℝ) {T : ℝ} (hT : T ≠ 0) (s : V3) :
    friction η T χ s (0, 1 / T) = (-(η / χ) • s, η / χ ^ 2 * (s ⬝ᵥ s)) := by
  ext k
  · fin_cases k <;> simp [friction] <;> field_simp
  · simp [friction, dotProduct, Fin.sum_univ_three]; field_simp; ring

/-- Without the bath coordinate the energy degeneracy fails away from rest. -/
theorem bare_friction_degenerate_iff {η χ : ℝ} (hη : η ≠ 0) (hχ : χ ≠ 0) (s : V3) :
    η • (χ⁻¹ • s) = 0 ↔ s = 0 := by
  simp [hη, hχ]

/-! No rotation from friction alone -/
section NoRot
variable {n : Type*} [Fintype n]

theorem gradient_flow_no_rotation {M H : Matrix n n ℝ} (hM : M.PosSemidef)
    (hH : H.IsSymm) {w : ℝ} (hw : 0 < w) {x : n → ℝ}
    (hx : (M * H) *ᵥ ((M * H) *ᵥ x) = -w • x) : x = 0 := by
  classical
  set z := H *ᵥ x with hz
  set y := M *ᵥ z with hy
  set u := H *ᵥ y with hu
  have hMu : M *ᵥ u = -w • x := by
    rw [hu, hy, hz]; simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hx
  have sym : ∀ {A : Matrix n n ℝ}, A.IsSymm → ∀ p q : n → ℝ,
      p ⬝ᵥ (A *ᵥ q) = q ⬝ᵥ (A *ᵥ p) := by
    intro A hA p q
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  have e1 : u ⬝ᵥ (M *ᵥ u) = -w * (z ⬝ᵥ (M *ᵥ z)) := by
    rw [hMu, dotProduct_smul, smul_eq_mul, hu, dotProduct_comm, sym hH x y, ← hz,
      dotProduct_comm, ← hy]
  have p1 : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by simpa using hM.dotProduct_mulVec_nonneg u
  have p2 : 0 ≤ z ⬝ᵥ (M *ᵥ z) := by simpa using hM.dotProduct_mulVec_nonneg z
  have e2 : u ⬝ᵥ (M *ᵥ u) = 0 := by nlinarith
  have e3 : M *ᵥ u = 0 := (hM.dotProduct_mulVec_zero_iff (x := u)).1 (by simpa using e2)
  rw [e3] at hMu
  have := smul_eq_zero.1 hMu.symm
  exact this.resolve_left (by linarith)

theorem no_magnetic_law_from_friction {M H : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosSemidef)
    (hH : H.IsSymm) {b : V3} (h : ∀ v : V3, v ⨯₃ b = -((M * H) *ᵥ v)) : b = 0 := by
  have hb : ∀ x : V3, b ⬝ᵥ x = 0 → 0 < b ⬝ᵥ b → x = 0 := by
    intro x hx hpos
    refine gradient_flow_no_rotation hM hH hpos (x := x) ?_
    have h1 : (M * H) *ᵥ x = -(x ⨯₃ b) := by rw [h x, neg_neg]
    rw [h1, Matrix.mulVec_neg]
    have h2 : (M * H) *ᵥ (x ⨯₃ b) = -((x ⨯₃ b) ⨯₃ b) := by rw [h (x ⨯₃ b), neg_neg]
    rw [h2, neg_neg]
    simp only [dotProduct, Fin.sum_univ_three] at hx
    ext k
    fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
    · linear_combination (b 0) * hx
    · linear_combination (b 1) * hx
    · linear_combination (b 2) * hx
  by_contra hne
  have hpos : 0 < b ⬝ᵥ b := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    simp only [Pi.zero_apply] at hi
    simp only [dotProduct]
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  have k0 := hb ![0, b 2, -b 1] (by simp [dotProduct, Fin.sum_univ_three]; ring) hpos
  have k1 := hb ![b 2, 0, -b 0] (by simp [dotProduct, Fin.sum_univ_three]; ring) hpos
  have a1 := congrFun k0 1; have a2 := congrFun k0 2; have a3 := congrFun k1 2
  simp at a1 a2 a3
  exact hne (by ext k; fin_cases k <;> simp [a1, a2, a3])

/-- The oscillator generator is not a gradient flow for any admissible friction. -/
theorem oscillator_not_gradient {K : ℝ} (hK : 0 < K) {M H : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hH : H.IsSymm) : !![0, 1; -K, 0] ≠ -(M * H) := by
  intro h
  have hMH : M * H = !![0, -1; K, 0] := by
    rw [← neg_neg (M * H), ← h]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have := gradient_flow_no_rotation hM hH hK (x := ![1, 0]) (by
    rw [hMH]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  simpa using congrFun this 0
end NoRot

/-! Planar reduction -/
theorem heading_deriv {θ : ℝ → ℝ} {ω t : ℝ} (h : HasDerivAt θ ω t) :
    HasDerivAt (fun t => (![Real.cos (θ t), Real.sin (θ t), 0] : V3))
      (![0, 0, ω] ⨯₃ ![Real.cos (θ t), Real.sin (θ t), 0]) t := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [cross_apply, mul_comm] using h.cos
  · simpa [cross_apply, mul_comm] using h.sin
  · simpa [cross_apply] using hasDerivAt_const t (0 : ℝ)

/-- Continuum torque in the plane: the quadratic gradient term drops out exactly. -/
theorem planar_torque_exact {θ θx : ℝ → ℝ} {θxx x : ℝ} (h1 : ∀ x, HasDerivAt θ (θx x) x)
    (h2 : HasDerivAt θx θxx x) :
    ∃ v' v'' : ℝ → V3,
      (∀ x, HasDerivAt (fun x => (![Real.cos (θ x), Real.sin (θ x), 0] : V3)) (v' x) x) ∧
      HasDerivAt v' (v'' x) x ∧
      (![Real.cos (θ x), Real.sin (θ x), 0] : V3) ⨯₃ v'' x = ![0, 0, θxx] := by
  refine ⟨fun x => ![-Real.sin (θ x) * θx x, Real.cos (θ x) * θx x, 0],
    fun y => ![-(Real.cos (θ y) * θx y) * θx y + -Real.sin (θ y) * θxx,
      -(Real.sin (θ y)) * θx y * θx y + Real.cos (θ y) * θxx, 0], ?_, ?_, ?_⟩
  · intro x
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa using (h1 x).cos
    · simpa using (h1 x).sin
    · simpa using hasDerivAt_const x (0 : ℝ)
  · rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa using ((h1 x).sin.neg).fun_mul h2
    · simpa using ((h1 x).cos).fun_mul h2
    · simpa using hasDerivAt_const x (0 : ℝ)
  · ext k
    fin_cases k <;> simp [cross_apply]
    linear_combination θxx * Real.sin_sq_add_cos_sq (θ x)

/-! Rational Poisson step -/
/-- Cayley rotation of `v` about the axis `a`. -/
noncomputable def cayley (a v : V3) : V3 :=
  v + (2 / (1 + a ⬝ᵥ a)) • (a ⨯₃ v + a ⨯₃ (a ⨯₃ v))

theorem cayley_den_pos (a : V3) : 0 < 1 + a ⬝ᵥ a := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]

theorem cayley_norm_sq (a v : V3) : cayley a v ⬝ᵥ cayley a v = v ⬝ᵥ v := by
  have h := (cayley_den_pos a).ne'
  simp only [cayley]
  set c := 2 / (1 + a ⬝ᵥ a) with hc
  have hc' : c * (1 + (a 0 * a 0 + a 1 * a 1 + a 2 * a 2)) = 2 := by
    rw [hc]
    simp only [dotProduct, Fin.sum_univ_three] at h ⊢
    field_simp
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  linear_combination (c * ((a 1 * v 2 - a 2 * v 1) ^ 2 + (a 2 * v 0 - a 0 * v 2) ^ 2
    + (a 0 * v 1 - a 1 * v 0) ^ 2)) * hc'

theorem cayley_axis_dot (a v : V3) : a ⬝ᵥ cayley a v = a ⬝ᵥ v := by
  simp [cayley, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

end AvianSync
