import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements
import ZilberPink.ModularCurves.JInvariant.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

open scoped MatrixGroups

namespace LieBracketBasis

noncomputable section

def complexPush (g : SL(2, ℤ)) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![p 0 * (g 0 0 : ℂ) ^ 2 - p 1 * (g 0 0 : ℂ) * (g 0 1 : ℂ) + p 2 * (g 0 1 : ℂ) ^ 2,
    -2 * p 0 * (g 0 0 : ℂ) * (g 1 0 : ℂ) + p 1 * ((g 0 0 : ℂ) * (g 1 1 : ℂ) + (g 0 1 : ℂ) * (g 1 0 : ℂ))
      - 2 * p 2 * (g 0 1 : ℂ) * (g 1 1 : ℂ),
    p 0 * (g 1 0 : ℂ) ^ 2 - p 1 * (g 1 0 : ℂ) * (g 1 1 : ℂ) + p 2 * (g 1 1 : ℂ) ^ 2]

def ratVectorToComplex (q : Fin 3 → ℚ) : Fin 3 → ℂ := fun j => (q j : ℂ)

theorem decomp (p : Fin 3 → ℂ) :
    p = p 0 • ratVectorToComplex ![1, 0, 0] + p 1 • ratVectorToComplex ![0, 1, 0] + p 2 • ratVectorToComplex ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [ratVectorToComplex]

theorem complexPush_ratVectorToComplex (g : SL(2, ℤ)) (q : Fin 3 → ℚ) : complexPush g (ratVectorToComplex q) = ratVectorToComplex (push g q) := by
  ext j; fin_cases j <;> simp [complexPush, push, ratVectorToComplex]

theorem complexPush_add (g : SL(2, ℤ)) (p q : Fin 3 → ℂ) : complexPush g (p + q) = complexPush g p + complexPush g q := by
  ext j; fin_cases j <;> simp [complexPush] <;> ring

theorem complexPush_smul (g : SL(2, ℤ)) (c : ℂ) (p : Fin 3 → ℂ) : complexPush g (c • p) = c • complexPush g p := by
  ext j; fin_cases j <;> simp [complexPush] <;> ring

theorem thetaC_add (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p q : Fin 3 → ℂ) :
    thetaC θ (p + q) = thetaC θ p + thetaC θ q := by
  ext j; simp [thetaC, Fin.sum_univ_three]; ring

theorem thetaC_smul (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (c : ℂ) (p : Fin 3 → ℂ) :
    thetaC θ (c • p) = c • thetaC θ p := by
  ext j; simp [thetaC, Fin.sum_univ_three]; ring

theorem thetaC_ratVectorToComplex (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (q : Fin 3 → ℚ) :
    thetaC θ (ratVectorToComplex q) = ratVectorToComplex (θ q) := by
  have hq : q = q 0 • Pi.single 0 1 + q 1 • Pi.single 1 1 + q 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  have hθ : θ q = q 0 • θ (Pi.single 0 1) + q 1 • θ (Pi.single 1 1) + q 2 • θ (Pi.single 2 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul]
  ext j
  rw [hθ]
  simp [thetaC, ratVectorToComplex, Fin.sum_univ_three]

theorem intertwine (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) (p : Fin 3 → ℂ) :
    thetaC θ (complexPush g p) = complexPush h (thetaC θ p) := by
  rw [decomp p]
  simp only [complexPush_add, complexPush_smul, thetaC_add, thetaC_smul, complexPush_ratVectorToComplex, thetaC_ratVectorToComplex, hyp]

theorem evalQuadratic_smul (c : ℂ) (p : Fin 3 → ℂ) (w : ℂ) : evalQuadratic (c • p) w = c * evalQuadratic p w := by
  simp [evalQuadratic]; ring

theorem det_c (g : SL(2, ℤ)) : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℂ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem denom_ne (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have hz' : 0 < z.im := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.zero_re] at hre
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact h1
    · linarith
  rw [hc, zero_mul, zero_add] at hre
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  have hd' : g 1 1 = 0 := by exact_mod_cast hre
  rw [hc', hd'] at hdet
  simp at hdet

theorem squareVector_mobius (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) :
    (![moebiusActionComplex g z ^ 2, -2 * moebiusActionComplex g z, 1] : Fin 3 → ℂ) =
      (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹ • complexPush g ![z ^ 2, -2 * z, 1] := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : moebiusActionComplex g z = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hz ⊢
  rw [hm]
  ext j; fin_cases j
  · simp only [complexPush, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta]
    field_simp
    ring
  · simp only [complexPush, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one]
    field_simp
    rw [hD]
    ring
  · simp only [complexPush, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk]
    field_simp
    rw [hD]
    ring

theorem evalQuadratic_complexPush_mobius (h : SL(2, ℤ)) (p : Fin 3 → ℂ) {w : ℂ}
    (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    evalQuadratic (complexPush h p) (moebiusActionComplex h w) * ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2 = evalQuadratic p w := by
  have hd := det_c h
  have e0 : ∀ Z : ℂ, evalQuadratic (complexPush h p) Z =
      p 0 * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) ^ 2 +
        p 1 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) +
          p 2 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) ^ 2 := by
    intro Z; simp [evalQuadratic, complexPush]; ring
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (h 1 0 : ℂ) * w + (h 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : moebiusActionComplex h w = ((h 0 0 : ℂ) * w + (h 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hw ⊢
  have e1 : (h 0 0 : ℂ) - (h 1 0 : ℂ) * moebiusActionComplex h w = 1 / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination hd
  have e2 : (h 1 1 : ℂ) * moebiusActionComplex h w - (h 0 1 : ℂ) = w / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination w * hd
  rw [e0, e1, e2]
  simp only [evalQuadratic]
  field_simp

theorem psi_transf (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) {z w : ℂ}
    (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    Psi θ (moebiusActionComplex g z) (moebiusActionComplex h w) * (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2 *
      ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2) = Psi θ z w := by
  unfold Psi
  rw [squareVector_mobius g hz, thetaC_smul, intertwine θ g h hyp, evalQuadratic_smul, ← evalQuadratic_complexPush_mobius h _ hw]
  field_simp

theorem delta_transf (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) :
    DeltaC (moebiusActionComplex g z) = ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 12 * DeltaC z := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  have h1 := ZilberPinkModularCurves.I.mobius_eq_coe_smul g τ
  have h2 := (ZilberPinkModularCurves.J.JInvariantExpansion.transf g τ).2
  rw [hτ] at h1 h2
  unfold DeltaC
  rw [h1, UpperHalfPlane.ofComplex_apply, ← hτ, UpperHalfPlane.ofComplex_apply, h2, hτ]

theorem five_e : I5e := by
  intro θ g h hyp z hz w hw
  have hgz := denom_ne g hz
  have hhw := denom_ne h hw
  have hP := psi_transf θ g h hyp hgz hhw
  unfold Phi
  rw [delta_transf g hz, delta_transf h hw, ← hP]
  ring

end

end LieBracketBasis

theorem I5e_holds : I5e := LieBracketBasis.five_e

end ZilberPinkModularCurves.I
