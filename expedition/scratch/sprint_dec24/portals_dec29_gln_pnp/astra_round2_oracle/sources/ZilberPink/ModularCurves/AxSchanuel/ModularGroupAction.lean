import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements
import ZilberPink.ModularCurves.AxSchanuel.ArcVectorField
import ZilberPink.ModularCurves.AxSchanuel.Subalgebras
import ZilberPink.ModularCurves.AxSchanuel.Brackets
import ZilberPink.ModularCurves.LocalBranches.UpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

open scoped MatrixGroups

namespace LieBracketBasis

theorem push_add (g : SL(2, ℤ)) (p q : Fin 3 → ℚ) : push g (p + q) = push g p + push g q := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem push_smul (g : SL(2, ℤ)) (t : ℚ) (p : Fin 3 → ℚ) : push g (t • p) = t • push g p := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem bracket_push_push (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) : br (push g p) (push g r) = push g (br p r) := by
  rw [bracket_push_eq_det_smul, det_q, one_smul]

theorem intertwine_all (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (hbr : ∀ p r, θ (br p r) = br (θ p) (θ r)) (g h : SL(2, ℤ))
    (e : ℚ) (he : e ≠ 0) (h0 : θ (push g ![e, 0, 0]) = push h (θ ![e, 0, 0]))
    (e' : ℚ) (he' : e' ≠ 0) (h2 : θ (push g ![0, 0, e']) = push h (θ ![0, 0, e'])) :
    ∀ p, θ (push g p) = push h (θ p) := by
  have hadd : ∀ p q, θ (push g p) = push h (θ p) → θ (push g q) = push h (θ q) →
      θ (push g (p + q)) = push h (θ (p + q)) := by
    intro p q hp hq
    rw [push_add, map_add, map_add, push_add, hp, hq]
  have hsmul : ∀ (t : ℚ) p, θ (push g p) = push h (θ p) →
      θ (push g (t • p)) = push h (θ (t • p)) := by
    intro t p hp
    rw [push_smul, map_smul, map_smul, push_smul, hp]
  have hbrS : ∀ p r, θ (push g p) = push h (θ p) → θ (push g r) = push h (θ r) →
      θ (push g (br p r)) = push h (θ (br p r)) := by
    intro p r hp hr
    rw [← bracket_push_push, hbr, hp, hr, hbr, bracket_push_push]
  have E0 : θ (push g ![1, 0, 0]) = push h (θ ![1, 0, 0]) := by
    have := hsmul e⁻¹ _ h0
    have ee : e⁻¹ • (![e, 0, 0] : Fin 3 → ℚ) = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [he]
    rwa [ee] at this
  have E2 : θ (push g ![0, 0, 1]) = push h (θ ![0, 0, 1]) := by
    have := hsmul e'⁻¹ _ h2
    have ee : e'⁻¹ • (![0, 0, e'] : Fin 3 → ℚ) = ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [he']
    rwa [ee] at this
  have E1 : θ (push g ![0, 1, 0]) = push h (θ ![0, 1, 0]) := by
    have := hsmul (1 / 2) _ (hbrS _ _ E0 E2)
    rwa [half_smul_bracket_e0_e2_eq_e1] at this
  exact all_of_basis (fun q => θ (push g q) = push h (θ q)) hadd hsmul E0 E1 E2

theorem good_congr {n : ℕ} (α0 : Piece n) {α α' : ℂ → Fin n → ℂ} (h : Good α0 α)
    (he : ∀ u ∈ UpperHalfPlaneSet₅, α u = α' u) : Good α0 α' := by
  intro F hF
  rw [← h F hF]
  constructor
  · intro H u hu
    rw [he u hu]
    exact H u hu
  · intro H u hu
    rw [← he u hu]
    exact H u hu

theorem mobius_mul_apply (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) : moebiusActionComplex (g * h) z = moebiusActionComplex g (moebiusActionComplex h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  rw [← hτ, ZilberPinkModularCurves.I.mobius_eq_coe_smul, ZilberPinkModularCurves.I.mobius_eq_coe_smul, ZilberPinkModularCurves.I.mobius_eq_coe_smul, mul_smul]

theorem arc_mul {n : ℕ} (γ γ1 : Fin n → SL(2, ℤ)) (P : Piece n) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) :
    act γ (arcOf γ1 P u) = arcOf (γ * γ1) P u := by
  funext k
  simp only [act, arcOf, Pi.mul_apply]
  rw [mobius_mul_apply _ _ (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu k)]

theorem five_d (h3d : I3d) : I5d := by
  intro n X i hi k hk _ θ hbr hθ γ hγ
  have from_arc : ∀ (γ1 : Fin n → SL(2, ℤ)) (P : Piece n), Over P X.C →
      Good X.α0 (arcOf γ1 P) →
      θ (push (γ i) (xiArc γ1 P X.S0 ⟨i, hi⟩)) = push (γ k) (θ (xiArc γ1 P X.S0 ⟨i, hi⟩)) := by
    intro γ1 P hP hg
    have hξ := arcVectorField_mem_holds n X γ1 P hP hg
    have hg' : Good X.α0 (arcOf (γ * γ1) P) :=
      good_congr _ (hγ _ hg) (fun u hu => arc_mul γ γ1 P hu)
    have hξ' := arcVectorField_mem_holds n X (γ * γ1) P hP hg'
    have e1 := hθ _ hξ
    have e2 := hθ _ hξ'
    rw [← push_xi γ γ1 P X.S0 ⟨k, hk⟩, ← push_xi γ γ1 P X.S0 ⟨i, hi⟩, e1] at e2
    exact e2.symm
  obtain ⟨⟨γ1, P1, hP1, hg1, e, he, hx1⟩, ⟨γ2, P2, hP2, hg2, e', he', hx2⟩⟩ := h3d n X i hi
  have h0 := from_arc γ1 P1 hP1 hg1
  have h2 := from_arc γ2 P2 hP2 hg2
  rw [hx1] at h0
  rw [hx2] at h2
  exact intertwine_all θ hbr (γ i) (γ k) e he.ne' h0 e' he'.ne' h2

end LieBracketBasis

theorem I5d_of_I3d (h : I3d) : I5d := LieBracketBasis.five_d h

end ZilberPinkModularCurves.I
