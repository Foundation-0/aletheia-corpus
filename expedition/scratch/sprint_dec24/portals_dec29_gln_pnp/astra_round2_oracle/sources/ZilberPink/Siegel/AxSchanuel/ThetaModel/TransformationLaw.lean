import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex

variable {g : ℕ}

private lemma exists_int_div {ι : Type} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ι → ℤ, ∀ i, y i = (z i : ℚ) / N := by
  have hp : 0 < ∏ j, (y j).den := Finset.prod_pos fun j _ => (y j).den_pos
  refine ⟨∏ j, (y j).den, hp, fun i => (y i).num * ((∏ j, (y j).den) / (y i).den : ℕ), fun i => ?_⟩
  obtain ⟨k, hk⟩ : (y i).den ∣ ∏ j, (y j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [hk] at hp ⊢
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hp)
  beta_reduce
  rw [Nat.mul_div_cancel_left k (y i).den_pos]
  push_cast
  rw [mul_div_mul_right _ _ hk0, Rat.num_div_den]

private lemma thC_transformation_law_rat (gal : GaloisMarkingComposition) (m0b : M0b) (γ : Sp g) (hγ : Cong 4 γ.1 1) (τ : Pt g)
    (hτ : τ ∈ siegel g) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : NN g → ℚ,
      thC τ (fun i => (y i : ℂ)) = κ * thC (act γ.1 τ) (spR ℂ γ *ᵥ fun i => (y i : ℂ)) := by
  obtain ⟨κ, hκ, hval⟩ := ((gal g).2 γ τ hτ (Or.inl hγ)).val
  refine ⟨κ, hκ, fun y => ?_⟩
  obtain ⟨N, hN, z, hz⟩ := exists_int_div y
  have h := hval N (2 * N ^ 2) (by positivity) dvd_rfl z
  rw [RingEquiv.refl_apply, (m0b g).1, (m0b g).1] at h
  convert h using 3
  · simp [hz]
  · funext i
    simp [hz, spR, mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

private lemma analyticAt_thC (m0b : M0b) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) (y : NN g → ℂ) :
    AnalyticAt ℂ (thC (sym v)) y :=
  ((m0b g).2 v hv y).1.comp (analyticAt_const.prod analyticAt_id)

private lemma spR_mul_J_mul_transpose (γ : Sp g) :
    spR ℂ γ * Matrix.J (Fin g) ℂ * (spR ℂ γ)ᵀ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite]
  rw [hJ] at h
  exact h

private lemma thetaFirstMoment_transformation (m0b : M0b) (γ : Sp g) {v v' : SymmetricCoordinateSpace g} (hv : v ∈ HS g) (hv' : v' ∈ HS g)
    (j : Pt g) (hP : spR ℂ γ * fromRows (sym v) (1 : Pt g) = fromRows (sym v') (1 : Pt g) * j)
    (κ : ℂ) (hth : ∀ y, thC (sym v) y = κ * thC (sym v') (spR ℂ γ *ᵥ y)) (y : NN g → ℂ) :
    j *ᵥ thetaFirstMoment (sym v) y = κ • thetaFirstMoment (sym v') (spR ℂ γ *ᵥ y) := by
  set A := spR ℂ γ with hA
  set Jc := Matrix.J (Fin g) ℂ with hJc
  let L : (NN g → ℂ) →L[ℂ] (NN g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ y, L y = A *ᵥ y := fun y => rfl
  have hd' : HasFDerivAt (thC (sym v')) (fderiv ℂ (thC (sym v')) (L y)) (L y) :=
    (analyticAt_thC m0b hv' (L y)).differentiableAt.hasFDerivAt
  have hder : ∀ η, fderiv ℂ (thC (sym v)) y η = κ * fderiv ℂ (thC (sym v')) (A *ᵥ y) (A *ᵥ η) := by
    intro η
    have hfun : thC (sym v) = fun y => κ * (thC (sym v') ∘ L) y := funext fun y => hth y
    rw [hfun, ((hd'.comp y L.hasFDerivAt).const_mul κ).fderiv]
    rfl
  set X := fromRows (sym v) (1 : Pt g) *ᵥ thetaFirstMoment (sym v) y + (thC (sym v) y / 2) • y with hX
  set X' := fromRows (sym v') (1 : Pt g) *ᵥ thetaFirstMoment (sym v') (A *ᵥ y) +
    (thC (sym v') (A *ᵥ y) / 2) • (A *ᵥ y) with hX'
  have hc : -(2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hJX : Jc *ᵥ X = κ • (Aᵀ *ᵥ (Jc *ᵥ X')) := by
    apply dotProduct_eq
    intro u
    have e := hder u
    rw [((m0b g).2 v hv y).2.2.1 u, ((m0b g).2 v' hv' (A *ᵥ y)).2.2.1 (A *ᵥ u)] at e
    have k1 : (Jc *ᵥ X) ⬝ᵥ u = u ⬝ᵥ (Jc *ᵥ X) := dotProduct_comm _ _
    have k2 : (κ • (Aᵀ *ᵥ (Jc *ᵥ X'))) ⬝ᵥ u = κ * ((A *ᵥ u) ⬝ᵥ (Jc *ᵥ X')) := by
      rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
    rw [k1, k2]
    rw [← hJc, ← hX, ← hX'] at e
    apply mul_left_cancel₀ hc
    rw [e]
    ring
  have hAX : A *ᵥ X = κ • X' := by
    have h := congrArg (fun Z => (A * Jc) *ᵥ Z) hJX
    simp only [mulVec_mulVec, mulVec_smul] at h
    have m1 : A * Jc * Jc = -A := by rw [mul_assoc, hJc, J_squared, mul_neg, mul_one]
    have m2 : A * Jc * (Aᵀ * Jc) = -1 := by rw [← mul_assoc, hA, hJc, spR_mul_J_mul_transpose, J_squared]
    rw [m1, m2, neg_mulVec, neg_mulVec, one_mulVec, smul_neg, neg_inj] at h
    exact h
  have hPw : fromRows (sym v') (1 : Pt g) *ᵥ (j *ᵥ thetaFirstMoment (sym v) y) =
      fromRows (sym v') (1 : Pt g) *ᵥ (κ • thetaFirstMoment (sym v') (A *ᵥ y)) := by
    rw [hX, hX', mulVec_add, mulVec_smul, smul_add, smul_smul, hth y, mul_div_assoc] at hAX
    rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, mulVec_smul]
    exact add_right_cancel hAX
  funext i
  have := congrFun hPw (Sum.inr i)
  simpa [fromRows_mulVec] using this

theorem thetaTransformationLawImplication_holds : ThetaTransformationLawImplication := by
  intro gal j2 j2g m0b m0d g γ hγ v hv
  obtain ⟨hden, hv', hP, -⟩ := (j2 g).2.2.2 γ v hv
  have hτ' : sym (actV γ v) = act γ.1 (sym v) := ((j2g g v).2 γ hden).2.1
  obtain ⟨κ, hκ, hrat⟩ := thC_transformation_law_rat gal m0b γ hγ (sym v) hv
  rw [← hτ'] at hrat
  let L : (NN g → ℂ) →L[ℂ] (NN g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (spR ℂ γ))
  have hL : ∀ y, L y = spR ℂ γ *ᵥ y := fun y => rfl
  have hth : ∀ y, thC (sym v) y = κ * thC (sym (actV γ v)) (spR ℂ γ *ᵥ y) := by
    have h0 := m0d (NN g) (fun y => thC (sym v) y - κ * thC (sym (actV γ v)) (L y))
      (fun y _ => (analyticAt_thC m0b hv y).sub
        (analyticAt_const.mul ((analyticAt_thC m0b hv' (L y)).comp (L.analyticAt y))))
      (fun y => by simp only [hL]; exact sub_eq_zero.mpr (hrat y))
    intro y
    simpa [hL, sub_eq_zero] using h0 y
  exact ⟨κ, hκ, fun y => ⟨hth y, thetaFirstMoment_transformation m0b γ hv hv' _ hP κ hth y⟩⟩

end SiegelZilberPink.AxSchanuelOnArc
