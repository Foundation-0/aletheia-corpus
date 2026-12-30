import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix

variable {g : ℕ}

private lemma exists_int_div_of_den_dvd (q : ℚ) (D : ℕ) (hD0 : 0 < D) (hD : q.den ∣ D) :
    ∃ z : ℤ, (q : ℂ) = z / D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by
      rintro rfl
      simp at hD0
    exact_mod_cast this
  refine ⟨q.num * m, ?_⟩
  rw [Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ hm]

private lemma spR_mulVec_eq_add (L : ℕ) (hL : 0 < L) (γ : Sp g) (hγ : Cong (4 * L ^ 2) γ.1 1)
    (y : NN g → ℤ) : ∃ k : NN g → ℤ,
      spR ℂ γ *ᵥ (fun i => (y i : ℂ) / L) = fun i => (y i : ℂ) / L + 2 * L * k i := by
  choose E hE using hγ
  refine ⟨fun i => 2 * ∑ j, E i j * y j, ?_⟩
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext i
  have hγij : ∀ j, ((γ.1 i j : ℤ) : ℂ) = (1 : Mat g ℂ) i j + 4 * (L : ℂ) ^ 2 * E i j := by
    intro j
    have h := hE i j
    rw [Matrix.sub_apply, sub_eq_iff_eq_add] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  simp only [spR, Matrix.mulVec, dotProduct, Matrix.map_apply, hγij, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

private lemma theta_and_firstMoment_congruence_invariant (m1a : M1a) (τ : Pt g) (L : ℕ) (hL : 0 < L) (γ : Sp g)
    (hγ : Cong (4 * L ^ 2) γ.1 1) (y : NN g → ℂ) (hy : ∀ i, ∃ z : ℤ, y i = z / L) :
    thC τ (spR ℂ γ *ᵥ y) = thC τ y ∧ thetaFirstMoment τ (spR ℂ γ *ᵥ y) = thetaFirstMoment τ y := by
  choose z hz using hy
  have hy' : y = fun i => (z i : ℂ) / L := funext hz
  obtain ⟨k, hk⟩ := spR_mulVec_eq_add L hL γ hγ z
  rw [hy', hk]
  exact m1a g L τ z k hL

private def symplecticNeg (γ : Sp g) : Sp g :=
  ⟨-γ.1, by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact SymplecticGroup.mem_iff.mp γ.2⟩

private lemma inv_neg_matrix (Y : Pt g) : (-Y)⁻¹ = -Y⁻¹ := by
  by_cases h : IsUnit Y.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul Y h]
  · have h' : ¬IsUnit (-Y).det := by
      rw [Matrix.det_neg]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

private lemma den_symplecticNeg (γ : Sp g) (τ : Pt g) : den (symplecticNeg γ).1 τ = -den γ.1 τ := by
  simp only [den, symplecticNeg]
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Finset.sum_neg_distrib]
  ring

private lemma actV_symplecticNeg (γ : Sp g) (v : SymmetricCoordinateSpace g) : actV (symplecticNeg γ) v = actV γ v := by
  have hnum : ((symplecticNeg γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v +
      ((symplecticNeg γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      -((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) := by
    simp only [symplecticNeg]
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Finset.sum_neg_distrib]
    ring
  simp only [actV, act]
  rw [hnum, den_symplecticNeg, inv_neg_matrix, neg_mul_neg]

theorem firstMomentMatrixImplication_holds : FirstMomentMatrixImplication := by
  intro m0b m0c m1a m1b m1c g y₀ v1 hv1 hth
  obtain ⟨ys, hys⟩ := m1c g v1 hv1 ⟨y₀, hth⟩
  set L₀ : ℕ := (∏ i, (y₀ i).den) * ∏ a, ∏ i, (ys a i).den with hL₀
  have hL₀pos : 0 < L₀ := Nat.mul_pos (Finset.prod_pos fun i _ => (y₀ i).den_pos)
    (Finset.prod_pos fun a _ => Finset.prod_pos fun i _ => (ys a i).den_pos)
  have hy₀ : ∀ i, ∃ z : ℤ, ((y₀ i : ℚ) : ℂ) = z / L₀ := fun i =>
    exists_int_div_of_den_dvd _ _ hL₀pos
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (y₀ i).den) (Finset.mem_univ i)) _)
  have hys' : ∀ a i, ∃ z : ℤ, ((ys a i : ℚ) : ℂ) = z / L₀ := fun a i =>
    exists_int_div_of_den_dvd _ _ hL₀pos (dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun i => (ys a i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ i, (ys a i).den) (Finset.mem_univ a))) _)
  let W : SymmetricCoordinateSpace g → Pt g := fun v => of fun j a => thetaFirstMoment (sym v) (fun i => (ys a i : ℂ)) j
  have core : ∀ γ : Sp g, Cong (4 * L₀ ^ 2) γ.1 1 → ∀ v ∈ HS g,
      th (sym v) y₀ • W (actV γ v) = th (sym (actV γ v)) y₀ • (den γ.1 (sym v) * W v) := by
    intro γ hγ v hv
    have h4 : Cong 4 γ.1 1 := fun i j =>
      (Int.natCast_dvd_natCast.mpr (Dvd.intro (L₀ ^ 2) rfl)).trans (hγ i j)
    obtain ⟨κ, -, hκ⟩ := m1b g γ h4 v hv
    have hθ : th (sym v) y₀ = κ * th (sym (actV γ v)) y₀ := by
      rw [(m0b g).1, (m0b g).1, (hκ _).1, (theta_and_firstMoment_congruence_invariant m1a _ L₀ hL₀pos γ hγ _ hy₀).1]
    have hW : den γ.1 (sym v) * W v = κ • W (actV γ v) := by
      ext j a
      have h := congrFun (hκ fun i => (ys a i : ℂ)).2 j
      rw [(theta_and_firstMoment_congruence_invariant m1a _ L₀ hL₀pos γ hγ _ (hys' a)).2] at h
      simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [hW, hθ, smul_smul, mul_comm]
  refine ⟨2 * L₀ ^ 2, W, by positivity, fun i j => (m0c g (ys j)).2 i, hys, ?_⟩
  intro γ hγ
  have h2 : 2 * (2 * L₀ ^ 2) = 4 * L₀ ^ 2 := by ring
  rw [h2] at hγ
  rcases hγ with hγ | hγ
  · exact ⟨1, one_pow 2, fun v hv => by rw [one_mul]; exact core γ hγ v hv⟩
  · refine ⟨-1, by norm_num, fun v hv => ?_⟩
    have hneg : Cong (4 * L₀ ^ 2) (symplecticNeg γ).1 1 := fun i j => by
      have h := dvd_neg.mpr (hγ i j)
      convert h using 1
      simp only [symplecticNeg, Matrix.sub_apply, Matrix.neg_apply]
      ring
    have h := core (symplecticNeg γ) hneg v hv
    rw [actV_symplecticNeg, den_symplecticNeg] at h
    rw [h, Matrix.neg_mul, smul_neg, neg_one_mul, neg_smul]

end SiegelZilberPink.AxSchanuelOnArc
