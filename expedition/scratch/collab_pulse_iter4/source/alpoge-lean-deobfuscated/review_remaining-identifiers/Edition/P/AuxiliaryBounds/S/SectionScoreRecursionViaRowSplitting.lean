/- Reading edition
Splits Fin (e+1) as a unit plus Fin e and uses the induced permutation matrices to bound
the Frobenius score of each successive section by the previous score, an evaluation-row
image, and a log error.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.G.GradedShiftSpanSaturation
public import P.Auxiliary.G.GradedProductCompatibility
public import P.Auxiliary.M.MatrixActionMembershipCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory
namespace SectionScoreRecursion
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def finSuccEquivUnitSum2 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv u := by rcases u with _ | j <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem equiv_matrix_mul_symm2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) : equivMatrix L σ * equivMatrix L σ.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, equivMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm k')]
  · by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · intro i _ hi
    have : σ.symm k' ≠ i := fun h' => hi h'.symm
    simp [this]
  · simp

omit [NumberField L] [IsGalois ℚ L] in
theorem equiv_matrix_symm_mul_incl_right (e : ℕ) :
    equivMatrix L (finSuccEquivUnitSum2 e).symm * (inclRight Unit (Fin e)).map (Int.castRingHom L) = LocalModels.shiftMatrix (1 : L) 0 e := by
  ext i j
  simp only [Matrix.mul_apply, equivMatrix, inclRight, Matrix.map_apply, LocalModels.shiftMatrix, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero =>
    simp [finSuccEquivUnitSum2]
    exact (ite_self _).symm
  | succ i =>
    simp [finSuccEquivUnitSum2]
    by_cases hij : j = i
    · subst hij; simp
    · have hIndexNe : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h').symm
      simp [hij, hIndexNe]

omit [NumberField L] [IsGalois ℚ L] in
theorem proj_left_mul_equiv_matrix (e : ℕ) :
    (projLeft Unit (Fin e)).map (Int.castRingHom L) * equivMatrix L (finSuccEquivUnitSum2 e) = LocalModels.evalRow ((0 : L), (1 : L)) (e + 1) := by
  ext u i
  simp only [Matrix.mul_apply, equivMatrix, projLeft, Matrix.map_apply, LocalModels.evalRow, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero => simp [finSuccEquivUnitSum2]
  | succ i => simp [finSuccEquivUnitSum2]

theorem generated_sections_of_finite_basic {k : ℕ} (E : h.ExpansionData k) (e : ℕ) : h.W.Generated (E.sectionSubmodule e) := by
  unfold LocalModels.Data2.sectionSubmodule
  exact LocalModels.Determinant2.generated_iInf fun v =>
    SubmoduleModel.Generated.map _ (LocalModels.FiltrationTheory2.generated_sigma_tensor2 fun _ => (E.fin v).2 _)

theorem score_succ_le_add_evalRow : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k), E.IsAdapted (0, 1) → ∀ e : ℕ,
    h.normalizedDegreeScore (E.sectionSubmodule (e + 1)) ≤ h.normalizedDegreeScore (E.sectionSubmodule e) + h.normalizedDegreeScore ((E.sectionSubmodule (e + 1)).map (LocalModels.evalRow ((0 : L), (1 : L)) (e + 1))) +
      c * ((e : ℝ) + 1) * Real.log (2 * ((e : ℝ) + 1)) := by
  refine ⟨1, zero_le_one, fun {k} E h₀ e => ?_⟩
  have hw := generated_sections_of_finite_basic h E (e + 1)
  set S := E.sectionSubmodule (e + 1) with hS
  set σ := finSuccEquivUnitSum2 e
  have hGenerated : h.W.Generated (S.map (equivMatrix L σ)) := SubmoduleModel.Generated.map _ hw
  have hExtension := h.toExt.score_projection_inclusion_bound (κ := Unit) (κ' := Fin e) (S.map (equivMatrix L σ)) hGenerated
  have hScoreEq : h.normalizedDegreeScore (S.map (equivMatrix L σ)) = h.normalizedDegreeScore S := h.toExt.score_map_equiv σ S hw
  have hMemNegOne : E.IsAdapted (0, -(1 : L)) := by
    refine ⟨by simp, fun v => ?_⟩
    have := h₀.2 v
    simp only [LocalModels.Data2.ratio_scalar_descends, mul_zero, zero_add, mul_one, mul_neg] at this ⊢
    exact neg_ne_zero.mpr this
  have hcomap : (S.map (equivMatrix L σ)).comap2 ((inclRight Unit (Fin e)).map (Int.castRingHom L)) = E.sectionSubmodule e := by
    rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (equiv_matrix_mul_symm2 σ)
      (by simpa using equiv_matrix_mul_symm2 (L := L) σ.symm), SubmoduleModel.Sub.comap_comap2,
      equiv_matrix_symm_mul_incl_right, hS]
    exact E.toData2.sections_comap_linear hMemNegOne e
  have hMapComp : (S.map (equivMatrix L σ)).map ((projLeft Unit (Fin e)).map (Int.castRingHom L)) =
      S.map (LocalModels.evalRow ((0 : L), (1 : L)) (e + 1)) := by
    rw [SubmoduleModel.Sub.map_map2, proj_left_mul_equiv_matrix]
  rw [hcomap, hMapComp, hScoreEq] at hExtension
  have hRatioNonneg : 0 ≤ h.A.tau2 (reg2 h.ω (toCoordPolynomial (projLeft Unit (Fin e)))) (h.e (Unit ⊕ Fin e) (S.map (equivMatrix L σ))) /
      Fintype.card h.D :=
    div_nonneg (GeneratedSubmoduleCone.tau_nonneg _ (h.generated_e _ hGenerated)) (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Unit ⊕ Fin e) : ℝ) = (e : ℝ) + 1 := by
    simp [Fintype.card_sum]; ring
  rw [hcard] at hExtension
  have he : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
  have hLogTwoLe : Real.log 2 ≤ Real.log (2 * ((e : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have := mul_le_mul_of_nonneg_left hLogTwoLe he
  nlinarith

end SectionScoreRecursion
end ZeroEstimates.Field
