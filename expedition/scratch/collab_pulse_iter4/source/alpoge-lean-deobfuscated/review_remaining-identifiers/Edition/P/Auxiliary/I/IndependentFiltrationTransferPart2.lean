/- Reading edition
Uses shifts along descending flags to construct transfers for independent families with
centered atomless filtrations and bounds the resulting changes in integrated step
dimension.
-/

module
public import P.Auxiliary.D.DescendingFlagShiftContraction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub MetricCone

namespace FiniteRankModel
section Classes
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def StepsIn (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

private theorem zero_smul_filtration (y : M.F) : (0 : ℝ≥0) • y = 0 := by
  rw [Filtration2.smul_eq_actOn, Filtration2.scale_zero, Filtration2.zero_eq_mk2]

theorem StepsIn.topPath (c : SubmoduleModel.Closed2 𝒲) : StepsIn 𝒲 0 := fun a => by
  rw [Filtration2.zero_step]
  split_ifs
  exacts [c.top_mem2 Unit, c.bot Unit]
theorem StepsIn.smul (c : SubmoduleModel.Closed2 𝒲) {y : M.F} (hy : StepsIn 𝒲 y) (t : ℝ≥0) : StepsIn 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul_filtration]
    exact StepsIn.topPath c
  · intro a
    rw [Filtration2.smul_step_of_ne_zero ht]
    exact hy _
theorem StepsIn.shift2 (C : M.DescendingFlag) (c : Fin C.n → ℝ) {y : M.F} (hy : StepsIn 𝒲 y) :
    StepsIn (C.gradedFamilies 𝒲) (C.shift2 c y) :=
  fun a => ⟨_, fun _ => hy _, C.step_shiftedGlue c y a⟩
theorem StepsIn.gradedFiltration (C : M.DescendingFlag) {y : M.F} (hy : StepsIn 𝒲 y) : StepsIn (C.gradedImages 𝒲) (C.gradedFiltration y) :=
  fun a => ⟨_, hy a, C.step_embed y a⟩

def DescendingFlag.UsesStepsOf (C : M.DescendingFlag) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem DescendingFlag.UsesStepsOf.mem_hom_iff_intertwines {C : M.DescendingFlag} {z : M.F} (hC : C.UsesStepsOf z) (c : SubmoduleModel.Closed2 𝒲) (hz : StepsIn 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.top_mem2 Unit, c.bot Unit, hz a]
theorem exists_step_chain_small_transform (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.DescendingFlag) (c : Fin C.n → ℝ), C.UsesStepsOf T ∧ norm2 (C.shift2 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hn⟩ := exists_chain_shiftedGlue_norm_le (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hn⟩
  rcases hC j with e | e | ⟨a, e⟩
  · exact .inl e
  · exact .inr (.inl e)
  rcases eq_or_ne ϱ 0 with rfl | hGammaLe10
  · rw [e, zero_smul_filtration, Filtration2.zero_step]
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl)]
  · exact .inr (.inr ⟨a / ϱ, by rw [e, Filtration2.smul_step_of_ne_zero hGammaLe10]⟩)

variable (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 otherFamily)
include h c c'
theorem Indep.box_add_assoc {x y z : M.F} (hx : StepsIn 𝒲 x) (hy : StepsIn 𝒲 y) (hz : StepsIn otherFamily z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine Filtration2.box_assoc_of_inf_sup_distrib fun s d t => le_of_eq ?_
  suffices key : (s.sup fun a => x.step a ⊓ y.step (d - a)) ∈ 𝒲 Unit ∧
      (s.sup fun a => x.step a ⊓ y.step (d - a)) ⊓ z.step t = s.sup fun a => x.step a ⊓ y.step (d - a) ⊓ z.step t from
    key.2
  induction s using Finset.induction_on with
  | empty => exact ⟨c.bot Unit, by simp⟩
  | insert b s _ ih =>
    have hb := c.inf _ (hx b) _ (hy (d - b))
    have e := h.sup_inf_pow_distrib c c' hb ih.1 (hz t)
    simp only [SubmoduleModel.Sub.pow_unit] at e
    simp only [Finset.sup_insert]
    exact ⟨c.sup _ hb _ ih.1, by rw [e, ih.2]⟩

variable {C : M.DescendingFlag} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem DescendingFlag.transform_box_of_indep (l : Fin C.n → ℝ) {y z : M.F} (hy : StepsIn 𝒲 y) (hz : StepsIn otherFamily z) :
    C.shift2 l (y ⊞₂ z) = C.shift2 l y ⊞₂ C.gradedFiltration z := by
  have e := C.shiftedGlue_add_of_inf_le l 0 fun j a b => DescendingFlag.inf_leading_le_leading_inf h c c' hC j (hy a) (hz b)
  rw [add_zero, DescendingFlag.zero_eq_flag_filtration] at e
  exact e.symm
theorem DescendingFlag.induced_map_box_of_indep {y z : M.F} (hy : StepsIn otherFamily y) (hz : StepsIn otherFamily z) :
    C.gradedFiltration (y ⊞₂ z) = C.gradedFiltration y ⊞₂ C.gradedFiltration z := by
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (fun a b => ?_) ?_).symm
  · rw [DescendingFlag.step_embed, DescendingFlag.step_embed, DescendingFlag.step_embed,
      ← DescendingFlag.gradedMap_inf h c c' hC (hy a) (hz b)]
    exact (C.gradedMap Unit).mono (Filtration2.inf_step_le_box_step_add y z a b)
  · rw [DescendingFlag.degree_embed, DescendingFlag.degree_embed, DescendingFlag.degree_embed, Filtration2.degree_box]
end Classes

section Degree
variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v) (C : M.DescendingFlag) (l : Fin C.n → ℝ)
include hm

theorem DescendingFlag.abs_offset_le_transform_norm {V : M.F} (hV : V.mean2 = 0) : |C.meanShiftOffset l| ≤ norm2 (C.shift2 l V) := by
  have e := Filtration2.abs_firstMoment_le_norm_of_mass_one (L := C.inducedMap.Sub Unit) (C.graded_mass_eq.trans hm) (C.shift2 l V)
  rwa [C.degree_shiftedGlue, hV, zero_sub, abs_neg] at e

include hWitness
theorem DescendingFlag.matrix_value_transform_eq_sub (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => C.shift2 l (y i)) β = integratedStepDimension v (fun i => C.gradedFiltration (y i)) β - Fintype.card ρ * C.meanShiftOffset l := by
  have hg : C.inducedMap.mass2 = 1 := C.graded_mass_eq.trans hm
  have e₁ : ∀ i, C.shift2 l 0 ⊞₂ C.gradedFiltration (y i) = C.shift2 l (y i) := fun i => by
    rw [← C.zero_eq_flag_filtration, C.shiftedGlue_zero_add, add_zero]
  have e₂ : ∀ i, C.shift2 (-l) 0 ⊞₂ C.shift2 l (y i) = C.gradedFiltration (y i) := fun i => by
    rw [C.shiftedGlue_zero_add, neg_add_cancel, C.zero_eq_flag_filtration]
  have m₁ : (C.shift2 l 0).mean2 = -C.meanShiftOffset l := by rw [C.degree_shiftedGlue, Filtration2.first_moment_eq_zero2, zero_sub]
  have m₂ : (C.shift2 (-l) 0).mean2 = C.meanShiftOffset l := by
    rw [C.degree_shiftedGlue, Filtration2.first_moment_eq_zero2, zero_sub, DescendingFlag.meanShiftOffset, DescendingFlag.meanShiftOffset]
    simp [Finset.sum_neg_distrib]
  have u₁ := profileIntegral_add_left_le hg hWitness (C.shift2 l 0) (fun i => C.gradedFiltration (y i)) β
  have hShiftedFamily := profileIntegral_add_left_le hg hWitness (C.shift2 (-l) 0) (fun i => C.shift2 l (y i)) β
  simp only [e₁, e₂, m₁, m₂] at u₁ hShiftedFamily
  linarith

variable {η : ℝ} (hη : |C.meanShiftOffset l| ≤ η)
include hη
theorem DescendingFlag.matrix_value_transform_le (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => C.shift2 l (y i)) β ≤ integratedStepDimension v y β + Fintype.card ρ * η := by
  rw [DescendingFlag.matrix_value_transform_eq_sub hm hWitness C l y β]
  have e₁ : integratedStepDimension v (fun i => C.gradedFiltration (y i)) β ≤ integratedStepDimension v y β := profileIntegral_toFiltration_le hm hWitness C.pushforward2 y β
  have e₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [mul_neg] at e₂
  linarith
theorem DescendingFlag.matrix_value_transform_lower_bound {T : M.F} (hT : T.mean2 = 0) (hInPolar : ∀ a, T.extendedGroupLaw {a} = 0) (hC : C.UsesStepsOf T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ integratedStepDimension v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ integratedStepDimension v (fun i => C.shift2 l (y i)) β := by
  have e₁ : L ≤ integratedStepDimension v (fun i => C.gradedFiltration (y i)) β := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨τ, hτ⟩ := (eventually_scaled_le_graded hm hWitness hT hInPolar C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have e₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [DescendingFlag.matrix_value_transform_eq_sub hm hWitness C l y β]
  linarith
end Degree

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure IndependentTransfer (𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : FiniteRankModel.{u} K
  mass : N.mass2 = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  targetSteps2 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : SubmoduleModel.Closed2 𝒱
  closed' : SubmoduleModel.Closed2 targetSteps2
  indep : N.Indep 𝒱 targetSteps2
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, StepsIn 𝒲 y → StepsIn 𝒱 (G y)
  steps' : ∀ y, StepsIn otherFamily y → StepsIn targetSteps2 (G' y)
  small : norm2 (G (ϱ • T)) ≤ η
  target_small : norm2 (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, HasStandardBasisColumns v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepsIn 𝒲 (y i)) → (∀ i, StepsIn otherFamily (y' i)) →
      integratedStepDimension v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ integratedStepDimension v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, HasStandardBasisColumns v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepsIn 𝒲 (y i)) → (∀ i, StepsIn otherFamily (y' i)) →
      (∀ (σ : ℝ≥0) i, StepsIn otherFamily (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ integratedStepDimension v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ integratedStepDimension v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem nonempty_independentTransfer (hm : M.mass2 = 1) (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 otherFamily) {T T' : M.F}
    (hT : StepsIn 𝒲 T) (hT' : StepsIn otherFamily T') (m₀ : T.mean2 = 0) (m₀' : T'.mean2 = 0) (hInPolar : ∀ a, T.extendedGroupLaw {a} = 0)
    (na' : ∀ a, T'.extendedGroupLaw {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (IndependentTransfer 𝒲 otherFamily T T' ϱ η) := by
  obtain ⟨C, l, hC, hn⟩ := exists_step_chain_small_transform T ϱ hη
  have hCAtT := hC.mem_hom_iff_intertwines c hT
  have hg : C.inducedMap.mass2 = 1 := C.graded_mass_eq.trans hm
  have cc := DescendingFlag.closed_gradedFamilies c hCAtT
  have cg := DescendingFlag.closed_gradedImages h c c' hCAtT
  have hIndepComponents : C.inducedMap.Indep (C.gradedFamilies 𝒲) (C.gradedImages otherFamily) := DescendingFlag.indep_gradedFamilies_gradedImages h c hCAtT
  have hi : C.inducedMap.Indep (C.gradedImages otherFamily) (C.gradedFamilies 𝒲) := hIndepComponents.symm
  have hl : |C.meanShiftOffset l| ≤ η :=
    (DescendingFlag.abs_offset_le_transform_norm hm C l (by rw [Filtration2.degree_smul, m₀, mul_zero])).trans hn
  obtain ⟨D, l', hD, hn'⟩ := exists_step_chain_small_transform (C.gradedFiltration T') ϱ hη
  have hDAtT := hD.mem_hom_iff_intertwines cg (hT'.gradedFiltration C)
  have hl' : |D.meanShiftOffset l'| ≤ η :=
    (DescendingFlag.abs_offset_le_transform_norm hg D l' (by rw [Filtration2.degree_smul, DescendingFlag.degree_embed, m₀', mul_zero])).trans hn'
  have hf : ∀ {y y' : M.F}, StepsIn 𝒲 y → StepsIn otherFamily y' →
      D.gradedFiltration (C.shift2 l y) ⊞₂ D.shift2 l' (C.gradedFiltration y') = D.shift2 l' (C.shift2 l (y ⊞₂ y')) := fun hy hy' => by
    rw [DescendingFlag.transform_box_of_indep h c c' hCAtT l hy hy', box_comm (C.shift2 l _),
      DescendingFlag.transform_box_of_indep hi cg cc hDAtT l' (hy'.gradedFiltration C) (hy.shift2 C l), box_comm]
  have hj : D.inducedMap.Indep (D.gradedFamilies (C.gradedImages otherFamily)) (D.gradedImages (C.gradedFamilies 𝒲)) := DescendingFlag.indep_gradedFamilies_gradedImages hi cg hDAtT
  refine ⟨⟨D.inducedMap, (DescendingFlag.graded_mass_eq D).trans hg, D.gradedImages (C.gradedFamilies 𝒲), D.gradedFamilies (C.gradedImages otherFamily),
    DescendingFlag.closed_gradedImages hi cg cc hDAtT, DescendingFlag.closed_gradedFamilies cg hDAtT, hj.symm,
    fun y => D.gradedFiltration (C.shift2 l y), fun y => D.shift2 l' (C.gradedFiltration y), fun y hy => (hy.shift2 C l).gradedFiltration D,
    fun y hy => (hy.gradedFiltration C).shift2 D l', (DescendingFlag.norm_embed D _).trans_le hn, ?_, ?_, ?_⟩⟩
  · show norm2 (D.shift2 l' (C.gradedFiltration (ϱ • T'))) ≤ η
    rwa [DescendingFlag.embed_smul]
  · intro ρ κ _ _ _ v hWitness y y' β hy hy'
    show integratedStepDimension v (fun i => D.gradedFiltration (C.shift2 l (y i)) ⊞₂ D.shift2 l' (C.gradedFiltration (y' i))) β ≤ _
    simp only [hf (hy _) (hy' _)]
    have e₁ := DescendingFlag.matrix_value_transform_le hg hWitness D l' hl' (fun i => C.shift2 l (y i ⊞₂ y' i)) β
    have e₂ := DescendingFlag.matrix_value_transform_le hm hWitness C l hl (fun i => y i ⊞₂ y' i) β
    linarith
  · intro ρ κ _ _ _ v hWitness y y' β hy hy' hσ L hL
    show L - _ ≤ integratedStepDimension v (fun i => D.gradedFiltration (C.shift2 l (y i)) ⊞₂ D.shift2 l' (C.gradedFiltration (y' i))) β
    simp only [hf (hy _) (hy' _)]
    have s₁ : ∀ σ : ℝ≥0, L - Fintype.card ρ * η ≤
        integratedStepDimension v (fun i => σ • C.gradedFiltration T' ⊞₂ C.shift2 l (y i ⊞₂ y' i)) β := fun σ => by
      have hw : ∀ i, σ • C.gradedFiltration T' ⊞₂ C.shift2 l (y i ⊞₂ y' i) = C.shift2 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) :=
          fun i => by
        rw [DescendingFlag.transform_box_of_indep h c c' hCAtT l (hy i) (hy' i),
          DescendingFlag.transform_box_of_indep h c c' hCAtT l (hy i) (hσ σ i),
          DescendingFlag.induced_map_box_of_indep h c c' hCAtT (hT'.smul c' σ) (hy' i), DescendingFlag.embed_smul,
          box_comm (C.shift2 l (y i)),
          ← hi.box_add_assoc cg cc ((hT'.gradedFiltration C).smul cg σ) ((hy' i).gradedFiltration C) ((hy i).shift2 C l),
          box_comm (C.shift2 l (y i))]
      simp only [hw]
      refine DescendingFlag.matrix_value_transform_lower_bound hm hWitness C l hl m₀ hInPolar hC _ β fun τ => ?_
      have e : ∀ i, τ • T ⊞₂ (y i ⊞₂ (σ • T' ⊞₂ y' i)) = τ • T ⊞₂ y i ⊞₂ (σ • T' ⊞₂ y' i) :=
        fun i => (h.box_add_assoc c c' (hT.smul c τ) (hy i) (hσ σ i)).symm
      simp only [e]
      exact hL τ σ
    have e₁ := DescendingFlag.matrix_value_transform_lower_bound hg hWitness D l' hl' (by rw [DescendingFlag.degree_embed, m₀'])
      (fun a => by rw [DescendingFlag.embed_extendedGroupLaw, na']) hD (fun i => C.shift2 l (y i ⊞₂ y' i)) β s₁
    linarith

end FiniteRankModel
end AuxiliaryTheory
