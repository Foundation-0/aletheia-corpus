module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.SublatticeCone
public import AbcConjecture.Foundations.HadamardValuedLattices.Cells

@[expose] public section

open MeasureTheory
noncomputable section
namespace AbcFoundations
variable {L : Type*} [RkLat L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem Fil.Opp.stepClass {x x' : Fil L} (h : Fil.Opp x x') : StepClass {S | Fil.KeepsSub x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.keepsSub_lattice
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩

namespace StepClass
variable (h : StepClass 𝒟) (C : CellAlg Ω L)

@[reducible] def cellSpace : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.cell_empty ▸ h.bot, by rw [Set.compl_empty, C.cell_univ]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.cell_iUnion fun i => (hE i).1]
      exact h.iSup_mem fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.cell_iInter fun i => (hE i).1.compl]
      exact h.iInf_mem fun i => (hE i).2.2

theorem measurable_cellSpace {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (dn : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.cellSpace C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.cellSpace C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below : (g ⁻¹' Set.Ici a)ᶜ = ⋃ n : ℕ, {ω | -a + 1 / (n + 1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1))]
  rw [below, C.cell_iUnion fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.iSup_mem fun n => dn _

include h in
theorem cell_preimage_mem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (dn : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have meas : Measurable[h.cellSpace C] g := @Measurable.of_eval _ _ _ (h.cellSpace C) _ g fun i =>
    h.measurable_cellSpace C ((measurable_pi_apply i).comp hg) (up i) (dn i)
  exact (meas hF).2.1
end StepClass

end AbcFoundations
