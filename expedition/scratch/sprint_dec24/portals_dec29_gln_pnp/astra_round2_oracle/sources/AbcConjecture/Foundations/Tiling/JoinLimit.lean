module

public import AbcConjecture.Foundations.Tiling.ModelAtZeroLaws
import AbcConjecture.Foundations.Tiling.Realization
import AbcConjecture.Foundations.Tiling.PureLayers.LengthTransfer
import AbcConjecture.Foundations.Tiling.PureLayers.Limit

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
open MeasureTheory
variable {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem sysVal_eq (h : Level0 r) {ρ : LengthRealization r} (m : Model0 ρ) {I : Finset Bit} (A : SymFactor r I)
    (s : Sys Bit σ κ) (hs : s.Valid (ChainPartitionOn I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun β => Real.exp (a * β) * FiniteLengthSystem.lg (colSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    sysVal r s a = ∫ β, a * Real.exp (a * β) * FiniteLengthSystem.lg (colSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.exists_windowRealization
  obtain ⟨hi, e⟩ := PureLayers.value_eq ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [PureLayers.length_colSpan_eq_layerLen m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨partitionRay (s.x i) a, a * s.β i⟩) _ (fun _ => chainPartyOn_zero_partition I)
      fun i => (hs.1 i).chainPartyOn_partitionRay a).symm

theorem tendsto_joinDeg (h : Level0 r) {ρ : LengthRealization r} (m : Model0 ρ) {I : Finset Bit} (A : SymFactor r I)
    (s : Sys Bit σ κ) (hs : s.Valid (ChainPartitionOn I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) * (L * (Real.log (sysVal r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (joinDeg m.F s)) := by
  set f := fun β => FiniteLengthSystem.lg (colSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have deg : joinDeg m.F s = ∫ β, (f β - if β < 0 then (Fintype.card σ : ℝ) else 0) := by
    rw [joinDeg, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top : FiniteLengthSystem.lg (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [FiniteLengthSystem.length_top_eq, h.mass m, mul_one]
  have anti : Antitone f := fun β β' hβ =>
    FiniteLengthSystem.length_mono₂ (iSup_mono fun i => PureLayers.col_mono _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le : ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ FiniteLengthSystem.length_mono₂ le_top
  choose e he using hs.2
  rw [deg]
  refine PureLayers.tendsto_of_value anti.measurable (fun _ => FiniteLengthSystem.length_nonneg₃ _) le
    (fun a ha => (sysVal_eq h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail : ∀ j, IntegrableOn (fun β => m.W.N.mass - FiniteLengthSystem.lg ((m.F (s.x (e j))).step (β - s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (PureLayers.integrableOn_defect (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact PureLayers.length_top_sub_length_colSpan_le s.v _ e he

end AbcFoundations.Tiling
