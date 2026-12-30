module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
open HCone
variable {L : Type*} [RkLat L]

theorem ae_fst_le_snd {x y : Fil L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂law2 x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂law2 x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      jointLaw_Ici_prod_univ, jointLaw_Ici_prod_Ici, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem law_eq_of_step_le {x y : Fil L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.mean ≤ x.mean) : x.law = y.law := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[law2 x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_fst x y) (integrable_snd x y) (ae_fst_le_snd h)]
    refine le_antisymm (integral_mono_ae (integrable_fst x y) (integrable_snd x y) (ae_fst_le_snd h)) ?_
    rwa [← mean_eq_fst, ← mean_eq_snd]
  rw [← map_fst_jointLaw x y, ← map_snd_jointLaw x y]
  exact Measure.map_congr eq

theorem box_step_le {x y z : Fil L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [box_step, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem law_eq_map_add {x y z : Fil L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.mean ≤ x.mean + y.mean) : z.law = (law2 x y).map fun p => p.1 + p.2 := by
  rw [← law_box, law_eq_of_step_le (box_step_le h) (by rwa [mean_box])]

end Fil
end AbcFoundations
