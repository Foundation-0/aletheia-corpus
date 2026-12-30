module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals
import AbcConjecture.Foundations.Preliminaries.Probability.IntegratedTailUniqueness

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations.JetTheory.Rigidity
open HCone Fil
variable {L : Type*} [RkLat L] {n n' x y : Fil L}

theorem law_inf (x y : Fil L) : (x ⊓ y).law = (law2 x y).map fun p => min p.1 p.2 :=
  law_unique _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, inf_step, ← jointLaw_Ici_prod_Ici]
    congr 1
    ext p
    simp [Prod.le_def]

theorem integral_diff (x y : Fil L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂law2 x y = y.mean - (x.addConst r ⊓ y).mean := by
  have int : Integrable (fun p : ℝ × ℝ => min (p.1 + r) p.2) (law2 x y) :=
    ((integrable_fst x y).add (integrable_const r)).inf (integrable_snd x y)
  rw [mean_eq_snd x y, mean, law_inf, integral_map (by fun_prop) (by fun_prop), jointLaw_addConst,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (integrable_snd x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem mean_inf_box (h : Opp n n') (hx : Keeps n n' x) (hy : Keeps n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).mean = (x ⊓ y).mean + n.mean := by
  refine le_antisymm ?_ ?_
  · have le : (x ⊞₂ n) ⊓ (y ⊞₂ n) ⊞₂ n' ≤ x ⊓ y :=
      le_inf ((box_mono inf_le_left le_rfl).trans_eq (h.box_cancel hx))
        ((box_mono inf_le_right le_rfl).trans_eq (h.box_cancel hy))
    have := mean_mono le
    rw [mean_box, h.mean] at this
    linarith
  · rw [← mean_box]
    exact mean_mono (le_inf (box_mono inf_le_left le_rfl) (box_mono inf_le_right le_rfl))

theorem keeps_addConst (hx : Keeps n n' x) (r : ℝ) : Keeps n n' (x.addConst r) := fun a => hx (a - r)

theorem map_sub_jointLaw_box (h : Opp n n') (hx : Keeps n n' x) (hy : Keeps n n' y) :
    ((law2 (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (law2 x y).map fun q => q.1 - q.2 := by
  have int : ∀ u v : Fil L, Integrable (fun t => t) ((law2 u v).map fun q => q.1 - q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_fst u v).sub (integrable_snd u v))
  have cut : ∀ (u v : Fil L) (r : ℝ), ∫ t, max (t - r) 0 ∂((law2 u v).map fun q => q.1 - q.2) =
      u.mean - (v.addConst r ⊓ u).mean := fun u v r => by
    rw [← integral_diff, jointLaw_swap v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine StopLoss.measure_ext (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← addConst_box, mean_inf_box h (keeps_addConst hy r) hx, mean_box]
  ring

end AbcFoundations.JetTheory.Rigidity
