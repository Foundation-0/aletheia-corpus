import GaussianModel.Foundations.CurveSquare.Smoothing.SlopeAdditivityPrice
import GaussianModel.Foundations.Places.Main
import GaussianModel.Foundations.Sheaves.Main
import GaussianModel.Foundations.CodesAndCurves.Defs

namespace GaussianFoundations.Probe
open Rules Sheaf Places Filter MeasureTheory
variable {L : Lin} [World L]

theorem Separate.prices {α : Type} [Infinite α] {V : α → L.Div} (s : Probe.Separate V) (d : ∀ i, ddeg (V i) = 1) : SmoothingHypothesisPrice L := by
  refine HasManyDisjointDivisors.prices (L := L) (P := ⊤) fun c p => ?_
  have e := Infinite.natEmbedding α
  have n i := smul_nonneg p.le (s.nonneg (e i))
  refine ⟨fun i => order (c • V (e i)), fun i j ne => ?_, fun i => ⟨by simp [integral_order (n i), d], fun _ => ideal (c • V (e i)), by simp,
    integrable_order _, .of_forall (order_nonneg _), by simp [sheafCorank, sat_ideal], by simp [lenMod_order (n i)],
    by simp [integral_order (n i), height_ideal (n i)]⟩⟩
  have z : ∫ v : L.Place, order (V (e i) ⊓ V (e j)) v = 0 := (integral_order (le_inf (s.nonneg _) (s.nonneg _))).trans (s.inf (e.injective.ne ne))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (order_nonneg _) (integrable_order _)).1 z, order_inf (s.nonneg (e i)) (s.nonneg (e j)),
    order_smul (s.nonneg (e i)) p.le, order_smul (s.nonneg (e j)) p.le] with v z m a b
  rw [a, b]; exact (min_eq_iff.1 (m.symm.trans z)).imp (by simp +contextual) (by simp +contextual)

theorem Rich.prices {Z : Flow} {b : Bounds Z} {P : Class L} {A : Z → L.Sub Unit} (h : Rich b P A) : SmoothingHypothesisPrice L :=
  h.probes.elim fun p s => s.2.prices fun i => (p i).divisorDegree_part_univ

end GaussianFoundations.Probe
