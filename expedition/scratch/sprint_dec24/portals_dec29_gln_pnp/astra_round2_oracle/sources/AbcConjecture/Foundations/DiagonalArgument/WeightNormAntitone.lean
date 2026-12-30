module

public import AbcConjecture.Foundations.DiagonalArgument.WeightAlgebraDigits

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section

lemma nrm_anti {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : WeightRing) : nrm D' w ≤ nrm D w := by
  unfold nrm Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have : (0 : ℝ) < D := by exact_mod_cast h0
  gcongr
lemma Tri.anti {D D' i : ℕ} {p : UseSizes} {I : Prop} {g : UseState → WeightRing} (H : Tri D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    Tri D' i p I g := ⟨H.ep, H.sum, H.small, H.pole, H.div, fun s => (nrm_anti h0 h _).trans (H.norm s)⟩

end
end AbcFoundations.Diagonal
