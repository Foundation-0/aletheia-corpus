module

public import AbcConjecture.Foundations.Preliminaries.HadamardSpaces.Busemann

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace AbcFoundations
namespace Hadamard
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [Hadamard X]

theorem gconcave_busemannQuotient (γ : ℝ≥0 → X) (s : ℝ≥0) : GConcave fun n => busemannQuotient γ n s := by
  intro x y t ht
  have cn := dist_geodesic_sq_le x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [busemannQuotient, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem IsRay.geodesicConcave_busemann (h : IsRay γ c) : GConcave (auxiliaryFunction₃ γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendsto_busemannQuotient x).const_mul _).add ((h.tendsto_busemannQuotient y).const_mul _))
    (h.tendsto_busemannQuotient _) fun s => gconcave_busemannQuotient γ s x y t ht

end Hadamard
end AbcFoundations
