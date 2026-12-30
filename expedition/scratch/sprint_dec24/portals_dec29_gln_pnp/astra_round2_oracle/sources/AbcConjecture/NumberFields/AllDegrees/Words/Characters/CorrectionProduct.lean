import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.BlockLift

theorem prodMulCorrAt : ProdMulCorrectionAt := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ M hM
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)),
      truncArtinHassePairing c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobIter p i ξ)) (n β i) =
      ∏ i ∈ Finset.range M, truncArtinHassePairing c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobIter p i ξ)) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.pow_eq_zero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, truncArtinHassePairing_zero_right hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, corrAt, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [map_neg]
  exact truncArtinHassePairing_mul_neg hc (p_eq_zero K) (h.nil β i) _

end AbcNumberFields.DegreeFree.Words.Chars
