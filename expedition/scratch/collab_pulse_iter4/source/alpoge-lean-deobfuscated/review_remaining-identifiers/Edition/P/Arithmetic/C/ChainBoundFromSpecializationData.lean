/- Reading edition
Proves a chain-based bound by extracting chain and length data from the transport
hypotheses and combining them with specialization information for the chosen frame.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem chain_bound_step_holds : GenusZeroDivisorStep := by
  intro cl hm hR L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd n μ hn hμ
  obtain ⟨hl, hch⟩ := hm.chains L Ω F t ht hg X b S M hM hB β hβ
  obtain ⟨hSkel, hcusp, hgen, -⟩ := hm.skel L S
  have hBetaMem : β ∈ S.nodeSupport2 := (Finset.mem_filter.1 hβ).1
  have hUniquePlace : ∀ P : Place5 L (S.K β.1), ⟨β.1, P⟩ ∈ S.nodeSupport2 → P = β.2 := by
    intro P hP
    have hWitness : S.val β.1 = 1 := by
      have := hSkel β.1
      rw [hd, h1] at this
      omega
    have := Finset.card_le_one.1 hWitness.le ⟨β.1, P⟩ (Finset.mem_filter.2 ⟨hP, rfl⟩) β (Finset.mem_filter.2 ⟨hBetaMem, rfl⟩)
    exact eq_of_heq (Sigma.mk.inj (this.trans (Sigma.eta β).symm)).2
  refine ⟨n • (S.X β.1).K + Finsupp.single β.2 (n + ⌊size2 μ / M.branchLengthPairSum β⌋), ?_, fun q hq hWitness hle => ?_⟩
  · rw [degree_add3, degree_zsmul2, degree_single7, cl.degreeAdd, h1]
    push_cast
    have := (le_div_iff₀ hl).1 (Int.floor_le (size2 μ / M.branchLengthPairSum β))
    linarith
  · obtain ⟨hreg, -, hc⟩ := hch n hn q hq hWitness
    have red := (hR L Ω F t ht hg X b S M hM).2 n β.1
    have hRedNe : M.reduceQuotientByDerivPow X n q β.1 ≠ 0 := (red.2.2.1 q hWitness.le).2 hWitness
    have hpos : gaussSupNorm X n b.1 q ≠ 0 := fun h0 => by
      have := (red.2.2.2.1 hn).2 q hq
      rw [hWitness, h0] at this
      simp at this
    have h2 := neg_log_nonneg_of_le_one hle
    rw [neg_log_mul hμ hpos] at h2
    rw [cl.spaceMono]
    intro P
    by_cases hP : P = β.2
    · subst hP
      right
      have h3 : -β.2.order3 (M.reduceQuotientByDerivPow X n q β.1 * S.gen β ^ n) ≤ ⌊size2 μ / M.branchLengthPairSum β⌋ := by
        rw [Int.le_floor, le_div_iff₀ hl]
        push_cast
        linarith
      rw [cl.existence3 _ _ _ _ _ hRedNe (zpow_ne_zero _ (hgen β).1), Place5.order_zpow2 _ cl.existence3 (hgen β).1, (hgen β).2,
        hcusp, if_pos hBetaMem] at h3
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same]
      linarith
    · have := hreg P fun h => hP (hUniquePlace P h)
      simpa [Finsupp.single_apply, Ne.symm hP] using this

end ArithmeticCore.ValuedFunctionFields.riemannRoch
