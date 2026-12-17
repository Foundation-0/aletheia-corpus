/- Reading edition
An assembly lemma that combines spanning, quadratic growth, Bezout-type and model inputs
to derive a packaged reduction statement for valued function field configurations.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem bezout_reduction_statement : ValuationSumGoal := by
  intro hA hM hSt hMAux hR hP hPEq hQ hT hBezout hD hAg L Ω F _ _ _ _ _ _ t hb hg C hC b r q c hq
  have hMean := hA.mean L Ω t hb
  obtain ⟨S, M, hm, hStructure, hk⟩ := hSt L Ω F t hb hg C b
  obtain ⟨N₀, h0⟩ := hQ L Ω F t hb hg C b S M hm hStructure hk
  have hc : ∀ β : S.ComponentPlace, ∃ x : Ω, β ∈ S.nodeSupport2 → M.par β * M.par (S.other4 β) = algebraMap Ω F x := fun β => by
    by_cases h : β ∈ S.nodeSupport2
    · obtain ⟨x, -, -, hx⟩ := (hm.par β).2.2 h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose x hx using hc
  obtain ⟨N', hle, hmem, -⟩ := hMean.level N₀ (univ.image c ∪ S.nodeSupport2.image x)
  have hq' : IsReductionInvariant C b M N' := fun γ h1 h2 => h0 γ h1 fun a ha => h2 a (hle ha)
  obtain ⟨e, u, ζ, γ, ht⟩ := (hT L Ω t hb C.N N' b).1
  obtain ⟨G, hGSpec, hlen⟩ := hBezout L Ω F t hb hg C b S M hm hStructure hk γ ht.basisAction
  obtain ⟨⟨lam, D, hch⟩, hDSpec⟩ := hD L Ω F t hb hg C b S M hm hStructure hk N' e u ζ γ G hq' ht hGSpec hlen fun β hβ =>
    ⟨x β, hmem _ (mem_union_right _ (mem_image_of_mem _ hβ)), hx β hβ⟩
  obtain ⟨e1, e2⟩ := hAg L Ω F t hb hg C b S M hm hStructure hk N' e u ζ γ G r q c ht (by simpa using hGSpec 1)
    (hR L S G e ζ lam D).1 hq fun j => hmem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have hu := (hMean.exists_local_uniformizer_pow_factorization C.N b).1
  have hδ := (hMAux L Ω F t hb hg C).2.1 b S M hm hStructure
  have hl : ∀ β ∈ S.nodeSupport2, 0 ≤ M.branchLength β := fun β hβ =>
    ((hM.coord L Ω F t hb C.X b S M hm.pre β).2.2.2 hβ).1.le
  have hDeltaNonneg : 0 ≤ delta L C.X b.1 := hδ ▸ div_nonneg (sum_nonneg hl) zero_le_two
  have hPFirst := (hP L S G e ζ lam D).1
  refine ⟨fun p hp => ⟨S, M, hm, hStructure, .inl ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun i => ?_, by simpa using hp⟩⟩, hDeltaNonneg,
    ?_, fun hHyp => ?_⟩
  · simpa using (hStructure.1 i).1
  · rw [← e1, ← e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hPFirst hu.le
  have hDegSum : ∑ i, S.d i = 2 * genus2 Ω F - 2 := hM.degree L Ω F t hb C.X b S M hm.pre
  obtain ⟨hFirst, h2⟩ := hPEq L S G e ζ lam D (by rw [hDegSum]; omega) (by
    by_contra h
    push Not at h
    exact hHyp (hDSpec h.1 h.2))
  rw [← e1]
  refine ⟨fun p hp => ⟨S, M, hm, hStructure, ?_⟩, ?_⟩
  · rcases hFirst with ⟨τ, h1, h3, h4⟩ | ⟨β, hβ, h1, h3, h4⟩
    · refine .inl ⟨τ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [sum_mul] at h5
      rw [sum_congr rfl fun β hβ => show (2 * τ β - τ β ^ 2) * M.branchLengthPairSum β / 2 =
        (2 * τ β - τ β ^ 2) * edgeWeight2 S e lam β / 2 * b.positiveOrderInf C.N by rw [hch β hβ]; ring]
      linarith
    · refine .inr ⟨β, hβ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [hch β hβ]
      linarith
  · have hANonneg : 0 ≤ G.A e ζ := by
      unfold GraphAutomorphism.A eigenAge
      positivity
    rcases h2 with h | ⟨β, hβ, h⟩
    · have := mul_le_mul_of_nonneg_right h hu.le
      linarith
    · have hn := (mem_filter.1 hβ).1
      have hf := (mem_filter.1 (((hM.skel L S).2.2.2.2.1 hStructure β hn).2 hβ).2).1
      have h1 := single_le_sum hl hn
      have h3 := single_le_sum hl hf
      have h4 := mul_le_mul_of_nonneg_right h hu.le
      have h5 := mul_nonneg hANonneg hu.le
      rw [← hch β hβ, GaussianRayAgreement.branchLengthPairSum] at h4
      rw [hδ, GaussianRayAgreement.total_layout_size_le]
      linarith

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
