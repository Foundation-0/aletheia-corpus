import Ising.Shared.Strips.Bonds.BondAmp

/-!
# Reality of the creation amplitude at a root of unity (L8)

The chain sum is invariant under the complement involution `F ↦ J \ F` on chains
(`chainSum_sdiff`). For an all-odd spanning tree `J` of a set of `2r` sites the complement of an
intermediate set `F` has `|∂(J \ F)| / 2 = r - |∂F| / 2`, and at a primitive `r`-th root of unity
`ζ` the gain satisfies `g(r - m)(ζ) = conj (g(m)(ζ))`. Hence `a_J(ζ)` is real
(`conj_ratEval_bondAmp`).
-/

open Finset

namespace Ising3D

/-! ### The two recursions of the chain sum and the complement involution -/

/-- The recursion of the chain sum on the *first* step of the chain: for `F ≠ ∅`,
`chainSum G F = Σ_{∅ ≠ A ⊆ F} G̃(A) * (chain sum from A to F)`, where `G̃(F) = 1`,
`G̃(A) = G(A)` otherwise, and the chain sum from `A` to `F` is the chain sum of `F \ A` for the
weight `E ↦ G (A ∪ E)`. (`chainSum_of_ne_empty` is the recursion on the last step.) -/
theorem chainSum_first_step {α K : Type*} [DecidableEq α] [CommSemiring K] (G : Finset α → K)
    {F : Finset α} (hF : F ≠ ∅) :
    chainSum G F = ∑ A ∈ F.powerset.filter (fun A ↦ A ≠ ∅),
      (if A = F then 1 else G A) * chainSum (fun E ↦ G (A ∪ E)) (F \ A) := by
  induction F using Finset.strongInduction with
  | H F ih =>
    have h0 : ∅ ∈ F.ssubsets :=
      Finset.mem_ssubsets.2 (Finset.ssubset_iff_subset_ne.2 ⟨Finset.empty_subset F, Ne.symm hF⟩)
    have hFF : F ∈ F.powerset.filter (fun A ↦ A ≠ ∅) :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hF⟩
    rw [chainSum_of_ne_empty G hF, ← Finset.add_sum_erase _ _ h0,
      ← Finset.add_sum_erase _ _ hFF]
    simp only [↓reduceIte, Finset.sdiff_self, chainSum_empty, mul_one]
    congr 1
    calc _ = ∑ F' ∈ F.ssubsets.erase ∅, ∑ A ∈ F'.powerset.filter (fun A ↦ A ≠ ∅),
          (if A = F' then 1 else G A) * chainSum (fun E ↦ G (A ∪ E)) (F' \ A) * G F' := by
          refine Finset.sum_congr rfl fun F' hF' ↦ ?_
          obtain ⟨hne, hss⟩ := Finset.mem_erase.1 hF'
          rw [ih F' (Finset.mem_ssubsets.1 hss) hne, Finset.sum_mul]
          simp only [hne, ↓reduceIte]
      _ = ∑ A ∈ (F.powerset.filter (fun A ↦ A ≠ ∅)).erase F,
          ∑ F' ∈ F.ssubsets.filter (fun F' ↦ A ⊆ F'),
          (if A = F' then 1 else G A) * chainSum (fun E ↦ G (A ∪ E)) (F' \ A) * G F' := by
          refine Finset.sum_comm' fun F' A ↦ ?_
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_ssubsets,
            Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hne, hss⟩, hAF', hA⟩
            refine ⟨⟨hss, hAF'⟩, fun hAF ↦ ?_, hAF'.trans hss.subset, hA⟩
            exact hss.2 (hAF ▸ hAF')
          · rintro ⟨⟨hss, hAF'⟩, -, -, hA⟩
            exact ⟨⟨fun h ↦ hA (Finset.subset_empty.1 (h ▸ hAF')), hss⟩, hAF', hA⟩
      _ = _ := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hA
          obtain ⟨hAF, hAsub, hAne⟩ := hA
          have hd : F \ A ≠ ∅ := fun h ↦
            hAF (Finset.Subset.antisymm hAsub (Finset.sdiff_eq_empty_iff_subset.1 h))
          rw [chainSum_of_ne_empty _ hd, Finset.mul_sum]
          simp only [hAF, ↓reduceIte]
          symm
          refine Finset.sum_nbij' (fun E ↦ A ∪ E) (fun F' ↦ F' \ A) ?_ ?_ ?_ ?_ ?_
          · intro E hE
            have hs := Finset.mem_ssubsets.1 hE
            simp only [Finset.mem_filter, Finset.mem_ssubsets, Finset.subset_union_left,
              and_true]
            refine Finset.ssubset_iff_subset_ne.2
              ⟨Finset.union_subset hAsub (hs.subset.trans Finset.sdiff_subset), fun h ↦ ?_⟩
            refine hs.2 fun x hx ↦ ?_
            have hx' : x ∈ A ∪ E := h ▸ (Finset.mem_sdiff.1 hx).1
            rcases Finset.mem_union.1 hx' with hxA | hxE
            · exact ((Finset.mem_sdiff.1 hx).2 hxA).elim
            · exact hxE
          · intro F' hF'
            simp only [Finset.mem_filter, Finset.mem_ssubsets] at hF'
            obtain ⟨hss, hAF'⟩ := hF'
            rw [Finset.mem_ssubsets]
            refine Finset.ssubset_iff_subset_ne.2
              ⟨Finset.sdiff_subset_sdiff hss.subset Finset.Subset.rfl, fun h ↦ ?_⟩
            refine hss.2 fun x hx ↦ ?_
            by_cases hxA : x ∈ A
            · exact hAF' hxA
            · exact (Finset.mem_sdiff.1 (h ▸ Finset.mem_sdiff.2 ⟨hx, hxA⟩)).1
          · intro E hE
            refine Finset.union_sdiff_cancel_left ?_
            exact Finset.disjoint_of_subset_right (Finset.mem_ssubsets.1 hE).subset
              Finset.disjoint_sdiff
          · intro F' hF'
            exact Finset.union_sdiff_of_subset (Finset.mem_filter.1 hF').2
          · intro E hE
            have hdisj : Disjoint A E := Finset.disjoint_of_subset_right
              (Finset.mem_ssubsets.1 hE).subset Finset.disjoint_sdiff
            rw [Finset.union_sdiff_cancel_left hdisj]
            by_cases hE0 : E = ∅
            · simp [hE0, chainSum_empty]
            · have hne : A ≠ A ∪ E := by
                intro h
                obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 hE0
                exact Finset.disjoint_right.1 hdisj hx (h ▸ Finset.mem_union_right A hx)
              simp only [hE0, hne, ↓reduceIte]
              ring

/-- The complement involution on chains: the chain sum of `F` does not change when the weight
`G` is replaced by `F' ↦ G (F \ F')`. -/
theorem chainSum_sdiff {α K : Type*} [DecidableEq α] [CommSemiring K] (G : Finset α → K)
    (F : Finset α) : chainSum G F = chainSum (fun F' ↦ G (F \ F')) F := by
  induction F using Finset.strongInduction generalizing G with
  | H F ih =>
    by_cases hF : F = ∅
    · rw [hF, chainSum_empty, chainSum_empty]
    rw [chainSum_first_step G hF, chainSum_of_ne_empty _ hF]
    symm
    refine Finset.sum_nbij' (fun F' ↦ F \ F') (fun A ↦ F \ A) ?_ ?_ ?_ ?_ ?_
    · intro F' hF'
      have hs := Finset.mem_ssubsets.1 hF'
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.sdiff_subset, true_and]
      intro h0
      exact hs.2 (Finset.sdiff_eq_empty_iff_subset.1 h0)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      rw [Finset.mem_ssubsets]
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h0 ↦ hA.2 ?_⟩
      rw [Finset.sdiff_eq_self_iff_disjoint] at h0
      exact Finset.subset_empty.1 fun x hx ↦ (Finset.disjoint_right.1 h0 hx (hA.1 hx)).elim
    · intro F' hF'
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_ssubsets.1 hF').subset
    · intro A hA
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1)
    · intro F' hF'
      have hs := Finset.mem_ssubsets.1 hF'
      rw [Finset.sdiff_sdiff_eq_self hs.subset, ih F' hs (fun X ↦ G (F \ X))]
      rw [chainSum_congr (G' := fun E ↦ G ((F \ F') ∪ E)) fun E hE _ ↦ by
        congr 1
        ext x
        have h1 : x ∈ E → x ∈ F' := fun hx ↦ hE.subset hx
        have h2 : x ∈ F' → x ∈ F := fun hx ↦ hs.subset hx
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto]
      by_cases h0 : F' = ∅
      · simp [h0]
      · have h3 : F \ F' ≠ F := by
          intro h3
          obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 h0
          have := h3.symm ▸ hs.subset hx
          exact (Finset.mem_sdiff.1 this).2 hx
        simp only [h0, h3, ↓reduceIte]
        exact mul_comm _ _

/-! ### Complements in an all-odd spanning tree -/

/-- In an all-odd spanning tree `J` of `S`, the odd sites of a sub-bond-set and of its
complement partition `S`. -/
theorem card_oddSites_sdiff_of_isOddSpanTree {J F : Finset Bond} {S : Finset Site}
    (h : IsOddSpanTree J S) (hF : F ⊆ J) :
    (oddSites (J \ F)).card + (oddSites F).card = S.card := by
  have hS := sitesOf_eq_of_isOddSpanTree h
  have hu := oddSites_union_of_disjoint (Finset.disjoint_sdiff : Disjoint F (J \ F))
  rw [Finset.union_sdiff_of_subset hF, h.2.2] at hu
  have hA : oddSites F ⊆ S := hS ▸ (oddSites_subset_sitesOf F).trans (sitesOf_mono hF)
  have hdisj : Disjoint (oddSites F) (oddSites (J \ F)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hxS := hA hx
    rw [hu, Finset.mem_symmDiff] at hxS
    tauto
  rw [hu, hdisj.symmDiff_eq_sup, Finset.card_union_of_disjoint hdisj, add_comm]

/-- At a primitive `r`-th root of unity `ζ`, the gain of the complement of an intermediate set
`F` of an all-odd spanning tree of `2r` sites is the complex conjugate of the gain of `F`:
`g(r - m)(ζ) = conj (g(m)(ζ))`. -/
theorem bondGainAt_sdiff {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {J F : Finset Bond}
    {S : Finset Site} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r) (hF : F ⊂ J)
    (hne : F ≠ ∅) : bondGainAt ζ (J \ F) = (starRingEnd ℂ) (bondGainAt ζ F) := by
  have hh := card_oddSites_half_of_isOddSpanTree hJ hF hne
  have h1 := card_oddSites_sdiff_of_isOddSpanTree hJ hF.subset
  have he1 := card_oddSites_even F
  have he2 := card_oddSites_even (J \ F)
  rw [hS] at hh h1
  rw [Nat.even_iff] at he1 he2
  have hr : r ≠ 0 := by omega
  have hm : (oddSites (J \ F)).card / 2 + (oddSites F).card / 2 = r := by omega
  have hconj : (starRingEnd ℂ) ζ = ζ⁻¹ := (Complex.inv_eq_conj (hζ.norm'_eq_one hr)).symm
  have hpow : ζ ^ ((oddSites (J \ F)).card / 2) = (ζ ^ ((oddSites F).card / 2))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, hm, hζ.pow_eq_one]
  rw [bondGainAt, bondGainAt, map_div₀, map_sub, map_one, map_pow, hconj, inv_pow, hpow]

/-- **L8.** The value at a primitive `r`-th root of unity of the creation amplitude of an
all-odd spanning tree of a set of `2r` sites is real. -/
theorem conj_ratEval_bondAmp {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {J : Finset Bond}
    {S : Finset Site} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r) :
    (starRingEnd ℂ) (ratEval ζ (bondAmp J)) = ratEval ζ (bondAmp J) := by
  rw [ratEval_bondAmp hζ hJ hS, map_chainSum]
  conv_rhs => rw [chainSum_sdiff]
  exact chainSum_congr fun F hF hne ↦ (bondGainAt_sdiff hζ hJ hS hF hne).symm

end Ising3D
