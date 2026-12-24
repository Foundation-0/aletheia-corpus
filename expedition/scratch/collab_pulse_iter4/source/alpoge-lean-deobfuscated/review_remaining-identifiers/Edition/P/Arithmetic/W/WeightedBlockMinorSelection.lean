/- Reading edition
Derives weighted minor selection from a blockwise exchange inequality by tracking how
replacing one selected coordinate changes the product of loss weights.
-/

import P.Arithmetic.P.ParametrizationFrameBoundReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.parametrizationPoles
open V.CenteredGaussianCombinations Finset

variable {S : System} {Λ : Set (S.σ ⊕ S.ν)} {F : Type} [Field F] {abv : AbsoluteValue F ℝ}
  {x : S.σ ⊕ S.ν → F} {b : S.B → S.σ ⊕ S.ν}

private theorem loss_weight_at_block_choice (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) (s : S.σ) :
    lossWeight S Λ abv x b (b (S.β (.inl s))) = abv (x (b (S.β (.inl s)))) := by
  unfold lossWeight
  split_ifs
  · rfl
  · rw [hb s]

private theorem abs_coord_le_loss_weight (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : abv (x l) ≤ lossWeight S Λ abv x b l := by
  unfold lossWeight
  split_ifs
  · exact le_rfl
  · rw [hl]
    exact hmax t l hl

private theorem loss_weight_pos (hΛ : ∀ l ∈ Λ, x l ≠ 0) (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0)
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : 0 < lossWeight S Λ abv x b l := by
  unfold lossWeight
  split_ifs with h
  · exact abv.pos (hΛ l h)
  · rw [hl]
    exact abv.pos (hxb t)

private theorem prod_loss_weight_update (J : S.σ → S.σ ⊕ S.ν) (t : S.σ) (c : S.σ ⊕ S.ν) :
    (∏ r, lossWeight S Λ abv x b (J r)) * lossWeight S Λ abv x b c =
      (∏ r, lossWeight S Λ abv x b (Function.update J t c r)) * lossWeight S Λ abv x b (J t) := by
  rw [← Finset.mul_prod_erase univ (fun r => lossWeight S Λ abv x b (J r)) (mem_univ t),
    ← Finset.mul_prod_erase univ (fun r => lossWeight S Λ abv x b (Function.update J t c r)) (mem_univ t)]
  have hProdEq : ∏ r ∈ univ.erase t, lossWeight S Λ abv x b (Function.update J t c r) =
      ∏ r ∈ univ.erase t, lossWeight S Λ abv x b (J r) :=
    Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  simp only [Function.update_self, hProdEq]
  ring

theorem weighted_selection_of_exchange : WeightedSelectionFromExchange := by
  intro hex S Λ F _ x v h hΛ lead abv κ hKappaPos hκ b hb hmax hxb
  classical
  set W : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => ∏ t, lossWeight S Λ abv x b (J t) with hW
  set Q : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => abv (MaximalMinorSelection.minorDet S v J) / W J with hQ
  have hWPos : ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) → 0 < W J :=
    fun J hIndexJ => Finset.prod_pos fun t _ => loss_weight_pos hΛ hxb (hIndexJ t)
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with hGood
  have hGoodNonempty : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [hGood, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, hIGood, hIMax⟩ := Finset.exists_max_image good Q hGoodNonempty
  have hIGood2 := hIGood
  simp only [hGood, Finset.mem_filter, Finset.mem_univ, true_and] at hIGood2
  refine ⟨I, hIGood2.1, hIGood2.2, ?_⟩
  set badSet : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with hSDef9
  have hQNonneg : 0 ≤ Q I := div_nonneg (abv.nonneg _) (hWPos I hIGood2.1).le
  have hMaxEmpty : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → badSet J = ∅ → Q J ≤ Q I := by
    intro J hIndexJ hEmpty
    apply hIMax
    simp only [hGood, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hIndexJ, fun s hs => ?_⟩
    by_contra hGoodNonempty
    have hmem : s ∈ badSet J := by simp [hSDef9, hs, hGoodNonempty]
    rw [hEmpty] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (badSet J).card ≤ n → Q J ≤ κ ^ n * Q I := by
    intro n
    induction n with
    | zero =>
      intro J hIndexJ hc
      simpa using hMaxEmpty J hIndexJ (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J hIndexJ hc
      by_cases hEmpty : badSet J = ∅
      · calc Q J ≤ Q I := hMaxEmpty J hIndexJ hEmpty
          _ ≤ κ ^ (n + 1) * Q I := le_mul_of_one_le_left hQNonneg (one_le_pow₀ hKappaPos)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [hSDef9] using hs
      obtain ⟨t, ht, hle⟩ := hex S F x v h abv κ hκ J hIndexJ s (b (S.β (.inl s))) (hb s)
      set U : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) with hU
      set J' : S.σ → S.σ ⊕ S.ν := U ∘ Equiv.swap s t with hJ'
      have hUBeta : ∀ r, S.β (U r) = S.β (.inl r) := by
        intro r
        by_cases hSmallPowLeHalf : r = t
        · rw [hSmallPowLeHalf, hU, Function.update_self, hb s, ht]
        · rw [hU, Function.update_of_ne hSmallPowLeHalf, hIndexJ r]
      have hJSwapBeta : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, hU, Function.update_self, hb s]
        by_cases hSmallPowLeHalf : r = t
        · have hst : s ≠ t := fun hh => hrs (hSmallPowLeHalf.trans hh.symm)
          rw [hSmallPowLeHalf, Equiv.swap_apply_right, hU, Function.update_of_ne hst, hIndexJ s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs hSmallPowLeHalf, hU, Function.update_of_ne hSmallPowLeHalf, hIndexJ r]
      have hsub : badSet J' ⊆ (badSet J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [hSDef9] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, hU, Function.update_self]
        have hSmallPowLeHalf : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have hJEq : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs hSmallPowLeHalf, hU, Function.update_of_ne hSmallPowLeHalf]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [hSDef9, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, hJEq ▸ hr'.2⟩
      have hc' : (badSet J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have one_sub_eps_mul_jPrime : Q J' = Q U := by
        simp only [hQ, hW, hJ', MaximalMinorSelection.abs_minor_comp_perm S]
        congr 1
        exact Equiv.prod_comp (Equiv.swap s t) fun r => lossWeight S Λ abv x b (U r)
      have hwb : 0 < lossWeight S Λ abv x b (b (S.β (.inl s))) := by
        rw [loss_weight_at_block_choice hb s]
        exact abv.pos (hxb s)
      have hWU := hWPos U hUBeta
      have hWJPos := hWPos J hIndexJ
      have hQStep : Q J ≤ κ * Q U := by
        have hUpdate := prod_loss_weight_update (Λ := Λ) (abv := abv) (x := x) (b := b) J t (b (S.β (.inl s)))
        have hJt := abs_coord_le_loss_weight (Λ := Λ) hmax (hIndexJ t)
        rw [loss_weight_at_block_choice hb s] at hUpdate hwb
        rw [hQ]
        simp only
        rw [div_le_iff₀ hWJPos]
        apply le_of_mul_le_mul_right _ hwb
        calc abv (MaximalMinorSelection.minorDet S v J) * abv (x (b (S.β (.inl s))))
            = abv (x (b (S.β (.inl s)))) * abv (MaximalMinorSelection.minorDet S v J) := by ring
          _ ≤ κ * abv (x (J t)) * abv (MaximalMinorSelection.minorDet S v U) := hle
          _ ≤ κ * lossWeight S Λ abv x b (J t) * abv (MaximalMinorSelection.minorDet S v U) := by
            gcongr
          _ = κ * (abv (MaximalMinorSelection.minorDet S v U) / W U) * (W U * lossWeight S Λ abv x b (J t)) := by
            field_simp
          _ = κ * (abv (MaximalMinorSelection.minorDet S v U) / W U) * W J * abv (x (b (S.β (.inl s)))) := by
            have hWEq : W J * abv (x (b (S.β (.inl s)))) = W U * lossWeight S Λ abv x b (J t) := hUpdate
            rw [mul_assoc _ (W J), hWEq]
      calc Q J ≤ κ * Q U := hQStep
        _ = κ * Q J' := by rw [one_sub_eps_mul_jPrime]
        _ ≤ κ * (κ ^ n * Q I) := mul_le_mul_of_nonneg_left (ih J' hJSwapBeta hc') (by linarith)
        _ = κ ^ (n + 1) * Q I := by ring
  intro J hIndexJ
  have hStep := step _ J hIndexJ (Finset.card_le_univ _)
  have hWJPos := hWPos J hIndexJ
  have hWI := hWPos I hIGood2.1
  change abv (MaximalMinorSelection.minorDet S v J) * W I ≤
    κ ^ Fintype.card S.σ * abv (MaximalMinorSelection.minorDet S v I) * W J
  simp only [hQ] at hStep
  rw [div_le_iff₀ hWJPos] at hStep
  calc abv (MaximalMinorSelection.minorDet S v J) * W I
      ≤ κ ^ Fintype.card S.σ * (abv (MaximalMinorSelection.minorDet S v I) / W I) * W J * W I :=
        mul_le_mul_of_nonneg_right hStep hWI.le
    _ = κ ^ Fintype.card S.σ * abv (MaximalMinorSelection.minorDet S v I) * W J := by
      field_simp

end ArithmeticCore.WeightedCopyFamily.parametrizationPoles
