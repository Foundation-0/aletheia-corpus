import Conjectures.KoiranRealTau.Assemble

/-!
# Real roots of a difference of two sparse products (Koiran's real tau conjecture)

Main theorem `KoiranRealTau.koiran_real_tau`: for every `δ > 0` there is `K` such that for
all `k ≥ K` and all `ε > 0` there are positive integers `a_i`, `b_i` (`i < k`), all `2k`
pairwise distinct, whose ratios are all below `1 + ε`, with `∑ a_i = ∑ b_i`, with
subset sums of the `a_i` (and of the `b_i`) pairwise distinct, such that
`∏ (1 + x ^ a_i) - ∏ (1 + x ^ b_i)` has at least `(2 / π ^ 2 - δ) * k * log k`
distinct positive real roots.
-/

namespace KoiranRealTau

open Real Finset Filter Topology

noncomputable section

theorem koiran_real_tau (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ ε : ℝ, 0 < ε → ∃ a b : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧
      (∀ x ∈ Set.range a ∪ Set.range b, ∀ y ∈ Set.range a ∪ Set.range b, (x : ℝ) < (1 + ε) * y) ∧
      ∑ i, a i = ∑ i, b i ∧
      (∀ S T : Finset (Fin k), ∑ i ∈ S, a i = ∑ i ∈ T, a i → S = T) ∧
      (∀ S T : Finset (Fin k), ∑ i ∈ S, b i = ∑ i ∈ T, b i → S = T) ∧
      ∃ R : Finset ℝ, (∀ x ∈ R, 0 < x ∧ ∏ i, (1 + x ^ a i) - ∏ i, (1 + x ^ b i) = 0) ∧
        (2 / Real.pi ^ 2 - δ) * k * Real.log k ≤ R.card := by
  obtain ⟨N, hN⟩ := count_asymp δ hδ
  refine ⟨⌈N⌉₊ + 1, fun k hk ε hε => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hnN : N ≤ n := (Nat.le_ceil N).trans (by exact_mod_cast (by omega : ⌈N⌉₊ ≤ n))
  obtain ⟨hn200, hcount⟩ := hN n hnN
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := by have := Real.add_one_le_exp (200 : ℝ); linarith
    exact_mod_cast h1
  have hL := log_ge hn200
  have hL0 : 0 < Real.log n := by linarith
  set η : ℝ := 1 / Real.log n with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one hL0]; linarith
  set s := idxSet n η (Jn n) with hs
  obtain ⟨M, hMs, hM1, hM2, hMr⟩ := ((pairs_sign hn200).and (ratio_eventually n ε hε)).exists
  have hLev := roots_exist n M hM1 s (fun i => tpt n i.1 i.2) (fun i => tpt n i.1 (i.2 + 1))
    (fun i hi => idx_lt hη1 hi) hMs (fun i hi j hj hne => idx_disj hη0 hη1 hi hj hne)
  obtain ⟨L, ⟨r, hrinj, hr⟩, hL1, hL2⟩ := (hLev.and ((eventually_gt_atTop (2 ^ (n + 1))).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((2 + ε) * 2 ^ n * 2 / ε)))).exists
  set P : ℝ := (M : ℝ) ^ n with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hM1)
  have hLr : (2 : ℝ) ^ (n + 1) < L := by exact_mod_cast hL1
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hLP : (L : ℝ) ≤ L * P := le_mul_of_one_le_right (by positivity) hP1
  have hlo : (0 : ℝ) < L * P - 2 ^ n := by
    rw [pow_succ] at hLr; linarith
  have hhi : (L : ℝ) * ((M : ℝ) + 1) ^ n + 2 ^ n < (1 + ε) * (L * P - 2 ^ n) := by
    have h1 : (L : ℝ) * ((M : ℝ) + 1) ^ n ≤ L * ((1 + ε / 2) * P) :=
      mul_le_mul_of_nonneg_left hMr (by positivity)
    have h3 : (2 + ε) * 2 ^ n * 2 / ε < L := hL2
    rw [div_lt_iff₀ hε] at h3
    nlinarith
  -- exponent bounds
  have hbd : ∀ i : ℕ, i ≤ n →
      ((L : ℝ) * P - 2 ^ n ≤ aE n M L i ∧ (aE n M L i : ℝ) ≤ L * ((M : ℝ) + 1) ^ n + 2 ^ n) ∧
      ((L : ℝ) * P - 2 ^ n ≤ bE n M L i ∧ (bE n M L i : ℝ) ≤ L * ((M : ℝ) + 1) ^ n + 2 ^ n) := by
    intro i hi
    have h1 := aE_bounds (L := L) hM1 hL1 hi
    have h2 := bE_bounds (L := L) hM1 hi (n := n)
    refine ⟨h1, ?_, ?_⟩ <;> linarith [h2.1, h2.2]
  have hlt : ∀ i : Fin (n + 1), (i : ℕ) ≤ n := fun i => Nat.lt_succ_iff.1 i.2
  have hpos : ∀ e : ℕ, (L : ℝ) * P - 2 ^ n ≤ e → 0 < e := fun e he => by
    have : (0 : ℝ) < e := lt_of_lt_of_le hlo he
    exact_mod_cast this
  have M2 : 2 ≤ M := hM2
  have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hL1
  have inj_of : ∀ e : ℕ → ℕ, (∀ S S' : Finset ℕ, S ⊆ range (n + 1) → S' ⊆ range (n + 1) →
      ∑ i ∈ S, e i = ∑ i ∈ S', e i → S = S') →
      ∀ S T : Finset (Fin (n + 1)), ∑ i ∈ S, e i = ∑ i ∈ T, e i → S = T := by
    intro e he S T h
    have hsub : ∀ U : Finset (Fin (n + 1)), U.map Fin.valEmbedding ⊆ range (n + 1) := by
      intro U x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_range.2 i.2
    have := he _ _ (hsub S) (hsub T) (by simpa [Finset.sum_map] using h)
    exact (Finset.map_inj.1 this)
  classical
  have hroot : ∀ x : ℝ, 0 < x → Ff n M L x = 0 →
      ∏ i : Fin (n + 1), (1 + x ^ aE n M L i) - ∏ i : Fin (n + 1), (1 + x ^ bE n M L i) = 0 := by
    intro x _ hx
    rw [Fin.prod_univ_eq_prod_range (fun i => 1 + x ^ aE n M L i) (n + 1),
      Fin.prod_univ_eq_prod_range (fun i => 1 + x ^ bE n M L i) (n + 1)]
    exact hx
  refine ⟨fun i => aE n M L i, fun i => bE n M L i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => hpos _ (hbd i (hlt i)).1.1
  · exact fun i => hpos _ (hbd i (hlt i)).2.1
  · intro i j h
    exact Fin.ext (aE_injOn M2 hL1 (hlt i) (hlt j) h)
  · intro i j h
    exact Fin.ext (bE_injOn M2 hLpos (hlt i) (hlt j) h)
  · intro i j
    exact aE_ne_bE M2 hL1 (hlt i) (hlt j)
  · intro x hx y hy
    have hx' : x ∈ _ := hx
    have hxb : (x : ℝ) ≤ L * ((M : ℝ) + 1) ^ n + 2 ^ n := by
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (hbd i (hlt i)).1.2
      · exact (hbd i (hlt i)).2.2
    have hyb : (L : ℝ) * P - 2 ^ n ≤ y := by
      rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (hbd i (hlt i)).1.1
      · exact (hbd i (hlt i)).2.1
    have := mul_le_mul_of_nonneg_left hyb (by linarith : (0 : ℝ) ≤ 1 + ε)
    linarith
  · rw [Fin.sum_univ_eq_sum_range (fun i => aE n M L i) (n + 1),
      Fin.sum_univ_eq_sum_range (fun i => bE n M L i) (n + 1)]
    exact sum_aE_eq hn1 hL1 hM1
  · exact inj_of (aE n M L) (fun S S' h1 h2 h => aE_sum_inj M2 hL1 h1 h2 h)
  · exact inj_of (bE n M L) (fun S S' h1 h2 h => bE_sum_inj M2 hLpos h1 h2 h)
  · refine ⟨s.image r ∪ s.image (fun i => 1 / r i), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨h0, _, h2⟩ := hr i hi
        exact ⟨h0, hroot _ h0 h2⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨h0, _, h2⟩ := hr i hi
        have hp : 0 < 1 / r i := by positivity
        exact ⟨hp, hroot _ hp (Ff_inv hn1 hL1 hM1 h0 h2)⟩
    · have hdisj : Disjoint (s.image r) (s.image (fun i => 1 / r i)) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 hx'
        obtain ⟨_, hi1, _⟩ := hr i hi
        obtain ⟨hj0, hj1, _⟩ := hr j hj
        have : 1 < 1 / r j := by rw [lt_div_iff₀ hj0]; linarith
        linarith
      have hc1 : (s.image r).card = s.card := Finset.card_image_of_injOn hrinj
      have hc2 : (s.image (fun i => 1 / r i)).card = s.card := by
        refine Finset.card_image_of_injOn fun i hi j hj h => hrinj hi hj ?_
        have h0 := (hr i hi).1
        have h0' := (hr j hj).1
        simp only [one_div] at h
        exact inv_injective h
      rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
      have := hcount
      push_cast at this ⊢
      linarith

end

end KoiranRealTau
