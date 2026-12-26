import Conjectures.GrekosTypicalOrder.LogGroups

/-!
# A convergent weight for index families with thresholds `4 k^4 + 2`
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem sum_inv_sq_Icc_le : ∀ B : ℕ, ∑ k ∈ Icc 1 B, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  intro B
  have h := sum_inv_sq_Ico 2 le_rfl (B + 2) (by omega)
  have hsub : Icc 1 B ⊆ insert 1 (Ico 2 (B + 2)) := by
    intro k hk
    simp only [mem_Icc, mem_insert, mem_Ico] at hk ⊢
    omega
  calc ∑ k ∈ Icc 1 B, (1 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ insert 1 (Ico 2 (B + 2)), (1 : ℝ) / (k : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 1 / ((1 : ℕ) : ℝ) ^ 2 + ∑ k ∈ Ico 2 (B + 2), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [sum_insert (by simp)]
    _ ≤ 2 := by
        have hB : (0 : ℝ) ≤ 1 / (((B + 2 : ℕ) : ℝ) - 1) := by
          have : (1 : ℝ) ≤ ((B + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg B : (0:ℝ) ≤ B)]
          positivity
        norm_num at h ⊢
        have h2 : (0 : ℝ) ≤ ((B : ℝ) + 2 - 1)⁻¹ :=
          inv_nonneg.2 (by linarith [(Nat.cast_nonneg B : (0:ℝ) ≤ B)])
        linarith

theorem sum_idx_lt (Idx : Finset (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ t ∈ Idx, t.2.2.1 < t.2.1 ∧ t.2.2.2 < t.2.1 ∧ 4 * t.2.1 ^ 4 + 2 ≤ t.1) :
    ∑ t ∈ Idx, (1 : ℝ) / (t.1 : ℝ) ^ 2 < 1 := by
  set B := Idx.sup (fun t => t.2.1) with hB
  set Y := Idx.sup (fun t => t.1) + 3 with hY
  set Tgt : Finset (ℕ × ℕ) := Icc 1 B ×ˢ Ico 2 Y with hTgt
  have hmap : ∀ t ∈ Idx, (fun t : ℕ × ℕ × ℕ × ℕ => (t.2.1, t.1)) t ∈ Tgt := by
    intro t ht
    obtain ⟨h1, _, h3⟩ := h t ht
    have hk : t.2.1 ≤ B := le_sup (f := fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) ht
    have hs : t.1 ≤ Idx.sup (fun t => t.1) := le_sup (f := fun t : ℕ × ℕ × ℕ × ℕ => t.1) ht
    have hk4 : t.2.1 ≤ t.2.1 ^ 4 := Nat.le_self_pow (by norm_num) _
    simp only [hTgt, mem_product, mem_Icc, mem_Ico]
    omega
  rw [← sum_fiberwise_of_maps_to hmap]
  have hinner : ∀ κ ∈ Tgt,
      ∑ t ∈ Idx.filter (fun t => (t.2.1, t.1) = κ), (1 : ℝ) / (t.1 : ℝ) ^ 2 ≤
        if 4 * κ.1 ^ 4 + 2 ≤ κ.2 then (κ.1 : ℝ) ^ 2 * (1 / (κ.2 : ℝ) ^ 2) else 0 := by
    intro κ _
    set F := Idx.filter (fun t => (t.2.1, t.1) = κ) with hF
    have hconst : ∀ t ∈ F, (1 : ℝ) / (t.1 : ℝ) ^ 2 = 1 / (κ.2 : ℝ) ^ 2 := by
      intro t ht
      have := (mem_filter.1 ht).2
      rw [← this]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    split_ifs with hc
    · have hcard : F.card ≤ κ.1 ^ 2 := by
        calc F.card ≤ (range κ.1 ×ˢ range κ.1).card := by
              refine card_le_card_of_injOn (fun t => (t.2.2.1, t.2.2.2)) ?_ ?_
              · intro t ht
                have ht' := mem_filter.1 (Finset.mem_coe.1 ht)
                have := ht'.2
                obtain ⟨h1, h2, _⟩ := h t ht'.1
                have hk : t.2.1 = κ.1 := by rw [← this]
                simp only [Finset.mem_coe, mem_product, mem_range]
                omega
              · intro t ht t' ht' hh
                have ht1 := mem_filter.1 (Finset.mem_coe.1 ht)
                have ht2 := mem_filter.1 (Finset.mem_coe.1 ht')
                simp only [Prod.mk.injEq] at hh
                have e1 : t.2.1 = t'.2.1 := by
                  have a := ht1.2; have b := ht2.2
                  have := congrArg Prod.fst (a.trans b.symm)
                  simpa using this
                have e2 : t.1 = t'.1 := by
                  have a := ht1.2; have b := ht2.2
                  have := congrArg Prod.snd (a.trans b.symm)
                  simpa using this
                obtain ⟨a, b, c, d⟩ := t
                obtain ⟨a', b', c', d'⟩ := t'
                simp only at e1 e2 hh
                simp only [Prod.mk.injEq]
                exact ⟨e2, e1, hh.1, hh.2⟩
          _ = κ.1 ^ 2 := by simp [pow_two]
      have : (F.card : ℝ) ≤ (κ.1 : ℝ) ^ 2 := by exact_mod_cast hcard
      exact mul_le_mul_of_nonneg_right this (by positivity)
    · have : F = ∅ := by
        rw [hF, filter_eq_empty_iff]
        intro t ht hh
        obtain ⟨_, _, h3⟩ := h t ht
        apply hc
        have a := congrArg Prod.fst hh
        have b := congrArg Prod.snd hh
        simp only at a b
        rw [← a, ← b]; exact h3
      rw [this]; simp
  refine lt_of_le_of_lt (sum_le_sum hinner) ?_
  rw [hTgt, sum_product]
  have hk : ∀ k ∈ Icc 1 B, ∑ s ∈ Ico 2 Y,
      (if 4 * (k, s).1 ^ 4 + 2 ≤ (k, s).2 then ((k, s).1 : ℝ) ^ 2 * (1 / ((k, s).2 : ℝ) ^ 2) else 0)
        ≤ 1 / (4 * (k : ℝ) ^ 2) := by
    intro k hkB
    have hk1 : 1 ≤ k := (mem_Icc.1 hkB).1
    set L := 4 * k ^ 4 + 2 with hL
    simp only
    rw [← sum_filter]
    have hsub : (Ico 2 Y).filter (fun s => L ≤ s) ⊆ Ico L (max L Y) := by
      intro s hs
      simp only [mem_filter, mem_Ico] at hs ⊢
      omega
    have hL2 : 2 ≤ L := by omega
    calc ∑ s ∈ (Ico 2 Y).filter (fun s => L ≤ s), (k : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2)
        = (k : ℝ) ^ 2 * ∑ s ∈ (Ico 2 Y).filter (fun s => L ≤ s), 1 / (s : ℝ) ^ 2 := by
          rw [mul_sum]
      _ ≤ (k : ℝ) ^ 2 * ∑ s ∈ Ico L (max L Y), 1 / (s : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (k : ℝ) ^ 2 * (1 / ((L : ℝ) - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := sum_inv_sq_Ico L hL2 (max L Y) (le_max_left _ _)
          have hpos : (0 : ℝ) ≤ 1 / (((max L Y : ℕ) : ℝ) - 1) := by
            have : (1 : ℝ) ≤ ((max L Y : ℕ) : ℝ) - 1 := by
              have : (3 : ℝ) ≤ ((max L Y : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 3 ≤ max L Y)
              linarith
            positivity
          linarith
      _ ≤ 1 / (4 * (k : ℝ) ^ 2) := by
          have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          have hL' : (L : ℝ) - 1 = 4 * (k : ℝ) ^ 4 + 1 := by
            rw [hL]; push_cast; ring
          rw [hL', mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos (by linarith : (0 : ℝ) < k) 4]
  calc ∑ k ∈ Icc 1 B, ∑ s ∈ Ico 2 Y,
        (if 4 * (k, s).1 ^ 4 + 2 ≤ (k, s).2 then ((k, s).1 : ℝ) ^ 2 * (1 / ((k, s).2 : ℝ) ^ 2)
          else 0)
      ≤ ∑ k ∈ Icc 1 B, 1 / (4 * (k : ℝ) ^ 2) := sum_le_sum hk
    _ = (1 / 4) * ∑ k ∈ Icc 1 B, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl (fun k hk => ?_)
        have : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk).1
        field_simp
    _ ≤ (1 / 4) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le B) (by norm_num)
    _ < 1 := by norm_num

end GrekosTypicalOrder
