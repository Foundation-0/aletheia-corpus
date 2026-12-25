import Conjectures.GrekosTypicalOrder.ManyIx
import Conjectures.GrekosTypicalOrder.LogGroups

/-!
# Logarithmic groups for an indexed family of targets (with bounded multiplicity)
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem exists_independent_many_log_ix {ι : Type} (T : Finset ℕ) (Nb : ℕ → Finset ℕ) (Δ : ℕ)
    (hΔ : ∀ v ∈ T, ((Nb v).filter (fun x => x ∈ T)).card ≤ Δ)
    (hirr : ∀ v ∈ T, v ∉ Nb v)
    (hsymm : ∀ u ∈ T, ∀ v ∈ T, v ∈ Nb u → u ∈ Nb v)
    (Idx : Finset ι) (sm : ι → ℕ) (U : ι → Finset ℕ) (NS : ℕ)
    (hmult : ∀ s, (Idx.filter (fun t => sm t = s)).card ≤ NS)
    (hL : ∀ t ∈ Idx, NS + 2 ≤ sm t)
    (hU : ∀ t ∈ Idx, ∀ u ∈ U t, u ∈ T ∧ sm t - u ∈ T ∧ u < sm t - u ∧ sm t - u ∉ Nb u) :
    ∃ I : Finset ℕ, I ⊆ T ∧ (∀ u ∈ I, ∀ v ∈ I, v ∉ Nb u) ∧
      ∀ t ∈ Idx, (U t).card / Gf Δ (sm t) ≤
        ((U t).filter (fun u => u ∈ I ∧ sm t - u ∈ I)).card := by
  have hUs : ∀ t ∈ Idx, (U t).card ≤ sm t := by
    intro t ht
    calc (U t).card ≤ (range (sm t)).card := card_le_card (fun u hu => by
        have := (hU t ht u hu).2.2.1; rw [mem_range]; omega)
      _ = sm t := card_range _
  apply exists_independent_many_ix T Nb Δ hΔ hirr hsymm Idx sm U
    (fun t => (U t).card / Gf Δ (sm t)) (fun t => Gf Δ (sm t)) hU
    (fun t _ => Nat.div_mul_le_self _ _)
  have hterm : ∀ t ∈ Idx, ((U t).card / Gf Δ (sm t) : ℕ) *
      (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ (Gf Δ (sm t) / (2 * (Δ + 1) ^ 2)) ≤
        1 / (sm t : ℝ) ^ 2 := by
    intro t ht
    have h3 := hL t ht
    have hr : (((U t).card / Gf Δ (sm t) : ℕ) : ℝ) ≤ sm t := by
      have : (U t).card / Gf Δ (sm t) ≤ sm t :=
        (Nat.div_le_self _ _).trans (hUs t ht)
      exact_mod_cast this
    have hrho := rho_group_le Δ (sm t) (by omega)
    have hs0 : (0 : ℝ) < sm t := by exact_mod_cast (by omega : 0 < sm t)
    calc _ ≤ (sm t : ℝ) * (1 / (sm t : ℝ) ^ 3) := by
          apply mul_le_mul hr hrho (pow_nonneg (by
            have h2 : (1 / 2 : ℝ) ^ (2 * Δ + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith) _) hs0.le
      _ = 1 / (sm t : ℝ) ^ 2 := by field_simp
  refine lt_of_le_of_lt (sum_le_sum hterm) ?_
  set Y := (Idx.image sm).sup id + NS + 3 with hY
  have hsub : Idx.image sm ⊆ Ico (NS + 2) Y := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    rw [mem_Ico]
    refine ⟨hL t ht, ?_⟩
    have : sm t ≤ (Idx.image sm).sup id := le_sup (f := id) (mem_image_of_mem sm ht)
    omega
  have hfib : ∑ t ∈ Idx, (1 : ℝ) / (sm t : ℝ) ^ 2 =
      ∑ s ∈ Idx.image sm, ((Idx.filter (fun t => sm t = s)).card : ℝ) * (1 / (s : ℝ) ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := sm) (t := Idx.image sm)
      (fun t ht => mem_image_of_mem sm ht)]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ) / (s : ℝ) ^ 2)
      (fun t ht => by rw [(mem_filter.1 ht).2])]
    simp
  rw [hfib]
  have hNS : (0 : ℝ) ≤ NS := Nat.cast_nonneg _
  calc _ ≤ ∑ s ∈ Idx.image sm, (NS : ℝ) * (1 / (s : ℝ) ^ 2) :=
        sum_le_sum (fun s _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast hmult s) (by positivity))
    _ = (NS : ℝ) * ∑ s ∈ Idx.image sm, 1 / (s : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ (NS : ℝ) * ∑ s ∈ Ico (NS + 2) Y, 1 / (s : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hNS
    _ < 1 := by
      have hY3 : NS + 2 ≤ Y := by omega
      have h := sum_inv_sq_Ico (NS + 2) (by omega) Y hY3
      have hY1 : (0 : ℝ) < (Y : ℝ) - 1 := by
        have : (3 : ℝ) ≤ Y := by exact_mod_cast (by omega : 3 ≤ Y)
        linarith
      have h' : 0 < 1 / ((Y : ℝ) - 1) := one_div_pos.2 hY1
      push_cast at h
      have hlt : ∑ s ∈ Ico (NS + 2) Y, 1 / (s : ℝ) ^ 2 < 1 / ((NS : ℝ) + 1) := by
        have : (NS : ℝ) + 2 - 1 = NS + 1 := by ring
        rw [this] at h; linarith
      have hpos : (0 : ℝ) < (NS : ℝ) + 1 := by positivity
      calc (NS : ℝ) * ∑ s ∈ Ico (NS + 2) Y, 1 / (s : ℝ) ^ 2
          ≤ (NS : ℝ) * (1 / ((NS : ℝ) + 1)) := by
            apply mul_le_mul_of_nonneg_left hlt.le hNS
        _ < 1 := by
            rw [mul_one_div, div_lt_one hpos]; linarith

end GrekosTypicalOrder
