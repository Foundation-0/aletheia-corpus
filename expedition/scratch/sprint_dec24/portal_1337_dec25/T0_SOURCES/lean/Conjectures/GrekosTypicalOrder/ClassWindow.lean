import Conjectures.GrekosTypicalOrder.ThinningNat
import Conjectures.GrekosTypicalOrder.PairCount

/-!
# Thinning a window of a residue class

Concrete form of the thinning lemma of `pairs.md` for the window
`T = {t ∈ [J, Y] : t ≡ d (mod m)} \ Del` of a residue class.  The constraints are
* forbidden sums `Zs` (no two members of `I` sum into `Zs`),
* forbidden differences `Ds` (no two members of `I` differ by an element of `Ds`),
* single-vertex deletions `Del` (removed from the window beforehand).

For every prescribed sum `s` in the class `2d` mod `m`, away from `Zs`, in `[2J, Y + J]`,
the thinned set `I` contains two distinct elements with sum `s`, provided
`∑ s, (1 - 2^{-(2Δ+2)})^{⌊c s / (2(Δ+1)²)⌋} < 1`, where `Δ = |Zs| + 2|Ds|` and
`c s = ((s+1)/2 - J)/m - 2|Del| - |Ds|`.
-/

namespace GrekosTypicalOrder

open Finset Classical

/-- Thinning of a window of a residue class. -/
theorem thin_class_window {m : ℕ} (hm : 0 < m) (d J Y : ℕ) (Zs Ds Del Sums : Finset ℕ)
    (h0 : 0 ∉ Ds)
    (hZ : ∀ z ∈ Zs, ∀ v, v ∈ ((Ico J (Y + 1)).filter (fun x => x ≡ d [MOD m])) \ Del →
      2 * v ≠ z)
    (hS : ∀ s ∈ Sums, s ≡ 2 * d [MOD m] ∧ s ∉ Zs ∧ 2 * J ≤ s ∧ s ≤ Y + J)
    (hsum : ∑ s ∈ Sums, (1 - (1 / 2 : ℝ) ^ (2 * (Zs.card + 2 * Ds.card) + 2)) ^
      ((((s + 1) / 2 - J) / m - 2 * Del.card - Ds.card) /
        (2 * (Zs.card + 2 * Ds.card + 1) ^ 2)) < 1) :
    ∃ I : Finset ℕ, I ⊆ ((Ico J (Y + 1)).filter (fun x => x ≡ d [MOD m])) \ Del ∧
      (∀ u ∈ I, ∀ v ∈ I, u + v ∉ Zs ∧ v - u ∉ Ds) ∧
      ∀ s ∈ Sums, ∃ u ∈ I, ∃ v ∈ I, u < v ∧ u + v = s := by
  set T : Finset ℕ := ((Ico J (Y + 1)).filter (fun x => x ≡ d [MOD m])) \ Del with hT
  let Adj : ℕ → ℕ → Prop := fun u w => u + w ∈ Zs ∨ u - w ∈ Ds ∨ w - u ∈ Ds
  let Nb : ℕ → Finset ℕ := fun u => T.filter (fun w => Adj u w)
  set Δ := Zs.card + 2 * Ds.card with hΔ
  have hdeg : ∀ v ∈ T, ((Nb v).filter (fun x => x ∈ T)).card ≤ Δ := by
    intro v _
    have hsub : (Nb v).filter (fun x => x ∈ T) ⊆
        Zs.image (fun z => z - v) ∪ Ds.image (fun δ => v + δ) ∪ Ds.image (fun δ => v - δ) := by
      intro w hw
      simp only [Nb, mem_filter, Adj] at hw
      obtain ⟨⟨_, h⟩, _⟩ := hw
      simp only [mem_union, mem_image]
      rcases h with h | h | h
      · left; left; exact ⟨_, h, by omega⟩
      · right
        have : 0 < v - w := Nat.pos_of_ne_zero (fun e => h0 (e ▸ h))
        exact ⟨_, h, by omega⟩
      · left; right
        have : 0 < w - v := Nat.pos_of_ne_zero (fun e => h0 (e ▸ h))
        exact ⟨_, h, by omega⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Zs.image (fun z => z - v) ∪ Ds.image (fun δ => v + δ)).card +
          (Ds.image (fun δ => v - δ)).card := card_union_le _ _
      _ ≤ (Zs.image (fun z => z - v)).card + (Ds.image (fun δ => v + δ)).card +
          (Ds.image (fun δ => v - δ)).card := by
            have := card_union_le (Zs.image (fun z => z - v)) (Ds.image (fun δ => v + δ)); omega
      _ ≤ Zs.card + Ds.card + Ds.card := by
            have := card_image_le (s := Zs) (f := fun z => z - v)
            have := card_image_le (s := Ds) (f := fun δ => v + δ)
            have := card_image_le (s := Ds) (f := fun δ => v - δ)
            omega
      _ = Δ := by omega
  have hirr : ∀ v ∈ T, v ∉ Nb v := by
    intro v hv h
    simp only [Nb, mem_filter, Adj] at h
    rcases h.2 with h | h | h
    · exact hZ _ h v hv (by omega)
    · exact h0 (by simpa using h)
    · exact h0 (by simpa using h)
  have hsymm : ∀ u ∈ T, ∀ v ∈ T, v ∈ Nb u → u ∈ Nb v := by
    intro u hu v hv h
    simp only [Nb, mem_filter, Adj] at h ⊢
    refine ⟨hu, ?_⟩
    rcases h.2 with h | h | h
    · left; rwa [add_comm]
    · right; right; exact h
    · right; left; exact h
  let L : ℕ → ℕ := fun s => ((s + 1) / 2 - J) / m
  let U : ℕ → Finset ℕ := fun s =>
    ((Ico J (J + L s * m)).filter (fun x => x ≡ d [MOD m])).filter
      (fun u => u ∉ Del ∧ s - u ∉ Del ∧ s - 2 * u ∉ Ds)
  have hLm : ∀ s, J + L s * m ≤ max J ((s + 1) / 2) := by
    intro s
    have h1 : L s * m ≤ (s + 1) / 2 - J := Nat.div_mul_le_self _ _
    omega
  have hUcard : ∀ s, L s - 2 * Del.card - Ds.card ≤ (U s).card := by
    intro s
    have hbase := le_card_Ico_modEq hm d J (L s)
    have hsplit := card_filter_add_card_filter_not
      (s := (Ico J (J + L s * m)).filter (fun x => x ≡ d [MOD m]))
      (fun u => u ∉ Del ∧ s - u ∉ Del ∧ s - 2 * u ∉ Ds)
    have hbad : ((Ico J (J + L s * m)).filter (fun x => x ≡ d [MOD m])).filter
        (fun u => ¬ (u ∉ Del ∧ s - u ∉ Del ∧ s - 2 * u ∉ Ds)) ⊆
        Del ∪ Del.image (fun w => s - w) ∪ Ds.image (fun δ => (s - δ) / 2) := by
      intro u hu
      simp only [mem_filter, mem_Ico] at hu
      obtain ⟨⟨⟨_, hu2⟩, _⟩, hn⟩ := hu
      have hus : 2 * u ≤ s := by
        have := hLm s
        have h5 : u < max J ((s + 1) / 2) := by omega
        rcases lt_max_iff.1 h5 with h | h <;> omega
      simp only [mem_union, mem_image]
      by_cases h1 : u ∈ Del
      · left; left; exact h1
      by_cases h2 : s - u ∈ Del
      · left; right; exact ⟨_, h2, by omega⟩
      · have h3 : s - 2 * u ∈ Ds := by
          by_contra h3; exact hn ⟨h1, h2, h3⟩
        right; exact ⟨_, h3, by omega⟩
    have hbc : (((Ico J (J + L s * m)).filter (fun x => x ≡ d [MOD m])).filter
        (fun u => ¬ (u ∉ Del ∧ s - u ∉ Del ∧ s - 2 * u ∉ Ds))).card ≤
        Del.card + Del.card + Ds.card := by
      calc _ ≤ _ := card_le_card hbad
        _ ≤ (Del ∪ Del.image (fun w => s - w)).card + (Ds.image (fun δ => (s - δ) / 2)).card :=
            card_union_le _ _
        _ ≤ Del.card + (Del.image (fun w => s - w)).card + (Ds.image (fun δ => (s - δ) / 2)).card := by
            have := card_union_le Del (Del.image (fun w => s - w)); omega
        _ ≤ Del.card + Del.card + Ds.card := by
            have := card_image_le (s := Del) (f := fun w => s - w)
            have := card_image_le (s := Ds) (f := fun δ => (s - δ) / 2)
            omega
    simp only [U]
    omega
  have hmemU : ∀ s ∈ Sums, ∀ u ∈ U s, u ∈ T ∧ s - u ∈ T ∧ u < s - u ∧ s - u ∉ Nb u := by
    intro s hs u hu
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hS s hs
    simp only [U, mem_filter, mem_Ico] at hu
    obtain ⟨⟨⟨hu1, hu2⟩, hu3⟩, hDel1, hDel2, hDs⟩ := hu
    have hLs := hLm s
    have hu2' : u < (s + 1) / 2 := by
      have : u < max J ((s + 1) / 2) := by omega
      rcases le_max_iff.1 this.le with h | h
      · omega
      · omega
    have hu2'' : 2 * u < s := by omega
    have huY : u ≤ Y := by omega
    have hmod : s - u ≡ d [MOD m] := by
      have h1 : s - u + u ≡ 2 * d [MOD m] := by
        rw [show s - u + u = s by omega]; exact hs1
      have h2 : s - u + u ≡ d + d [MOD m] := by rw [← two_mul]; exact h1
      exact Nat.ModEq.add_right_cancel hu3 h2
    have hT1 : u ∈ T := by
      simp only [hT, mem_sdiff, mem_filter, mem_Ico]
      exact ⟨⟨⟨hu1, by omega⟩, hu3⟩, hDel1⟩
    have hT2 : s - u ∈ T := by
      simp only [hT, mem_sdiff, mem_filter, mem_Ico]
      exact ⟨⟨⟨by omega, by omega⟩, hmod⟩, hDel2⟩
    refine ⟨hT1, hT2, by omega, ?_⟩
    intro h
    simp only [Nb, mem_filter, Adj] at h
    rcases h.2 with h | h | h
    · exact hs2 (by rwa [show u + (s - u) = s by omega] at h)
    · exact h0 (by rwa [show u - (s - u) = 0 by omega] at h)
    · exact hDs (by rwa [show s - u - u = s - 2 * u by omega] at h)
  obtain ⟨I, hIT, hIind, hIcov⟩ := exists_independent_covering_nat T Nb Δ hdeg hirr hsymm
    Sums U hmemU (by
      refine lt_of_le_of_lt (sum_le_sum fun s hs => ?_) hsum
      apply pow_le_pow_of_le_one (by
        have : (1 / 2 : ℝ) ^ (2 * Δ + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith) (by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * Δ + 2) := by positivity
        linarith)
      exact Nat.div_le_div_right (hUcard s))
  refine ⟨I, hIT, ?_, ?_⟩
  · intro u hu v hv
    have := hIind u hu v hv
    simp only [Nb, mem_filter, Adj, not_and, not_or] at this
    have h := this (hIT hv)
    exact ⟨h.1, h.2.2⟩
  · intro s hs
    obtain ⟨u, hu, hI1, hI2⟩ := hIcov s hs
    have := (hmemU s hs u hu).2.2.1
    exact ⟨u, hI1, s - u, hI2, this, by omega⟩

end GrekosTypicalOrder
