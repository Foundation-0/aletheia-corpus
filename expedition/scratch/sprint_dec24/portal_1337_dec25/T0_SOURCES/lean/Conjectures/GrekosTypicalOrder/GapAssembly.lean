import Conjectures.GrekosTypicalOrder.GapLabels

/-!
# The gap step from the labels

`GapLabelsStatement` is the finite combinatorial statement of `gap.md` / `finite.md`.
`gapStatement_of_labels` derives `GapStatement N (InvK N 2) (InvK N 1)` from it, using `gap_cmK`,
`final_thin` and `final_cover`.
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

/-- The finite labels exist whenever the input of `gap_cmK` is given. -/
def GapLabelsStatement : Prop :=
  ∀ (O C : Finset ℕ) (T : Set ℕ) (M b q c : ℕ), GapInput O C T M b q c →
    GapLabelsExist O C T b q c

theorem four_mono {S S' : Set ℕ} {n b : ℕ} (h : S ⊆ S') (hn : n ∉ 4 • (S' \ {b})) :
    n ∉ 4 • (S \ {b}) := by
  intro h4
  obtain ⟨x, hx, y, hy, z, hz, w, hw, hs⟩ := mem_four.1 h4
  exact hn (mem_four.2 ⟨x, ⟨h hx.1, hx.2⟩, y, ⟨h hy.1, hy.2⟩, z, ⟨h hz.1, hz.2⟩, w,
    ⟨h hw.1, hw.2⟩, hs⟩)

theorem gapStatement_of_labels (hL : GapLabelsStatement) (N : ℕ) :
    Architecture.GapStatement N (Architecture.InvK N 2) (Architecture.InvK N 1) := by
  intro s hs i hi Λ
  have hs0 := hs
  obtain ⟨D0, m0, d0, lo0, f0, Ex0, _, _, _, _, hEM, hmE, _, _, htail, _, _, _, _⟩ := hs
  obtain ⟨D, m, q, lo, c, Ex, A, O, T, f', hm, hmD, hm8, hq8, hqD, hq6, hlo6, hExlo, hAl, hAc,
    hEO, hOEt, hOcl, hOb, hT, hmarks, hun, hcov, hRich, hSL⟩ := gap_cmK N hs0 hi
  have hq0 : 0 < q := by omega
  set C : Finset ℕ := (range s.cnt).image s.mark with hCdef
  set b := s.mark i with hbdef
  have hCmem : ∀ x ∈ C, ∃ k < s.cnt, s.mark k = x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    exact ⟨k, mem_range.1 hk, rfl⟩
  have hCE : ∀ x ∈ C, x ∈ s.E := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := hCmem x hx
    exact hmE k hk
  have hCO : C ⊆ O := fun x hx => hEO (hCE x hx)
  have hbC : b ∈ C := mem_image.2 ⟨i, mem_range.2 hi, rfl⟩
  have hin : GapInput O C T s.M b q c :=
    { hCO := hCO, hbC := hbC, hq6 := hq6, hq0 := hq0, hq24 := by omega, hOcl := hOcl, hOb := hOb
      hTc := fun t ht => (hT t ht).1
      hTM := fun t ht => (hT t ht).2.1
      hTO := fun t ht => (hT t ht).2.2
      hmarks := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := hCmem x hx
        exact hmarks k hk
      hun := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := hCmem x hx
        exact hun k hk }
  obtain ⟨Kc, hKc⟩ := hL O C T s.M b q c hin
  obtain ⟨T0, hT0⟩ := superlog_dominates (hSL 1 one_pos) (2 * Kc ^ 2) (6 * Kc ^ 2)
  set Lh := max lo T0 with hLhdef
  set L := O.sup id + Lh with hLdef
  obtain ⟨T1, hT1⟩ := superlog_dominates (hSL 1 one_pos)
    (2 * (9 * (Kc + L + 1) ^ 3) + 2 * Kc ^ 2) (6 * Kc ^ 2)
  set J := max (max L s.M) T1 with hJdef
  obtain ⟨F, n, hOF, hFc, hFOJ, hΛn, hncl, hFb, hFT, hUn, hOm, hook⟩ := hKc J Lh Λ
  have hloLh : lo ≤ Lh := le_max_left _ _
  have hLJ : L ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have hMJ : s.M ≤ J := (le_max_right _ _).trans (le_max_left _ _)
  have hFsq : F.card ^ 2 ≤ Kc ^ 2 := Nat.pow_le_pow_left hFc 2
  have hcl6 : 6 * F.card ^ 2 ≤ 6 * Kc ^ 2 := by omega
  have hLh : ∀ s', Lh ≤ s' → 2 * F.card ^ 2 + Gf (6 * F.card ^ 2) s' ≤ f' 1 s' := by
    intro s' hs'
    have h1 := hT0 s' ((le_max_right _ _).trans hs')
    have h2 := Gf_mono (Δ := 6 * F.card ^ 2) (Δ' := 6 * Kc ^ 2) hcl6 s'
    omega
  have hJh : ∀ s', J ≤ s' →
      2 * (9 * (F.card + L + 1) ^ 3) + 2 * F.card ^ 2 + Gf (6 * F.card ^ 2) s' ≤ f' 1 s' := by
    intro s' hs'
    have h1 := hT1 s' ((le_max_right _ _).trans hs')
    have h2 := Gf_mono (Δ := 6 * F.card ^ 2) (Δ' := 6 * Kc ^ 2) hcl6 s'
    have h3 : (F.card + L + 1) ^ 3 ≤ (Kc + L + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hCF : C ⊆ F := hCO.trans hOF
  have hbc : ¬ b ≡ c [MOD q] := (hmarks i hi).1
  obtain ⟨I, hIT, hIun, hIom, hpair, hIrich⟩ := final_thin (T := T) (F := F) (C := C) (D' := D * q)
    (q := q) (c := c) (lo := lo) (b := b) (n := n) (L := L) (J := J) (Lh := Lh) (Ex := Ex)
    (f' := f') hRich (fun t ht => (hT t ht).1) (fun t ht => by have := (hT t ht).2.1; omega)
    hCF (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := hCmem x hx
      exact (hmarks k hk).1) hbc hFb hncl hFT hLJ hUn hOm hlo6 hloLh hLh hJh
  have hOL : ∀ o ∈ O, o + Lh ≤ L := by
    intro o ho
    have := Finset.le_sup (f := id) ho
    simp only [id] at this
    omega
  have hExlt : ∀ z ∈ Ex, z < Lh := fun z hz => (hExlo z hz).trans_le hloLh
  have hcover := final_cover (F := F) (O := O) (C := C) (T := T) (I := I) (Ex := Ex) (q := q)
    (c := c) (b := b) (n := n) (L := L) (Lh := Lh) (N := N) hq0 hCO hOF hOcl hOL hncl
    (by have := hlo6; omega) hExlt hcov hpair hook
  set M' := F.sup id + n + L + s.M with hM'
  have hFM : ∀ f ∈ F, f ≤ M' := by
    intro f hf
    have := Finset.le_sup (f := id) hf
    simp only [id] at this
    omega
  set Bs : Finset ℕ := F ∪ finalTl T L ∪ (range (M' + 1)).filter (· ∈ I) with hBs
  have hset : ((Bs.filter (· ≤ M') : Finset ℕ) : Set ℕ) ∪ {w | w ∈ I ∧ M' < w} =
      (F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I) := by
    ext x
    simp only [Set.mem_union, Finset.mem_coe, mem_filter, hBs, mem_union, mem_range,
      mem_finalTl, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨((h | h) | h), _⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.2)
      · exact Or.inr (Or.inr h.1)
    · rintro (h | h | h)
      · exact Or.inl ⟨Or.inl (Or.inl h), hFM x h⟩
      · exact Or.inl ⟨Or.inl (Or.inr h), by omega⟩
      · by_cases hx : x ≤ M'
        · exact Or.inl ⟨Or.inr ⟨by omega, h⟩, hx⟩
        · exact Or.inr ⟨h, by omega⟩
  have hBmem : ∀ x, x ∈ Bs.filter (· ≤ M') ↔ x ∈ Bs ∧ x ≤ M' := fun x => mem_filter
  have hbF : b ∈ F := hCF hbC
  have hD0 : 0 < D := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0] at hqD
    have : q = 1 := by simpa using hqD
    omega)
  refine ⟨⟨M', Bs.filter (· ≤ M'), s.cnt, s.mark, {w | w ∈ I ∧ M' < w}⟩, Bs, n, ?_, rfl, rfl,
    (by show s.M ≤ M'; omega), hΛn, ?_, ?_, fun x => hBmem x, ?_, ?_, ?_⟩
  · -- the new invariant
    refine ⟨D * q, q, c, lo, fun k s' => ((f' k s' - (2 * (finalDel T F C b n L).card +
      (finalDs F C).card)) / Gf ((finalZs F C b n).card + 2 * (finalDs F C).card) s') - (M' + 1),
      Ex ∪ finalZs F C b n, hq0, ?_, dvd_mul_left _ _, (show 8 * (s.cnt + 2) < q by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact Nat.mul_pos hD0 hq0
    · intro e he; exact (mem_filter.1 he).2
    · intro k hk
      exact mem_filter.2 ⟨mem_union_left _ (mem_union_left _ (hOF (hCO (mem_image.2
        ⟨k, mem_range.2 hk, rfl⟩)))), hFM _ (hOF (hCO (mem_image.2 ⟨k, mem_range.2 hk, rfl⟩)))⟩
    · intro r
      obtain ⟨o, ho, hor⟩ := hOcl r
      exact ⟨o, mem_filter.2 ⟨mem_union_left _ (mem_union_left _ (hOF ho)), hFM _ (hOF ho)⟩, hor⟩
    · intro k hk
      exact (hmarks k hk).1
    · intro v hv
      exact ⟨hv.2, (hT v (hIT hv.1)).1⟩
    · intro k hk
      rw [hset]
      exact hIun _ (mem_image.2 ⟨k, mem_range.2 hk, rfl⟩)
    · intro g hg
      rw [hset]
      exact hcover g hg
    · exact richI_drop_low hIrich M'
    · intro k hk
      exact superlog_thin (hSL k hk) _ _ _
  · show n ≤ M'
    omega
  · -- agreement below s.M
    intro x hx
    constructor
    · intro hxB
      have hxT : x ∉ T := fun h => by have := (hT x h).2.1; omega
      rcases mem_union.1 hxB with h | h
      · rcases mem_union.1 h with h | h
        · rcases hFOJ x h with ho | ho
          · rcases hOEt (Finset.mem_coe.2 ho) with h' | h'
            · exact Finset.mem_coe.1 h'
            · exact absurd (htail x h').1 (by omega)
          · omega
        · exact absurd (mem_finalTl.1 h).1 hxT
      · exact absurd (hIT (mem_filter.1 h).2) hxT
    · intro hxE
      exact mem_union_left _ (mem_union_left _ (hOF (hEO hxE)))
  · exact mem_union_left _ (mem_union_left _ hbF)
  · intro g hg hgM
    refine three_of_small (hcover g hg) ?_
    intro x hx hxg
    rcases hx with hx | hx | hx
    · exact mem_union_left _ (mem_union_left _ (Finset.mem_coe.1 hx))
    · exact mem_union_left _ (mem_union_right _ (mem_finalTl.2 hx))
    · exact mem_union_right _ (mem_filter.2 ⟨mem_range.2 (by have : g ≤ M' := hgM; omega), hx⟩)
  · refine four_mono (S' := (F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I)) ?_ hIom
    intro x hx
    rcases mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · rcases mem_union.1 h with h | h
      · exact Or.inl (Finset.mem_coe.2 h)
      · exact Or.inr (Or.inl (mem_finalTl.1 h))
    · exact Or.inr (Or.inr (mem_filter.1 h).2)

