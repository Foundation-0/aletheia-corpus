import Conjectures.GrekosTypicalOrder.FinalLists
import Conjectures.GrekosTypicalOrder.InvK
import Conjectures.GrekosTypicalOrder.Superlog
import Conjectures.GrekosTypicalOrder.AddMarkAux

/-!
# The final thinning of the gap step (`gap.md`, "Restoring coverage")
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

theorem final_thin {T : Set ℕ} {F C : Finset ℕ} {D' q c lo b n L J Lh : ℕ} {Ex : Finset ℕ}
    {f' : ℕ → ℕ → ℕ}
    (hT : RichI T (Architecture.okK D' q c) lo Ex f')
    (hTc : ∀ t ∈ T, t ≡ c [MOD q]) (hT0 : ∀ t ∈ T, 0 < t)
    (hCF : C ⊆ F) (hCc : ∀ x ∈ C, ¬ x ≡ c [MOD q]) (hbc : ¬ b ≡ c [MOD q])
    (hbalone : ∀ f ∈ F, f ≡ b [MOD q] → f = b) (hncl : n ≡ b + 3 * c [MOD q])
    (hFT : ∀ f ∈ F, f ∈ T → J < f) (hLJ : L ≤ J)
    (hUn : ∀ x ∈ C, UniqueAt ((F : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) x)
    (hOm : n ∉ 4 • (((F : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) \ {b}))
    (hlo6 : 6 ≤ lo) (hloLh : lo ≤ Lh)
    (hLh : ∀ s, Lh ≤ s → 2 * F.card ^ 2 + Gf (6 * F.card ^ 2) s ≤ f' 1 s)
    (hJh : ∀ s, J ≤ s →
      2 * (9 * (F.card + L + 1) ^ 3) + 2 * F.card ^ 2 + Gf (6 * F.card ^ 2) s ≤ f' 1 s) :
    ∃ I : Set ℕ, I ⊆ T ∧
      (∀ x ∈ C, UniqueAt ((F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I)) x) ∧
      n ∉ 4 • (((F : Set ℕ) ∪ ({t | t ∈ T ∧ t ≤ L} ∪ I)) \ {b}) ∧
      (∀ s, Lh ≤ s → s ≡ 2 * c [MOD q] → s ∉ Ex → s ∉ finalZs F C b n →
        ∃ u ∈ I, ∃ v ∈ I, u < v ∧ u + v = s) ∧
      RichI I (Architecture.okK D' q c) lo (Ex ∪ finalZs F C b n)
        (fun k s => (f' k s - (2 * (finalDel T F C b n L).card + (finalDs F C).card)) /
          Gf ((finalZs F C b n).card + 2 * (finalDs F C).card) s) := by
  have hd := finalData (T := T) (F := F) (C := C) (q := q) (c := c) (b := b) (n := n) (L := L) (J := J)
    hTc hCF hCc hbc hbalone hncl hFT
  have hgt := finalDel_gt hd hT0 hLJ hUn hOm
  have h0 : 0 ∉ finalDs F C := by simp [finalDs]
  have hZ : ∀ z ∈ finalZs F C b n, ∀ v ∈ T, v ∉ finalDel T F C b n L → 2 * v ≠ z := by
    intro z hz v hv hvD h
    apply hvD
    refine mem_filter.2 ⟨?_, hv⟩
    refine mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_right _ (mem_union_right _ (mem_union_right _ ?_))))))
    refine mem_image.2 ⟨z, mem_filter.2 ⟨hz, by omega⟩, by omega⟩
  obtain ⟨I, hIsub, hind, hIR⟩ := thin_rich_infinite_refK hT (fun k i j s h => h.2.2.2)
    (finalZs F C b n) (finalDs F C) (finalDel T F C b n L) h0 hZ
  have hIT : I ⊆ T := fun x hx => (hIsub hx).1
  have hID : ∀ w ∈ I, w ∉ finalDel T F C b n L := fun w hw h => (hIsub hw).2 (Finset.mem_coe.2 h)
  have hCZ := card_finalZs_le F C b n hCF
  have hCD := card_finalDs_le F C hCF
  have hCDel := card_finalDel_le T F C b n L hCF
  refine ⟨I, hIT, final_unique hd hLJ hUn hIT hind hID, final_omit hd hLJ hOm hIT hind hID,
    ?_, ?_⟩
  · intro s hs hs2 hsEx hsZ
    have hcl : (finalZs F C b n).card + 2 * (finalDs F C).card ≤ 6 * F.card ^ 2 := by omega
    have hG := Gf_mono hcl s
    have hok : Architecture.okK D' q c 1 0 0 s :=
      ⟨one_pos, Nat.coprime_one_left _, hs2, by omega⟩
    have h := hIR 1 0 one_pos 0 one_pos s (by omega) (fun h => (mem_union.1 h).elim hsEx hsZ) hok
      Nat.modEq_one
    have hone : 1 ≤ (f' 1 s - 2 * ((finalDel T F C b n L).filter (fun w => w ≤ s)).card -
        ((finalDs F C).filter (fun w => w ≤ s)).card) /
        Gf ((finalZs F C b n).card + 2 * (finalDs F C).card) s := by
      rw [Nat.le_div_iff_mul_le (Gf_pos _ _)]
      have c1 := card_filter_le (finalDel T F C b n L) (fun w => w ≤ s)
      have c2 := card_filter_le (finalDs F C) (fun w => w ≤ s)
      rcases le_or_gt s J with hsJ | hsJ
      · have he : (finalDel T F C b n L).filter (fun w => w ≤ s) = ∅ :=
          filter_eq_empty_iff.2 (fun w hw hws => by have := hgt w hw; omega)
        rw [he]
        have := hLh s hs
        simp only [card_empty]
        omega
      · have := hJh s hsJ.le
        omega
    have hpos : 0 < PairCntS I 1 0 0 s := lt_of_lt_of_le (lt_of_lt_of_le one_pos hone) h
    unfold PairCntS PairCnt at hpos
    obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
    simp only [mem_filter, mem_tr] at hu
    obtain ⟨⟨hus, huI⟩, _, ⟨_, hsuI⟩, _, hlt⟩ := hu
    exact ⟨u, huI, s - u, hsuI, hlt, by omega⟩
  · exact hIR.mono Set.Subset.rfl (fun _ _ _ _ h => h) le_rfl Finset.Subset.rfl (by
      intro k s
      refine Nat.div_le_div_right ?_
      have c1 := card_le_card (filter_subset (fun w => w ≤ s) (finalDel T F C b n L))
      have c2 := card_le_card (filter_subset (fun w => w ≤ s) (finalDs F C))
      omega)

end GrekosTypicalOrder
