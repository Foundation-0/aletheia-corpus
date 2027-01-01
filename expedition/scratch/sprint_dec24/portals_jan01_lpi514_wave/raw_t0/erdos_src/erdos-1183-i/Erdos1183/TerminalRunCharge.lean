import Erdos1183.TerminalRunBands

/-! Summing costs over all dyadic scales. Each free entry gets charged
at only a bounded number of scales even when many disparate heavy
weights are active simultaneously. -/

namespace Erdos1183.Terminal.Run.Cuts

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {J : Tree.Extension α} {wt : α → ℕ} {C : Finset Tree.Tile}
variable {R : Cuts} {h k n copies : ℕ} {fee : ℕ × ℕ → ℕ} {err : ℕ → ℕ}

noncomputable def bills (R : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (C : Finset Tree.Tile) (h : ℕ) (x : α) :=
  (R.bins (weight wt univ)).filter fun p => x ∈ R.charged J wt C h p

theorem bills_card (R : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (C : Finset Tree.Tile) (h : ℕ) (x : α) :
    (R.bills J wt C h x).card ≤ R.gap+1 := by
  let F := R.bills J wt C h x
  by_cases hn : F.Nonempty
  · obtain ⟨p,hp,hmin⟩ := exists_min_image F Prod.fst hn
    have hcap : ∀ q ∈ F, q.1 ≤ p.1+R.gap := by
      intro q hq
      obtain ⟨hq,hx⟩ := mem_filter.mp hq
      exact (mem_filter.mp (mem_filter.mp hp).2).2.2.2.2 q.1
        (mem_bins.mp hq).1 (mem_filter.mp hx).2.2.2.1
    rw [← card_range (R.gap+1)]
    apply card_le_card_of_injOn (fun q => q.1-p.1)
    · intro q hq
      change q.1-p.1 ∈ range (R.gap+1)
      exact mem_range.mpr (by have := hcap q hq; omega)
    intro q hq r hr he
    have hq1 := hmin q hq
    have hr1 := hmin r hr
    change q.1-p.1 = r.1-p.1 at he
    have h1 : q.1 = r.1 := by omega
    have h2 := (mem_filter.mp (mem_filter.mp hq).2).2.2.1
    have h3 := (mem_filter.mp (mem_filter.mp hr).2).2.2.1
    rw [h1] at h2
    exact Prod.ext h1 (h2.symm.trans h3)
  · exact le_trans (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).le (Nat.zero_le _)

theorem charged_sum (R : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (C : Finset Tree.Tile) (h : ℕ) :
    ∑ p ∈ R.bins (weight wt univ), weight wt (R.charged J wt C h p) ≤
      (R.gap+1)*Tree.uncovered wt J.entry C := by
  let W := univ.filter fun x => Tree.missed C (J.entry x)
  have hp : ∀ p, weight wt (R.charged J wt C h p) =
      ∑ x ∈ W, if x ∈ R.charged J wt C h p then wt x else 0 := by
    intro p
    rw [← sum_filter]
    have he : W.filter (· ∈ R.charged J wt C h p) = R.charged J wt C h p := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,
        fun hx => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩,hx⟩⟩
    rw [he]
    rfl
  simp_rw [hp]
  rw [sum_comm,Tree.uncovered]
  conv_rhs => rw [weight,mul_sum]
  refine sum_le_sum ?_
  intro x hx
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (bills_card R J wt C h x)

theorem sum_bins (R : Cuts) (n : ℕ) (err : ℕ → ℕ) :
    ∑ p ∈ R.bins n, err p.1 = ∑ i ∈ R.bands, R.size n i * err i := by
  let W := fun i => (range (R.size n i)).image fun s => (i,s)
  have hd : (R.bands : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hn
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨s,_,rfl⟩ := mem_image.mp hp
    obtain ⟨t,_,he⟩ := mem_image.mp hq
    exact hn (congrArg Prod.fst he.symm)
  rw [bins,sum_biUnion hd]
  refine sum_congr rfl ?_
  intro i _
  unfold W
  rw [sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]
  simp

def Pays (R : Cuts) (J : Tree.Extension α) (wt : α → ℕ) (C : Finset Tree.Tile)
    (h copies k : ℕ) (fee : ℕ × ℕ → ℕ) (err : ℕ → ℕ) : Prop :=
  ∀ p ∈ R.bins (weight wt univ), ∀ u v,
    Piece J wt C (R.H p.1) (R.M p.1) (2^p.1) h (R.targets J wt C h p) u v →
      (R.larger wt h p.1 u v →
        copies*(R.targets J wt C h p).card ≤ fee p + err p.1) ∧
      (¬R.larger wt h p.1 u v →
        copies*(R.targets J wt C h p).card ≤ fee p + err p.1 + k*weight wt (light J u v))

theorem Pays.total (hp : R.Pays J wt C h copies k fee err)
    (hc : R.Includes wt C h) (hh : 0 < h) (hb : Blocked α C h) :
    copies*(Tree.highOutside (HighFamily wt h) C).card ≤
      (∑ p ∈ R.bins (weight wt univ), fee p) + (∑ i ∈ R.bands, R.size (weight wt univ) i*err i) +
      k*((R.gap+1)*Tree.uncovered wt J.entry C) := by
  have h1 := (card_le_card (hc.cover J)).trans card_biUnion_le
  have h2 := Nat.mul_le_mul_left copies h1
  rw [mul_sum] at h2
  refine h2.trans ?_
  rw [← sum_bins]
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left k (charged_sum R J wt C h)) _)
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p hP
  by_cases hn : (R.targets J wt C h p).Nonempty
  · obtain ⟨u,v,hpiece⟩ := piece hP hh hn
    obtain ⟨he,hn⟩ := hp _ hP _ _ hpiece
    by_cases h : R.larger wt h p.1 u v
    · exact (he h).trans (Nat.le_add_right _ _)
    · exact (hn h).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (weight_mono _ (charges hpiece hb h))) _)
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,mul_zero]
    exact Nat.zero_le _

end Erdos1183.Terminal.Run.Cuts
