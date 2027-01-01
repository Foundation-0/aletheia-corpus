import Erdos1183.TerminalThreshold
import Mathlib.Algebra.BigOperators.Intervals

/-! Iterate the deterministic split, retaining only a fixed set of
chains carrying all maximal elements. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {w b d v n m k : ℕ} {c : α → Fin w} {I J : Finset α}
variable {W : Finset (Fin w)} {F G : Finset (Finset α)}

def splitGap (j : ℕ) := 2^(j/2)
def spanAt (j : ℕ) := 4*2^j

theorem splitGap_pos (j : ℕ) : 0 < splitGap j := Nat.pow_pos (by decide)

theorem splitGap_sq (j : ℕ) : splitGap j*splitGap j ≤ 2^j := by
  unfold splitGap
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def dyadicCost (d : ℕ) (V : ℕ → ℕ) (j : ℕ) :=
  thresholdCost d (splitGap j) (V j) ^ 2

def dyadicTotal (d : ℕ) (V : ℕ → ℕ) (k n : ℕ) :=
  ∏ j ∈ Ico k n, dyadicCost d V j

variable {V : ℕ → ℕ}

theorem dyadic_split (hn : F.Nonempty) (hd : W.card ≤ d)
    (hf : ∀ I ∈ F, IsIdeal I) (ht : ChainThin c (splitGap n) (V n))
    (hs : Spread c W F (spanAt (n+1))) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ dyadicCost d V n*G.card ∧ Spread c W G (spanAt n) := by
  have hsq := splitGap_sq n
  unfold spanAt at hs
  rw [Nat.pow_succ] at hs
  obtain ⟨G,hg,hgn,hsize,hspread⟩ := threshold_split hn hd (splitGap_pos n) hf ht hs
    (m := 6*2^n) (by omega) (by omega)
  obtain ⟨H,hh,hhn,hhsize,hhspread⟩ := threshold_split hgn hd (splitGap_pos n)
    (fun _ hx => hf _ (hg hx)) ht hspread (m := 4*2^n) (by omega) (by omega)
  refine ⟨H,hh.trans hg,hhn,?_,hhspread⟩
  rw [dyadicCost,sq,Nat.mul_assoc]
  exact hsize.trans (Nat.mul_le_mul_left _ hhsize)

theorem dyadic_iterate (hn : F.Nonempty) (hd : W.card ≤ d)
    (hf : ∀ I ∈ F, IsIdeal I) (hk : k ≤ n)
    (ht : ∀ j ∈ Ico k n, ChainThin c (splitGap j) (V j))
    (hs : Spread c W F (spanAt n)) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ dyadicTotal d V k n*G.card ∧ Spread c W G (spanAt k) := by
  induction n, hk using Nat.le_induction generalizing F with
  | base => exact ⟨F,Subset.refl _,hn,by simp [dyadicTotal],hs⟩
  | succ n hle ih =>
    obtain ⟨G,hg,hgn,hsize,hspread⟩ := dyadic_split hn hd hf
      (ht n (mem_Ico.mpr ⟨hle,Nat.lt_succ_self _⟩)) hs
    obtain ⟨H,hh,hhn,hhsize,hhspread⟩ := ih hgn (fun _ hx => hf _ (hg hx))
      (fun j hj => ht j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1,Nat.lt_succ_of_lt (mem_Ico.mp hj).2⟩))
      hspread
    refine ⟨H,hh.trans hg,hhn,?_,hhspread⟩
    unfold dyadicTotal
    rw [prod_Ico_succ_top hle,Nat.mul_comm _ (dyadicCost d V n),Nat.mul_assoc]
    exact hsize.trans (Nat.mul_le_mul_left _ hhsize)

omit [DecidableEq α] in
theorem ChainCover.dominate (hc : ChainCover c) (hi : IsIdeal I) (hj : IsIdeal J)
    (hmax : ∀ x ∈ high I, c x ∈ W) (hle : ∀ i ∈ W, plen c I i ≤ plen c J i) :
    I ⊆ J := by
  intro x hx
  obtain ⟨y,hxy,hy⟩ := I.exists_le_maximal hx
  have hmem : y ∈ prefixOn c I (c y) := prefix_mem.mpr ⟨hy.1,rfl⟩
  exact hj hxy (prefix_mem.mp
    (hc.prefix_sub hi hj (hle _ (hmax y (mem_high.mpr hy))) hmem)).1

omit [DecidableEq α] in
theorem Spread.card (hs : Spread c W F n) (hn : F.Nonempty) (hc : ChainCover c)
    (hf : ∀ I ∈ F, IsIdeal I) (hd : W.card ≤ d)
    (hmax : ∀ I ∈ F, ∀ x ∈ high I, c x ∈ W) : F.card ≤ (n+1)^d := by
  obtain ⟨lo,hlo⟩ := hs.minima hn
  let recd := fun (I : ↥F) (i : ↥W) =>
    (⟨plen c I.1 i.1 - lo i.1,by
      have := (hlo _ I.2 _ i.2).2
      omega⟩ : Fin (n+1))
  have hinj : Function.Injective recd := by
    intro I J he
    have heq : ∀ i ∈ W, plen c I.1 i = plen c J.1 i := by
      intro i hi
      have h := congrArg Fin.val (congrFun he ⟨i,hi⟩)
      dsimp only [recd] at h
      have hl := (hlo _ I.2 _ hi).1
      have hr := (hlo _ J.2 _ hi).1
      omega
    apply Subtype.ext
    exact Subset.antisymm
      (hc.dominate (hf _ I.2) (hf _ J.2) (hmax _ I.2) (fun i hi => (heq i hi).le))
      (hc.dominate (hf _ J.2) (hf _ I.2) (hmax _ J.2) (fun i hi => (heq i hi).ge))
  have hcard := Fintype.card_le_of_injective recd hinj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hcard
  exact hcard.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd)

def lowCost (w d : ℕ) (V : ℕ → ℕ) (k n : ℕ) :=
  binomSum w d * (dyadicTotal d V k n * (spanAt k+1)^d)

theorem low_branch (hc : ChainCover c) (hf : ∀ I ∈ F, IsIdeal I)
    (hd : ∀ I ∈ F, (high I).card ≤ d) (hk : k ≤ n)
    (ht : ∀ j ∈ Ico k n, ChainThin c (splitGap j) (V j))
    (hs : Spread c univ F (spanAt n)) : F.card ≤ lowCost w d V k n := by
  by_cases hn : F.Nonempty
  · let label := fun I => (high I).image c
    have hcard : (F.image label).card ≤ binomSum w d := by
      apply record_ball (W := univ) (by simp) (fun _ _ => subset_univ _)
      intro U hu
      obtain ⟨I,hi,rfl⟩ := mem_image.mp hu
      exact card_image_le.trans (hd I hi)
    obtain ⟨G,hg,hgn,hsize,he⟩ := named_branch label hn hcard
    obtain ⟨I,hi⟩ := hgn
    let W := label I
    have hW : W.card ≤ d := card_image_le.trans (hd I (hg hi))
    have hmax : ∀ J ∈ G, ∀ x ∈ high J, c x ∈ W := by
      intro J hj x hx
      change c x ∈ label I
      rw [← he J hj I hi]
      exact mem_image_of_mem c hx
    have hsp : Spread c W G (spanAt n) :=
      fun _ hI _ hJ _ _ => hs _ (hg hI) _ (hg hJ) _ (mem_univ _)
    obtain ⟨H,hh,hhn,hhsize,hhsp⟩ :=
      dyadic_iterate (show G.Nonempty from ⟨I,hi⟩) hW (fun _ hx => hf _ (hg hx)) hk ht hsp
    have hlast := hhsp.card hhn hc (fun _ hx => hf _ (hg (hh hx))) hW
      (fun _ hx => hmax _ (hh hx))
    exact hsize.trans (Nat.mul_le_mul_left _ (hhsize.trans (Nat.mul_le_mul_left _ hlast)))
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Erdos1183.Terminal
