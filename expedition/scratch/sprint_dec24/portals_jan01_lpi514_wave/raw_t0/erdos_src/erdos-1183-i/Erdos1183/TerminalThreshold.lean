import Erdos1183.TerminalPrefix
import Erdos1183.TerminalMask

/-! Dyadic threshold splitting. Once the ambiguity mask has been
fixed, singleton-high witnesses keep a whole b-item margin in the
selected chains. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {w b d v n m : ℕ} {c : α → Fin w} {I J : Finset α}
variable {W : Finset (Fin w)} {F G : Finset (Finset α)} {cut lo : Fin w → ℕ}

def Spread (c : α → Fin w) (W : Finset (Fin w)) (F : Finset (Finset α)) (n : ℕ) : Prop :=
  ∀ I ∈ F, ∀ J ∈ F, ∀ i ∈ W, plen c I i ≤ plen c J i + n

def offsetCut (lo : Fin w → ℕ) (m b j : ℕ) (i : Fin w) := lo i + m + j*b

def topMask (c : α → Fin w) (W : Finset (Fin w)) (cut : Fin w → ℕ) (I : Finset α) :=
  W.filter fun i => cut i < plen c I i

def marginMask (c : α → Fin w) (W : Finset (Fin w)) (cut : Fin w → ℕ) (b : ℕ)
    (I : Finset α) :=
  W.filter fun i => cut i < plen c I i ∧ plen c I i ≤ cut i+b

omit [PartialOrder α] [DecidableEq α] in
theorem Spread.minima (h : Spread c W F n) (hn : F.Nonempty) :
    ∃ lo : Fin w → ℕ, ∀ I ∈ F, ∀ i ∈ W, lo i ≤ plen c I i ∧ plen c I i ≤ lo i+n := by
  choose J hj hmin using fun i => exists_min_image F (fun I => plen c I i) hn
  exact ⟨fun i => plen c (J i) i,fun I hi i hm =>
    ⟨hmin _ _ hi,h _ hi _ (hj i) i hm⟩⟩

omit [PartialOrder α] [DecidableEq α] in
theorem margin_disj (c : α → Fin w) (W : Finset (Fin w)) (lo : Fin w → ℕ)
    (m b : ℕ) (I : Finset α) {j k : ℕ} (hn : j ≠ k) :
    Disjoint (marginMask c W (offsetCut lo m b j) b I)
      (marginMask c W (offsetCut lo m b k) b I) := by
  apply disjoint_left.mpr
  intro i hi hk
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hk).2
  dsimp only [offsetCut] at h1 h2
  rcases lt_or_gt_of_ne hn with h | h
  · have he := Nat.mul_le_mul_right b h
    rw [Nat.succ_mul] at he
    omega
  · have he := Nat.mul_le_mul_right b h
    rw [Nat.succ_mul] at he
    omega

omit [DecidableEq α] in
theorem ChainThin.masks (ht : ChainThin c b v) (hd : W.card ≤ d)
    (hf : ∀ I ∈ F, IsIdeal I)
    (hm : ∀ I ∈ F, ∀ J ∈ F, marginMask c W cut b I = marginMask c W cut b J) :
    (F.image (topMask c W cut)).card ≤ binomSum d v := by
  apply shatter_ball hd
  · intro U hu
    obtain ⟨I,-,rfl⟩ := mem_image.mp hu
    exact filter_subset _ _
  intro U hu
  obtain ⟨Z,hz,hsub⟩ := hu.exists_superset
  obtain ⟨H,-,rfl⟩ := mem_image.mp hz
  have hus : U ⊆ W := hsub.trans (filter_subset _ _)
  obtain ⟨E,he,hempty⟩ := hu (empty_subset _)
  obtain ⟨J,hj,rfl⟩ := mem_image.mp he
  have hnone : ∀ j ∈ U, j ∉ marginMask c W cut b J := by
    intro j hju h
    have hm' : j ∈ U ∩ topMask c W cut J :=
      mem_inter.mpr ⟨hju,mem_filter.mpr ⟨hus hju,(mem_filter.mp h).2.1⟩⟩
    exact notMem_empty _ (hempty ▸ hm')
  have hex : ∀ j ∈ U, ∃ I ∈ F, U ∩ topMask c W cut I = {j} := by
    intro j hju
    obtain ⟨T,ht,heq⟩ := hu.exists_inter_eq_singleton hju
    obtain ⟨I,hi,rfl⟩ := mem_image.mp ht
    exact ⟨I,hi,heq⟩
  choose! H hH hsig using hex
  apply ht _ cut H
  intro j hju
  have hjtop : j ∈ U ∩ topMask c W cut (H j) := by rw [hsig _ hju]; exact mem_singleton_self _
  have hjhi := (mem_filter.mp (mem_inter.mp hjtop).2).2
  refine ⟨hf _ (hH _ hju),?_,?_⟩
  · by_contra! hsmall
    have hmem : j ∈ marginMask c W cut b (H j) :=
      mem_filter.mpr ⟨hus hju,hjhi,hsmall⟩
    rw [hm _ (hH _ hju) J hj] at hmem
    exact hnone _ hju hmem
  · intro i hi hne
    by_contra! hbig
    have hh : i ∈ U ∩ topMask c W cut (H j) :=
      mem_inter.mpr ⟨hi,mem_filter.mpr ⟨hus hi,hbig⟩⟩
    rw [hsig _ hju] at hh
    exact hne (mem_singleton.mp hh).symm

omit [PartialOrder α] [DecidableEq α] in
theorem top_spread (hlo : ∀ I ∈ F, ∀ i ∈ W, lo i ≤ plen c I i ∧ plen c I i ≤ lo i+n)
    (hcut : ∀ i ∈ W, lo i+n ≤ cut i+m ∧ cut i ≤ lo i+m)
    (htop : ∀ I ∈ F, ∀ J ∈ F, topMask c W cut I = topMask c W cut J) : Spread c W F m := by
  intro I hi J hj i hm
  have h1 := hlo I hi i hm
  have h2 := hlo J hj i hm
  have h3 := hcut i hm
  by_cases h : cut i < plen c I i
  · have hmem : i ∈ topMask c W cut I := mem_filter.mpr ⟨hm,h⟩
    rw [htop _ hi _ hj] at hmem
    have := (mem_filter.mp hmem).2
    omega
  · omega

def thresholdCost (d b v : ℕ) := 2*binomSum d (2*d/b)*binomSum d v

theorem threshold_split (hn : F.Nonempty) (hd : W.card ≤ d) (hb : 0 < b)
    (hf : ∀ I ∈ F, IsIdeal I) (ht : ChainThin c b v) (hs : Spread c W F n)
    (hm : m ≤ n) (hslack : n+b*b ≤ 2*m) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ thresholdCost d b v*G.card ∧ Spread c W G m := by
  obtain ⟨lo,hlo⟩ := hs.minima hn
  let cut := offsetCut lo (n-m) b
  obtain ⟨j,hj,G,hg,hgn,hsize,heq⟩ := mask_select
    (fun j => marginMask c W (cut j) b) hn hd hb
    (fun _ _ _ _ => filter_subset _ _)
    (fun _ _ _ _ _ _ h => margin_disj _ _ _ _ _ _ h)
  have hcnt := ht.masks hd (fun _ hx => hf _ (hg hx)) heq
  obtain ⟨H,hh,hhn,hhcard,htop⟩ := named_branch _ hgn hcnt
  refine ⟨H,hh.trans hg,hhn,?_,top_spread (lo := lo) (n := n)
    (fun _ hx => hlo _ (hg (hh hx))) ?_ htop⟩
  · unfold thresholdCost
    rw [Nat.mul_assoc (2*binomSum _ _)]
    exact hsize.trans (Nat.mul_le_mul_left _ hhcard)
  · intro i _
    have hj' := Nat.mul_le_mul_right b hj.le
    dsimp [cut,offsetCut]
    omega

end Erdos1183.Terminal
