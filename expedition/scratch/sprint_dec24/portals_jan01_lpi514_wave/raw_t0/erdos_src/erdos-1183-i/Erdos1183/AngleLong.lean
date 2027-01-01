import Erdos1183.AngleTrim

/-! A single static long-range event for a specified slot and two
specified positions, suitable for charging over several pieces. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {d X N H Z : ℤ}

open Erdos1183.Terminal
variable {U : Frame ι M key} {u v : RunRow} {j : ℕ}


variable {a b c w n : ℕ}

def sparse (key : ℤ → β) (u v : RunRow) (n a b w : ℕ) :=
  (range (n+1)).filter fun j =>
    (u.sites j).card ≤ (letters key u j).card+a ∧
    (v.sites j).card ≤ (letters key v j).card+b ∧
    (letters key u j ∪ letters key v j).card < w

def Highest (U : Frame ι M key) (p : Pair) (h : ι) :=
  (U.data h).weight p ≠ 0 ∧ ∀ k, (U.data h).D < (U.data k).D → (U.data k).weight p = 0

def long (U : Frame ι M key) (u v : RunRow) (d : ℤ) (n t i : ℕ) (h : ι) :=
  (range (n+1)).filter fun j =>
    key (point u j t) = key (point v j i) ∧ U.safe d (menu u v) j ∧
    Highest U (columns u v j t i) h

theorem maximal {p : Pair} (hp : ∃ i, (U.data i).weight p ≠ 0) :
    ∃ h, Highest U p h := by
  let s := univ.filter fun i => (U.data i).weight p ≠ 0
  obtain ⟨i,hi⟩ := hp
  obtain ⟨h,hh,hx⟩ := exists_max_image s (fun i => (U.data i).D)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨h,(mem_filter.mp hh).2,?_⟩
  intro k hk
  by_contra hn
  exact (hx k (mem_filter.mpr ⟨mem_univ _,hn⟩)).not_gt hk

def nominees (_U : Frame ι M key) (u v : RunRow) (c : ℕ) (d : ℤ) :=
  (((range (u.gaps+1)) ×ˢ (range (v.gaps+1))) ×ˢ (univ : Finset ι)).filter fun p =>
    c ≤ p.1.1 ∧ c ≤ p.1.2 ∧ 3*M^2*d < |(columns u v 0 p.1.1 p.1.2).offset|

theorem nominate (hd : 0 ≤ d) (hw : w+a+b+2*c ≤ (u.sites 0 ∪ v.sites 0).card)
    (hj : j ∈ sparse key u v n a b w) (hs : U.safe d (menu u v) j) :
    ∃ p ∈ nominees U u v c d, j ∈ long U u v d n p.1.1 p.1.2 p.2 := by
  obtain ⟨hj,h1,h2,h3⟩ := mem_filter.mp hj
  have hh : ¬ (∀ t ≤ u.gaps, c ≤ t → ∀ i ≤ v.gaps, c ≤ i →
      key (point u j t) = key (point v j i) → point u j t = point v j i) := by
    intro h
    have := trim_union h1 h2 h
    omega
  push Not at hh
  obtain ⟨t,ht,hc,i,hi,hc',he,hn⟩ := hh
  obtain ⟨hg,hz⟩ := distant hd hs (site_mem ht) (site_mem hi) he hn
  obtain ⟨k,hk⟩ := maximal (U := U) (p := columns u v j t i) hz
  refine ⟨((t,i),k),mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ht),mem_range.mpr (Nat.lt_succ_of_le hi)⟩,
    mem_univ _⟩,hc,hc',?_⟩,mem_filter.mpr ⟨hj,he,hs,hk⟩⟩
  rw [shifted_mem ht,shifted_mem hi,add_sub_add_left_eq_sub] at hg
  exact hg

end
end Erdos1183.Angle
