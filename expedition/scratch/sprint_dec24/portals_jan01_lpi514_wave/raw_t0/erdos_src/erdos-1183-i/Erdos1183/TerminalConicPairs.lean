import Erdos1183.TerminalConicStrip
import Erdos1183.CleanCard

/-! No three unequal points of a single progression can have the
same full letter. This uses the independence part of the conic
argument on a degenerate grid. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N k : ℕ} {M : ℤ} {key : ℤ → γ}
variable {a d r i j l : ℕ}

theorem distinct (H : Broad s N M) (U : Frame ι M key) (hd : 0 < d)
    (hij : i < j) (hjl : j < l) (hl : l ≤ s)
    (he : key ((a+i*d:ℕ):ℤ) = key ((a+j*d:ℕ):ℤ))
    (hf : key ((a+i*d:ℕ):ℤ) = key ((a+l*d:ℕ):ℤ)) : False := by
  let G := grid a d 0
  let p (u : ℕ) : Point := (u,0)
  have hb {u : ℕ} (hu : u ≤ s) : Bounded s (p u) := by
    simp [Bounded,p,hu]
  have hs (u : ℕ) : G.site (p u) = ((a+u*d:ℕ):ℤ) := by
    simp [G,p,Sheet.site,dot,Sheet.slope,grid]
    ring
  have ht : Hit G key s (p i) (p j) (p l) := by
    have h₁ := hjl.le.trans hl
    have h₂ := hij.le.trans h₁
    refine ⟨⟨hb h₂,hb h₁,?_⟩,⟨hb h₂,hb hl,?_⟩,?_,?_,?_⟩
    · exact (congrArg key (hs i)).trans (he.trans (congrArg key (hs j)).symm)
    · exact (congrArg key (hs i)).trans (hf.trans (congrArg key (hs l)).symm)
    · rw [hs,hs]
      exact Int.ofNat_injective.ne (Nat.ne_of_lt
        (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hd) a))
    · exact Int.ofNat_lt.mpr hij
    · exact Int.ofNat_lt.mpr hjl
  exact ht.independent H U (by simp [area,det,direction,p])

theorem row_count (H : Broad s N M) (U : Frame ι M key) (hd : 0 < d) (hr : r ≤ s) :
    r+1 ≤ 2*((Erdos1183.Terminal.row a d r).image fun y : ℕ => key y).card := by
  let f (i : ℕ) := key ((a+i*d:ℕ):ℤ)
  let Y := (Erdos1183.Terminal.row a d r).image fun y : ℕ => key y
  have he : ∀ i ∈ range (r+1), f i ∈ Y :=
    fun _ hi => mem_image.mpr ⟨_,mem_row.mpr ⟨_,Nat.le_of_lt_succ (mem_range.mp hi),rfl⟩,rfl⟩
  have hx : 1*(range (r+1)).card ≤ Y.card*2 := by
    refine Fast.card_by_tag _ _ _ he ?_
    intro X hX hh
    rw [one_mul]
    by_contra! hn
    obtain ⟨i,hi,j,hj,l,hl,hij,hjl⟩ := three_ordered hn
    exact distinct H U hd hij hjl ((Nat.le_of_lt_succ (mem_range.mp (hX hl))).trans hr)
      (hh i hi j hj) (hh i hi l hl)
  rw [one_mul,card_range,mul_comm] at hx
  exact hx

end Erdos1183.Terminal.Conic
