import Erdos1183.TreeCarry

/-! An AP crossing many translated copies still has a long subrow
in one copy. Use the copy containing the midpoint. -/

namespace Erdos1183.Terminal.Run
open Finset Tree.Dyadic
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {Q : Tree.Node α} {wt : α → ℕ}
variable {b N e a n d : ℕ} {w : ℕ → Bool} {c : Bool}

theorem midpoint (hrow : ∀ x ∈ row a d (2*b), w x = c)
    (hs : 2*b*d ≤ n) {z : ℕ} (hz : z ≤ a+b*d) (ht : a+b*d < z+n) :
    ∃ y, row y d b ⊆ colour w c z n := by
  have includeSite (x : ℕ) (hx : x ∈ row a d (2*b)) (hl : z ≤ x) (hu : x < z+n) :
      x ∈ colour w c z n :=
    mem_filter.mpr ⟨mem_image.mpr ⟨x-z,mem_range.mpr (by omega),by omega⟩,hrow x hx⟩
  rcases le_or_gt z a with hl|hl
  · refine ⟨a,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_row.mp hx
    have := Nat.mul_le_mul_right d hj
    exact includeSite _ (mem_row.mpr ⟨j,by omega,rfl⟩) (by omega) (by omega)
  · refine ⟨a+b*d,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_row.mp hx
    have := Nat.mul_le_mul_right d hj
    rw [mul_assoc] at hs
    exact includeSite _ (mem_row.mpr ⟨b+j,by omega,by ring⟩) (by omega) (by omega)

theorem small_free (h : Q.Feasible wt w c N) (he : 2*b*e ≤ Q.length wt)
    (hs : ∀ t ∈ Q.shifts wt, Tree.Many.SmallFree
      (colour w c (Q.base+t) (Q.length wt)) b e) :
    Tree.Many.SmallFree (Q.places wt) (2*b) e := by
  intro d hd a ha
  by_contra! hl
  have hh := h.homogeneous (ha (mem_row.mpr ⟨b,by omega,rfl⟩))
  obtain ⟨V,hV,u,hu,hm⟩ := Tree.Node.mem_footprint.mp (mem_filter.mp hh).1
  have ht := (Nat.mul_le_mul_left (2*b) hl.le).trans he
  obtain ⟨x,hx⟩ := midpoint (a := a) (z := Q.start wt V)
    (fun x hx => (mem_filter.mp (h.homogeneous (ha hx))).2) ht (by omega) (by omega)
  exact hl.not_ge (hs _ (mem_image.mpr ⟨V,hV,rfl⟩) d hd _ hx)

end Erdos1183.Terminal.Run
