import Erdos1183.CleanLidShelf
import Erdos1183.CleanLidSides
import Erdos1183.CleanLidWrite

/-!
Every current supermask hit consumes a first-conditioned hit at
its own side. Summing the two side budgets covers the entire ray.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L I : Finset ℕ} {J n : ℕ} {G : Type*} {r : Ray}

def damage (R : Record) (J : ℕ) (r : Ray) (I : Finset ℕ) :=
  I.filter fun j => R.super J (r.point j)

namespace Setup
variable [Fintype G] (v : Setup P S L J n G) (g : G) (hr : r.Fits P S)

theorem halves (hi : r.i < 2*v.groups.band g) (I : Finset ℕ) (ht : I ⊆ range r.n)
    (R : Record) (y : v.Draws) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ u : v.slab g, (hr.piece J I (v.zone g u)).Nonempty →
      (((hr.piece J I (v.zone g u)).filter fun j =>
        y (.inr ⟨g,u⟩) (hr.name J j)).card:ℝ) ≤ b) :
    ((damage (v.write R y) J r I).card:ℝ) ≤ 2*b := by
  let F := fun u : v.slab g => (hr.piece J I (v.zone g u)).filter fun j =>
    y (.inr ⟨g,u⟩) (hr.name J j) = true
  let W := fun j => v.plane.slab g (hr.name J j)
  have hp (u : v.slab g) : ((F u).card:ℝ) ≤ b := by
    rcases (hr.piece J I (v.zone g u)).eq_empty_or_nonempty with he|hn
    · simp only [F,he,filter_empty,card_empty,Nat.cast_zero]
      exact hb
    exact hs u hn
  have hm : damage (v.write R y) J r I ⊆ F (W 0) ∪ F (W (pad r.i)) := by
    intro j hj
    obtain ⟨hj,hw⟩ := mem_filter.mp hj
    have hu := (mem_range.mp (ht hj)).le.trans hr.bound
    have ht : j ∈ F (W j) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hj,rfl⟩,?_⟩
      unfold W
      rw [hr.name_at hu]
      exact v.test _ _ (hr.legal j hu) hw (some g)
    have he : W j = W 0 ∨ W j = W (pad r.i) :=
      (hr.sides (J := J) hi hu).imp Subtype.ext Subtype.ext
    rcases he with h|h
    · exact mem_union_left _ (h ▸ ht)
    exact mem_union_right _ (h ▸ ht)
  have hq := (card_le_card hm).trans (card_union_le ..)
  rw [two_mul]
  exact le_trans (by exact_mod_cast hq) (add_le_add (hp (W 0)) (hp (W (pad r.i))))

end Setup
end
end Erdos1183.World.Lid
