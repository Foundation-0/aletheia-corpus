import Erdos1183.CleanLidGraph
import Erdos1183.CleanYPath
import Erdos1183.WorldMark

/-!
One restricted graph describes an entire row, or the part of a row
inside a given slab. Repeated entries remain distinct under every
restriction of the time set.
-/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design
open scoped Classical
noncomputable section

namespace Lid

structure Slip (W : Type*) where
  height : ℕ
  amount : ℝ
  sites : Graph W

namespace Slip
variable {W : Type*} (u : Slip W)

def test (n : ℕ) := u.sites.test u.amount n

theorem touches [DecidableEq W] {w : W} {n : ℕ} (h : w ∈ (u.test n).test.scope) :
    ∃ j, (j,w) ∈ u.sites :=
  u.sites.touches _ _ h

end Slip
end Lid

open Lid

namespace Ray.Fits
variable {P : World} {S I : Finset ℕ} {r : Ray} (h : r.Fits P S) {J n : ℕ}
    {b : ℝ} {X : Set (P.phase.Alphabet S J 0)}

def name (J : ℕ) (t : ℕ) : P.phase.Alphabet S J 0 :=
  P.phase.key S J 0 ⟨r.point (min t (pad r.i)),h.legal _ (min_le_right ..)⟩

theorem name_at {t : ℕ} (ht : t ≤ pad r.i) :
    h.name J t = P.phase.key S J 0 ⟨r.point t,h.legal t ht⟩ := by
  exact congrArg (P.phase.key S J 0) (Subtype.ext <| congrArg r.point <| min_eq_left ht)

def piece (J : ℕ) (I : Finset ℕ) (X : Set (P.phase.Alphabet S J 0)) :=
  I.filter fun t => h.name J t ∈ X

def slip (J : ℕ) (I : Finset ℕ) (b : ℝ) (X : Set (P.phase.Alphabet S J 0)) :
    Slip (P.phase.Alphabet S J 0) :=
  ⟨r.i,b,graph (h.piece J I X) (h.name J)⟩

theorem size : ((h.slip J I b X).test n).length = (h.piece J I X).card :=
  Graph.size ..

theorem touches {w : P.phase.Alphabet S J 0} (hw : w ∈ ((h.slip J I b X).test n).test.scope) :
    ∃ j ∈ I, h.name J j = w := by
  obtain ⟨j,hj⟩ := Slip.touches _ hw
  obtain ⟨ht,he⟩ := (Graph.member ..).mp hj
  exact ⟨j,(mem_filter.mp ht).1,he⟩

theorem double (hi : I ⊆ range r.n) :
    Double ((h.slip J I b X).test n).key := by
  refine Graph.bounded _ _ _ _ fun w => ?_
  let A := (h.piece J I X).filter fun t => h.name J t = w
  have ht (x : A) : x.val < r.n :=
    mem_range.mp (hi (mem_filter.mp (mem_filter.mp x.property).1).1)
  let f : A → Fin r.n := fun x => ⟨x.val,ht x⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Fin.val he)
  change A.card ≤ 2
  rw [← card_attach,← card_image_of_injective _ hf]
  refine (card_le_card ?_).trans (h.path.high_double (Nat.zero_le _) J (P.phase.roof 0 w))
  intro j hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  have he := (mem_filter.mp x.property).2
  rw [h.name_at ((ht x).le.trans h.bound)] at he
  exact mem_filter.mpr ⟨mem_univ _,congrArg (P.phase.roof 0) he⟩

theorem keeps (f : P.phase.Alphabet S J 0 → Bool) :
    ((h.slip J I b X).test n).keeps f ↔
      (((h.piece J I X).filter (fun t => f (h.name J t))).card:ℝ) ≤ Remote.quota b n :=
  Graph.keeps ..

theorem all (J : ℕ) (I : Finset ℕ) : h.piece J I Set.univ = I := by
  simp [piece]

end Ray.Fits
end
end Erdos1183.World
