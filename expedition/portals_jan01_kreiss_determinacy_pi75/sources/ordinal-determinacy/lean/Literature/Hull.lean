import Literature.Evaluation
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {j' : Z → Z}

def range (D N : Z) (j : Z → Z) (x : Z) := N.sep fun y => ∃ a : Unary D, image j x a = y

namespace Hit
variable (h : Hit D N I U P G j' x)
include h

theorem in_range (a : Unary D) : image j' x a ∈ range D N j' x :=
  mem_sep.mpr ⟨h.in_target a,a,rfl⟩

theorem copy (z : Z) (a : z ∈ D) : j' z ∈ range D N j' x := by
  rw [← h.ground z a]
  exact h.in_range _

theorem hull (u : Uniform D U P) (c : Collect D U P) : Hull (range D N j' x) N := by
  refine ⟨h.trans,sep_subset,?_⟩
  intro n φ v t w
  have e : ∀ i, ∃ a : Unary D, image j' x a = v i := fun i => (mem_sep.mp (t i)).2
  -- This external tuple has only n entries. It is never put into D.
  obtain ⟨r,s⟩ := Classical.axiomOfChoice e
  have l : v = fun i => image j' x (r i) := (funext s).symm
  rw [l] at w ⊢
  obtain ⟨a,y⟩ := (show ∃ a, Truth D G φ (extend a r) from (h.factor u c (.ex φ) r).mpr w)
  have q := (h.factor u c φ (extend a r)).mp y
  have b : (fun i => image j' x (extend a r i)) =
      bindVar (image j' x a) (fun i => image j' x (r i)) := by
    funext i; cases i <;> rfl
  rw [b] at q
  exact ⟨_,h.in_range _,q⟩

theorem belongs (a b : Unary D) :
    Boundary.Belongs G a b ↔ image j' x a ∈ image j' x b :=
  h.eval_iff (.mem (0 : Fin 2) 1) ![a,b]

def seed (p : P ∈ D) (m : ModelsZF D) : Unary D := ⟨ev P,by model⟩

theorem realization (a : A ∈ powers D I) :
    A ∈ U ↔ image j' x (seed h.old h.zf) ∈ j' A := by
  have b := (mem_powers.mp a).1
  rw [← h.ground A b,← h.belongs]
  exact (show A ∈ U ↔ AE U fun i => i ∈ A from
    ⟨AE.of_mem,fun t => t.to_mem h.base a⟩).trans (reflects h.zf h.base h.old h.gen _)

theorem in_base : image j' x (seed h.old h.zf) ∈ j' I :=
  (h.realization (h.base.onAlgebra h.base.unit)).mp h.base.unit

end Hit

end Pullback

end
end UniversalDet.Literature
