import Erdos1183.JointCount
import Erdos1183.CarryWord

/-! Joint word bounds on actual integer progressions. In each theorem
the designated anchor is the site at signed time zero. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {α ι : Type*} {s : Finset α} {M : ℕ} {r : Chart ι M}
    {U V : α → ℤ} {b : Choice p} {q L B C : ℤ} {k l R : ℕ}

variable [Fintype ι] {t : ι → ℤ} {D : ℤ} {X Y : α → ℤ}


theorem Tame.anchor_floor (H : Tame b M q L B C)
    (hD : 0 < D) (ht : ∀ i, |t i| ≤ M)
    (hu : Fixed s (fun x => joint b L B (X x/D))) (Y : α → ℤ) :
    Few s (observed (joint b L B) D t X Y)
      (carryCost (Fintype.card ι) M * anchorCost (Fintype.card ι) M m p L B) := by
  refine few_by_chart hD (by have := H.mpos; omega) ht _ ?_
  intro z hz r _ _
  exact H.anchor r (U := fun x => X x/D) (hu.restrict hz) (fun x => Y x/D)

theorem Tame.pair_floor (H : Tame b M q L B C) (hr : C = (R:ℤ)*B)
    (hD : 0 < D) (ht : ∀ i, |t i| ≤ M)
    (hu : Fixed s (fun x => joint b L B (X x/D))) {i j : ι} (hij : t i ≠ t j)
    (he : ∀ x ∈ s, observed (main b L B C) D t X Y x i = observed (main b L B C) D t X Y x j) :
    Few s (observed (joint b L B) D t X Y)
      (carryCost (Fintype.card ι) M * repeatCost (Fintype.card ι) M m R) := by
  refine few_by_chart hD (by have := H.mpos; omega) ht _ ?_
  intro z hz r ht' hh
  refine H.repeated (r := r) (U := fun x => X x/D) (V := fun x => Y x/D)
    hr (hu.restrict hz) (i := i) (j := j) (by rwa [ht']) ?_
  intro x hx
  rw [← hh x hx i,← hh x hx j]
  exact he x (hz hx)

theorem Tame.triple_floor (H : Tame b M q L B C)
    (hD : 0 < D) (ht : ∀ i, |t i| ≤ M)
    (hu : Fixed s (fun x => joint b L B (X x/D))) {i j : ι}
    (hi : t i ≠ 0) (hj : t j ≠ 0) (hij : t i ≠ t j)
    (he : Fixed s (fun x => observed (joint b L B) D t X Y x i))
    (hf : Fixed s (fun x => observed (joint b L B) D t X Y x j)) :
    Few s (observed (joint b L B) D t X Y)
      (carryCost (Fintype.card ι) M * tripleCost (Fintype.card ι) M m) := by
  refine few_by_chart hD (by have := H.mpos; omega) ht _ ?_
  intro z hz r ht' hh
  have lift (a : ι) (h : Fixed s (fun x => observed (joint b L B) D t X Y x a)) :
      Fixed z (fun x => words r b L B (fun y => X y/D) (fun y => Y y/D) x a) := by
    intro x hx y hy
    dsimp only [words]
    rw [← hh x hx a,← hh y hy a]
    exact h x (hz hx) y (hz hy)
  exact H.triple (r := r) (U := fun x => X x/D) (V := fun x => Y x/D)
    (hu.restrict hz) (i := i) (j := j) (by rwa [ht']) (by rwa [ht']) (by rwa [ht'])
    (lift i he) (lift j hf)

end
end Erdos1183.Slot
