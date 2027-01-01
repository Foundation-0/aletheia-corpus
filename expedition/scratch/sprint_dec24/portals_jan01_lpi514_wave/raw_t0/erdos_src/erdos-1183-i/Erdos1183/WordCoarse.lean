import Erdos1183.WordStill

/-! An extra main reading fixes all rotated slopes up to the
polynomial division cost. The scalars can be charged in full here. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row
open Row.Chart

variable {α ι : Type*} [Fintype ι] {s : Finset α} {M : ℕ} {t : ι → ℤ}
  {X Y : α → ℤ} {b : Choice p} {q L B C D : ℤ} {i : ι}

def coarseCost (n M m P : ℕ) (B : ℤ) :=
  (slopeCost M)^m * slopeFixedCost n M m P B

theorem Tame.next_main (H : Tame b M q L B C) (r : Chart ι M)
    (hu : Fixed s (fun x => joint b L B (X x))) (hi : r.t i ≠ 0)
    (he : Fixed s (fun x => main b L B C (r.atSite X Y x i))) :
    Few s (words r b L B X Y) (coarseCost (Fintype.card ι) M m (radix p) B) := by
  have ht := r.scalar_anchor H.bpos H.bsmall (datum_first hu) (datum_second hu) Y
  have hv (a : Fin m) := slope_from_next (U := X) (V := Y) (J := amp b a)
    (H.lpos) (H.narrow a) (datum_coord hu a) hi
    (fun x hx y hy => congrFun (congrArg Prod.fst (he x hx y hy)) a)
  simpa only [coarseCost,slopeFixedCost,prod_const,card_univ,Fintype.card_fin,mul_assoc] using
    H.count_words hu (fun _ => slopeCost M) hv ht

theorem Tame.coarse_floor (H : Tame b M q L B C)
    (hD : 0 < D) (ht : ∀ i, |t i| ≤ M)
    (hu : Fixed s (fun x => joint b L B (X x/D))) (hi : t i ≠ 0)
    (he : Fixed s (fun x => observed (main b L B C) D t X Y x i)) :
    Few s (observed (joint b L B) D t X Y)
      (carryCost (Fintype.card ι) M * coarseCost (Fintype.card ι) M m (radix p) B) := by
  refine few_by_chart hD (by have := H.mpos; omega) ht _ ?_
  intro z hz r ht' hh
  refine H.next_main (X := fun x => X x/D) (Y := fun x => Y x/D) r
    (hu.restrict hz) (i := i) (by rwa [ht']) ?_
  intro x hx y hy
  dsimp only
  rw [← hh x hx i,← hh y hy i]
  exact he x (hz hx) y (hz hy)

end
end Erdos1183.Slot
