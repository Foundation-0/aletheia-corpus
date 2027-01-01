import Erdos1183.Observed

/-! At a place above the step the quotient slope is zero. The
coefficient of the mixed term is then known exactly. This removes
every dependence on the prime size in the higher-band charge. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row
open Row.Chart
variable {α ι : Type*} [Fintype ι] {s : Finset α} {M : ℕ} {t : ι → ℤ}
  {X Y : α → ℤ} {b : Choice p} {q L B C D : ℤ}

def stillCost (n M m : ℕ) := (linCost n M)^m * scalarCost n M 1 1
def slopeFixedCost (n M m : ℕ) (P : ℕ) (B : ℤ) :=
  (linCost n M)^m * scalarCost n M (P/B.toNat+1) (P/B.toNat+1)

theorem Tame.still (H : Tame b M q L B C) (r : Chart ι M)
    (hu : Fixed s (fun x => joint b L B (X x))) (hv : ∀ x ∈ s, Y x = 0) :
    Few s (words r b L B X Y) (stillCost (Fintype.card ι) M m) := by
  have h0 (F : ℤ → ℤ) : Fixed s (fun x => F (Y x)) :=
    fun x hx y hy => congrArg F ((hv x hx).trans (hv y hy).symm)
  have h1 : Fixed s (fun x => modBin (radix p) B (phaseNum b*Y x)) :=
    h0 (fun z => modBin (radix p) B (phaseNum b*z))
  have h2 : Fixed s (fun x => modBin (radix p) B (slQuad (phaseNum b) Y x)) := by
    intro x hx y hy
    simp [slQuad,hv _ hx,hv _ hy]
  have h3 : Fixed s (fun x => modBin (radix p) B (slMixed (phaseNum b) X Y x)) := by
    intro x hx y hy
    simp [slMixed,hv _ hx,hv _ hy]
  have hs := r.scalar_box H.bpos H.bsmall (datum_first hu) (datum_second hu)
    h1.few (fun _ ht _ => (h2.restrict ht).few) (fun _ ht _ _ => (h3.restrict ht).few)
  simpa [stillCost] using H.count_words hu (fun _ => 1)
    (fun j => (h0 (fun z => modBin (p j) L (amp b j*z))).few) hs

theorem Tame.still_floor (H : Tame b M q L B C)
    (hD : 0 < D) (ht : ∀ i, |t i| ≤ M)
    (hu : Fixed s (fun x => joint b L B (X x/D))) (hv : ∀ x ∈ s, Y x/D = 0) :
    Few s (observed (joint b L B) D t X Y)
      (carryCost (Fintype.card ι) M * stillCost (Fintype.card ι) M m) := by
  refine few_by_chart hD (by have := H.mpos; omega) ht _ ?_
  intro z hz r _ _
  exact H.still (X := fun x => X x/D) (Y := fun x => Y x/D) r
    (hu.restrict hz) (fun x hx => hv x (hz hx))

theorem Tame.fixed_floor (H : Tame b M q L B C)
    (hD : 0 < D) (ht : ∀ i, |t i| ≤ M)
    (hu : Fixed s (fun x => joint b L B (X x/D))) (hv : Fixed s (fun x => Y x/D)) :
    Few s (observed (joint b L B) D t X Y)
      (carryCost (Fintype.card ι) M * slopeFixedCost (Fintype.card ι) M m (radix p) B) := by
  refine few_by_chart hD (by have := H.mpos; omega) ht _ ?_
  intro z hz r _ _
  exact H.slope_fixed (U := fun x => X x/D) (V := fun x => Y x/D) r
    (hu.restrict hz) (hv.restrict hz)

end
end Erdos1183.Slot
