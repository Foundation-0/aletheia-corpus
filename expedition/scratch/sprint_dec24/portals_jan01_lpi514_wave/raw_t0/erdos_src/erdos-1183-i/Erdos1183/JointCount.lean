import Erdos1183.Joint

/-! The three observation-count bounds on a fixed carry chart. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {α ι : Type*} {s : Finset α} {M : ℕ} {r : Chart ι M}
    {U V : α → ℤ} {b : Choice p} {q L B C : ℤ} {k l R : ℕ}


open Row.Chart

def anchorCost (n M m : ℕ) (p : Fin m → ℕ) (L B : ℤ) :=
  ((∏ j, (p j/L.toNat+1)) * (linCost n M)^m) *
    scalarCost n M (radix p/B.toNat+1) (radix p/B.toNat+1)

def repeatCost (n M m R : ℕ) :=
  ((slopeCost M)^m * (linCost n M)^m) *
    scalarCost n M (slopeCost M) (quadDivCost M R)

def tripleCost (n M m : ℕ) :=
  ((slopeCost M)^m * (linCost n M)^m) *
    scalarCost n M (slopeCost M) (threeCost M)

theorem Tame.repeat_vv (H : Tame b M q L B C) (hr : C = (R:ℤ)*B) {x y : ℤ}
    (he : main b L B C x = main b L B C y) :
    ShortMod (radix p) (R*B) (phaseNum b*(x-y)^2) := by
  refine ⟨sqValue p (smallVector b x y),?_,((smallVector_rep H.prime b x y).phase H.prime).symm⟩
  rw [abs_of_nonneg (sq_nn _ _),← hr]
  exact H.smallValue he

variable [Fintype ι]

theorem Tame.anchor (H : Tame b M q L B C) (r : Chart ι M)
    (hu : Fixed s (fun x => joint b L B (U x))) (V : α → ℤ) :
    Few s (words r b L B U V) (anchorCost (Fintype.card ι) M m p L B) := by
  have ht := r.scalar_anchor H.bpos H.bsmall (datum_first hu) (datum_second hu) V
  exact H.count_words hu (fun j => p j/L.toNat+1)
    (fun j => few_bin _ (H.prime j).pos H.lpos) ht

theorem Tame.slope_fixed (H : Tame b M q L B C) (r : Chart ι M)
    (hu : Fixed s (fun x => joint b L B (U x))) (hv : Fixed s V) :
    Few s (words r b L B U V)
      (((linCost (Fintype.card ι) M)^m) *
        scalarCost (Fintype.card ι) M (radix p/B.toNat+1) (radix p/B.toNat+1)) := by
  have ht := r.scalar_anchor H.bpos H.bsmall (datum_first hu) (datum_second hu) V
  have h (j : Fin m) : Fixed s (fun x => modBin (p j) L (amp b j*V x)) :=
    fun x hx y hy => congrArg (fun z => modBin (p j) L (amp b j*z)) (hv x hx y hy)
  simpa using H.count_words hu (fun _ => 1) (fun j => (h j).few) ht

theorem Tame.repeated (H : Tame b M q L B C) (hr : C = (R:ℤ)*B)
    (hu : Fixed s (fun x => joint b L B (U x))) {i j : ι} (ht : r.t i ≠ r.t j)
    (he : ∀ x ∈ s, main b L B C (r.atSite U V x i) = main b L B C (r.atSite U V x j)) :
    Few s (words r b L B U V) (repeatCost (Fintype.card ι) M m R) := by
  have hs := scalar_repeat (U := U) (V := V) H.bpos H.bsmall ht
    (datum_first hu) (datum_second hu)
    (fun x hx => same_phase (he x hx)) (fun x hx => H.repeat_vv hr (he x hx))
    (fun x hx => (ShortMod.of_bin H.cpos (same_rough (he x hx))).mono hr.le)
  have hv (a : Fin m) := slope_from_pair (U := U) (V := V) (J := amp b a)
    H.lpos (H.narrow a) ht (fun x hx => congrFun (congrArg Prod.fst (he x hx)) a)
  unfold repeatCost
  simpa only [prod_const,card_univ,Fintype.card_fin] using H.count_words hu (fun _ => slopeCost M) hv hs

theorem Tame.triple (H : Tame b M q L B C)
    (hu : Fixed s (fun x => joint b L B (U x))) {i j : ι}
    (hi : r.t i ≠ 0) (hj : r.t j ≠ 0) (ht : r.t i ≠ r.t j)
    (he : Fixed s (fun x => words r b L B U V x i))
    (hf : Fixed s (fun x => words r b L B U V x j)) :
    Few s (words r b L B U V) (tripleCost (Fintype.card ι) M m) := by
  have hs := scalar_three (U := U) (V := V) H.bpos H.bsmall hi hj ht
    (datum_first hu) (datum_second hu)
    (fun x hx y hy => same_phase (he x hx y hy))
    (fun x hx y hy => same_rough (he x hx y hy))
    (fun x hx y hy => same_rough (hf x hx y hy))
  have hv (a : Fin m) := slope_from_next (U := U) (V := V)
    H.lpos (H.narrow a) (datum_coord hu a) hi
    (fun x hx y hy => congrFun (congrArg Prod.fst (he x hx y hy)) a)
  unfold tripleCost
  simpa only [prod_const,card_univ,Fintype.card_fin] using H.count_words hu (fun _ => slopeCost M) hv hs

end
end Erdos1183.Slot
