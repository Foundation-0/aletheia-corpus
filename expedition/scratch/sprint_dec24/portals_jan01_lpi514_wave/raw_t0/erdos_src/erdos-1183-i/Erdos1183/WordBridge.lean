import Erdos1183.WordCounts

/-! Upgrading the central letter from plus to W. Only one scalar
bin from each earlier unresolved slot needs to be added. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


variable {α : Type*} {s : Finset α} {X : α → ℤ}

def extra (U : Layout) (a e j : ℕ) :=
  if j < a then U.R j * U.P j else if j < e then U.P j else U.P j/(U.slot j).B+1

def bridge (U : Layout) (a e i : ℕ) := ∏ j ∈ range i, U.extra a e j

theorem fine_few (h : Fixed s (fun x => U.rough j (X x))) :
    Few s (fun x => U.fine j (X x)) (U.P j/(U.slot j).B+1) := by
  have h1 : (0:ℤ) < (U.slot j).B := by exact_mod_cast (U.slot j).bpos
  have hh := few_bin (s := s) (fun x => phaseNum (U.slot j).b * (U.Q j (X x))^2)
    (U.ppos j) h1
  rw [Int.toNat_natCast] at hh
  refine hh.of_fibers ?_
  intro x hx y hy he
  have hu := congrArg Prod.fst (h x hx y hy)
  have hv := same_phase (h x hx y hy)
  exact Prod.ext hu (Prod.ext hv he)

theorem packet_few (hj : j < i) (hh : i ≤ H)
    (h : Fixed s (fun x => U.plus H a i (X x))) :
    Few s (fun x => U.packet e j (X x)) (U.extra a e j) := by
  have hv : Few s (fun x => U.val j (X x)) (U.P j) :=
    few_residue (fun x => U.Q j (X x)) (U.ppos j)
  have hu (x y : α) (hu : U.raw j (X x) = U.raw j (X y))
      (he : U.val j (X x) = U.val j (X y)) : U.packet e j (X x) = U.packet e j (X y) := by
    have ht : U.fine j (X x) = U.fine j (X y) := (U.slot j).periodic he
    simp only [packet,hu,ht,exactRead,he]
  unfold extra
  split
  · have hr : Few s (fun x => U.raw j (X x)) (U.R j) := digit_any _ (U.raw_pos j) _ X
    exact (hr.pair hv).of_fibers fun x _ y _ he => hu x y (Prod.mk.inj he).1 (Prod.mk.inj he).2
  next hn =>
    have ha := le_of_not_gt hn
    have hr (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s) :=
      (key_eq.mp (h x hx y hy)).raw j ha (hj.trans_le hh)
    split
    · exact hv.of_fibers fun x hx y hy => hu x y (hr x hx y hy)
    next hl =>
      have hs : Fixed s (fun x => U.rough j (X x)) :=
        fun x hx y hy => (key_eq.mp (h x hx y hy)).rough j ha (hj.trans_le hh)
      refine (fine_few hs).of_fibers ?_
      intro x hx y hy he
      simp only [packet,hr x hx y hy,he,exactRead,ite_eq_right hl]

theorem upgrade (ha : a ≤ i) (he : e ≤ i) (hh : i ≤ H)
    (h : Fixed s (fun x => U.plus H a i (X x))) :
    Few s (fun x => U.W H e (X x)) (U.bridge a e i) := by
  have hv := few_pi (fun j : ↥(range i) => fun x => U.packet e j (X x))
    (fun j => U.extra a e j)
    (fun j => packet_few (mem_range.mp j.property) hh h)
  rw [prod_coe_sort] at hv
  refine hv.of_fibers ?_
  intro x hx y hy hw
  have ht := key_eq.mp (h x hx y hy)
  have hp (j : ℕ) (hj : j < i) := congrFun hw ⟨j,mem_range.mpr hj⟩
  simp only [packet,Prod.mk.injEq] at hp
  have hf (j : ℕ) (_ : 0 ≤ j) (hj : j < H) (_ : 0 ≤ j) : U.fine j (X x) = U.fine j (X y) :=
    if hm : j < i then (hp j hm).2.1 else ht.fine j (by omega) hj (by omega)
  refine w_eq.mpr ⟨ht.top,?_,?_,hf,?_⟩
  · intro j _ hj
    by_cases hm : j < i
    · exact (hp j hm).1
    exact ht.raw j (by omega) hj
  · exact fun j h0 hj => (U.slot j).refine_main (hf j h0 hj h0)
  · intro j _ _ hj
    simpa only [exactRead,ite_eq_left hj] using (hp j (hj.trans_le he)).2.2

end Layout
end
end Erdos1183.Word
