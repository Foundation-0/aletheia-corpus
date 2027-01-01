import Erdos1183.WordPost

/-! Deduplicate physical realizations before computing any local load. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


variable {α β : Type*} {s r : Finset α} {X Y : α → ℤ} {M g : ℕ}

open Erdos1183.Auxiliary

variable {ι : Type*} [DecidableEq ι] {I : α → Finset ℕ} {K : α → ℕ → ι}
   {T : α → ℕ → Bool} {n l : ℕ}


namespace Posted
variable (h : U.Posted H a i g M b s X Y I K)
include h

theorem recover {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hw : line (U.W H e) M (X x) (Y x) = line (U.W H e) M (X y) (Y y))
    (ht : (I x,T x) = (I y,T y)) :
    U.post H a i M X Y I K T x = U.post H a i M X Y I K T y := by
  have he (j : ℕ) : line (U.plus H a i) M (X x) (Y x) j =
      line (U.plus H a i) M (X y) (Y y) j := w_plus (congrFun hw j) a i
  have hF : line (U.V H a i) M (X x) (Y x) = line (U.V H a i) M (X y) (Y y) :=
    funext fun j => plus_V (he j)
  have hK : K x = K y := funext fun j => (h.codes x hx y hy j j).mpr (he j)
  rw [post,post,hF,hK,(Prod.mk.inj ht).1,(Prod.mk.inj ht).2]

theorem through (he : e ≤ i) (hb : 0 < b)
    (ht : ∀ r ⊆ s, Fixed r (fun x => line (U.W H e) M (X x) (Y x)) →
      Few r (fun x => (I x,T x)) n) (z : ι) :
    ((s.image (U.post H a i M X Y I K T)).filter fun p => z ∈ p.scope b).card ≤
      Lines.charge U a e i g M * n := by
  let P := U.post H a i M X Y I K T
  let R := s.filter fun x => z ∈ (P x).scope b
  have hr : R ⊆ s := filter_subset _ _
  have heq : (s.image P).filter (fun p => z ∈ p.scope b) ⊆ R.image P := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hb⟩)
  refine (card_le_card heq).trans ?_
  rcases R.eq_empty_or_nonempty with hem|⟨w,hw⟩
  · simp [hem]
  have hs (x : α) (hx : x ∈ R) : ∃ j ≤ M, K x j = z := by
    obtain ⟨j,hj,he⟩ := mem_image.mp (mem_filter.mp hx).2
    exact ⟨j,h.within x (hr hx) _ ((h.valid (hr hx) T).chosen.sub hj),he⟩
  obtain ⟨j,_,hj⟩ := hs w hw
  have hc : Few R (fun x => line (U.W H e) M (X x) (Y x)) (Lines.charge U a e i g M) := by
    refine (h.toLines.restrict hr).through_any he
      (K := line (U.plus H a i) M (X w) (Y w) j) (U.plus H a i)
      (fun _ _ h => h) ?_ (fun _ hx => h.pair hb (hr hx))
    intro x hx
    obtain ⟨k,hk,he⟩ := hs x hx
    exact ⟨k,hk,(h.codes _ (hr hx) _ (hr hw) k j).mp (he.trans hj.symm)⟩
  apply Few.card
  refine hc.after ?_
  intro r hR hW
  exact (ht r (hR.trans hr) hW).of_fibers fun x hx y hy =>
    h.recover (hr (hR hx)) (hr (hR hy)) (hW x hx y hy)

end Posted
end Layout
end
end Erdos1183.Word
