import Erdos1183.WordLines

/-!
Additional exact readings at a later epoch. At a fixed anchor
the starting digit is known. Only the moving places can incur
a radix cost at the slope. All higher slopes have quotient zero.
-/
namespace Erdos1183.Word.Layout.Rows
open Finset Erdos1183.Row
open scoped Classical
noncomputable section

variable {α β γ ι : Type*} [Fintype ι] {s : Finset α} {M : ℕ}
    {t : ι → ℤ} {X Y : α → ℤ}
    {U : Layout} {H a e i j g u : ℕ}

def detail (U : Layout) (e i j n M : ℕ) :=
  if j < e then (if j ≤ i then U.P j else 1) * digitCost n M else 1

def supplement (U : Layout) (e i g n M : ℕ) :=
  ∏ j ∈ range g, detail U e i j n M

variable (r : U.Rows H a e i g M s t X Y)
include r

theorem literal (hj : j < g) :
    Few s (stream (U.exactRead e j) t X Y) (detail U e i j (Fintype.card ι) M) := by
  by_cases he : j < e
  · have hx : Fixed s (fun x => U.val j (X x)) :=
      fun _ hn _ hm => (w_eq.mp (r.anchor _ hn _ hm)).val _ (Nat.zero_le _) (hj.trans_le r.top) he
    have hy : Few s (fun x => U.val j (Y x)) (if j ≤ i then U.P j else 1) := by
      split
      · exact digit_any _ (U.ppos j) _ _
      next hi =>
        apply Fixed.few
        intro x hn y hm
        exact congrArg (fun u => u % (U.P j:ℤ))
          ((r.zero_slope (lt_of_not_ge hi) _ hn).trans (r.zero_slope (lt_of_not_ge hi) _ hm).symm)
    have hh := digit_few (U.pos j) (U.ppos j) r.pos r.times (X := X) (Y := Y) hx.few hy
    rw [one_mul] at hh
    rw [detail,ite_eq_left he,
      show U.exactRead e j = U.val j by funext x; simp only [exactRead,ite_eq_left he]]
    exact hh
  rw [detail,ite_eq_right he]
  apply Fixed.few
  intro x _ y _
  funext z
  simp only [stream,exactRead,ite_eq_right he]

theorem upgrade_exact {C : α → β} {F : α → γ} (hc : Few s C u)
    (hf : ∀ x ∈ s, ∀ y ∈ s, C x = C y →
      (∀ z, U.W H 0 (X x+t z*Y x) = U.W H 0 (X y+t z*Y y) →
            U.W H e (X x+t z*Y x) = U.W H e (X y+t z*Y y)) → F x = F y) :
    Few s F (u * supplement U e i g (Fintype.card ι) M) := by
  have hh := few_pi (fun j : ↥(range g) => stream (U.exactRead e j) t X Y)
    (fun j => detail U e i j (Fintype.card ι) M) (fun j => r.literal (mem_range.mp j.property))
  rw [prod_coe_sort (f := fun j => detail U e i j (Fintype.card ι) M)] at hh
  refine (hc.pair hh).of_fibers ?_
  intro x hx y hy he
  obtain ⟨ho,hd⟩ := Prod.mk.inj he
  apply hf x hx y hy ho
  intro z hz
  have h := w_eq.mp hz
  refine w_eq.mpr ⟨h.top,h.raw,h.rough,h.fine,?_⟩
  intro j _ hj hj'
  by_cases hv : j < g
  · have hh := congrFun (congrFun hd ⟨j,mem_range.mpr hv⟩) z
    simpa only [stream,exactRead,ite_eq_left hj'] using hh
  exact (r.high hx hy z).val _ (le_of_not_gt hv) hj hj'

end
end Erdos1183.Word.Layout.Rows
