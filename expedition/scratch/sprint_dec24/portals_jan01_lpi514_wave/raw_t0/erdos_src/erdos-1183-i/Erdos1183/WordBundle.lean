import Erdos1183.WordRaw

/-! Counting W readings band by band. The cutoff g only restricts
the positions of one candidate row at a time. Its actual containing
block may depend on that row. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

variable {α ι : Type*} [Fintype ι] {s : Finset α} {M : ℕ} {t : ι → ℤ} {X Y : α → ℤ}

namespace Layout
variable {U : Layout} {H a e i j g v : ℕ}


structure Rows (U : Layout) (H a e i g M : ℕ) (s : Finset α)
    (t : ι → ℤ) (X Y : α → ℤ) : Prop where
  low : a ≤ i
  room : i < g
  top : g ≤ H
  pos : 0 < M
  times : ∀ j, |t j| ≤ (M:ℤ)
  small : ∀ x ∈ s, 0 ≤ Y x ∧ Y x < (U.D (i+1):ℤ)
  inside : ∀ x ∈ s, ∀ j, U.Q g (X x+t j*Y x) = U.Q g (X x)
  anchor : Fixed s (fun x => U.W H e (X x))
  regular : ∀ j, a ≤ j → j < g → U.P j ≠ 1 → (U.slot j).Valid M

def exactRead (U : Layout) (e i : ℕ) (x : ℤ) := if i < e then U.val i x else 0

def packet (U : Layout) (e i : ℕ) (x : ℤ) :=
  (U.raw i x,U.fine i x,U.exactRead e i x)

variable (r : U.Rows H a e i g M s t X Y)

namespace Rows

include r

theorem high {x y : α} (hx : x ∈ s) (hy : y ∈ s) (z : ι) :
    U.Agree H g 0 e (X x+t z*Y x) (X y+t z*Y y) := by
  have h1 := Agree.of_quot (b := 0) (e := e) (r.inside x hx z) r.top
  have h2 := Agree.of_quot (b := 0) (e := e) (r.inside y hy z) r.top
  have h3 := (w_eq.mp (r.anchor _ hx _ hy)).mono (Nat.zero_le g) le_rfl le_rfl
  exact key_eq.mp ((key_eq.mpr h1).trans ((key_eq.mpr h3).trans (key_eq.mpr h2).symm))

theorem collect (cost : ℕ → ℕ)
    (h : ∀ j < g, Few s (stream (U.packet e j) t X Y) (cost j)) :
    Few s (stream (U.W H e) t X Y) (∏ j ∈ range g, cost j) := by
  have hh := few_pi (fun j : ↥(range g) => stream (U.packet e j) t X Y)
    (fun j => cost j) (fun j => h j (mem_range.mp j.property))
  rw [prod_coe_sort] at hh
  refine hh.of_fibers ?_
  intro x hx y hy he
  funext z
  have hu := r.high hx hy z
  have hl (j : ℕ) (hj : j < g) :=
    congrFun (congrFun he ⟨j,mem_range.mpr hj⟩) z
  simp only [stream,packet,Prod.mk.injEq] at hl
  have hf (j : ℕ) (_ : 0 ≤ j) (hj : j < H) (_ : 0 ≤ j) :
      U.fine j (X x+t z*Y x) = U.fine j (X y+t z*Y y) :=
    if hv : j < g then (hl j hv).2.1 else hu.fine _ (by omega) hj (Nat.zero_le _)
  refine w_eq.mpr ⟨hu.top,?_,?_,hf,?_⟩
  · intro j _ hj
    by_cases hv : j < g
    · exact (hl j hv).1
    · exact hu.raw j (by omega) hj
  · intro j h0 hj
    exact (U.slot j).refine_main (hf j h0 hj h0)
  · intro j _ hj hj'
    by_cases hv : j < g
    · simpa only [exactRead,ite_eq_left hj'] using (hl j hv).2.2
    · exact hu.val j (by omega) hj hj'

end Rows
end Layout
end
end Erdos1183.Word
