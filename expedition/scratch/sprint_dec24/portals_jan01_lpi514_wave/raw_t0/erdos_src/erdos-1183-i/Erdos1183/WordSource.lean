import Erdos1183.WordAngle
import Erdos1183.WordSpace
import Erdos1183.SlotDrift

/-! A selected arithmetic datum supplies the observations of a band.
The empty pane inserts no radix and has constant observations. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits


namespace Pane

def empty : Pane where
  m := 0
  p := fun _ => 1
  b i := Fin.elim0 i
  q := 1
  L := 1
  B := 1
  C := 1
  factor := 1
  ppos := by simp [radix]
  bpos := by decide
  ratio := by decide

@[simp] theorem empty_P : empty.P = 1 := by simp [P,empty,radix]

def Separate (A : Pane) (k : ℕ) :=
  ∀ x y : ℤ, A.rough x = A.rough y → |x-y| ≤ (k:ℤ) → x = y

variable {a m L w R z M N Z : ℕ} [NeZero R] {banned : Finset ℕ}
  (U : Data a m L w R banned)

structure Fits (U : Data a m L w R banned) (z : ℕ) : Prop where
  ha : 4 ≤ a
  hm : 6 ≤ m
  hL : 0 < L
  hz : 0 < z
  hza : z ≤ a
  hl : 2*m*L^2 ≤ z
  hw : (4*w)^4 ≤ U.q
  hwide : L ≤ w

namespace Fits
variable {U} (h : Fits U z)

def pane (h : Fits U z) : Pane where
  m := m
  p := U.prime
  b := U.choice
  q := U.q
  L := L
  B := U.B z
  C := U.C z
  factor := z^2
  ppos := radix_pos U.isPrime
  bpos := (U.estimate (by have := h.ha; omega) (by have := h.hm; omega) h.hz h.hza).pos
  ratio := Nat.mul_comm _ _

theorem valid (hmz : 12*M^4 < z) (hM : 0 < M) : h.pane.Valid M :=
  U.regular (by have := h.ha; omega) (by have := h.hm; omega) h.hL hmz h.hza hM h.hl

theorem separate (k : ℕ) (hk : k ≤ gapSize (radix U.prime) U.q L m) : h.pane.Separate k := by
  intro x y he hs
  by_contra hn
  have hh := U.certified.gap _ (sub_ne_zero.mpr hn) (short_of_main U.isPrime h.hL (le_refl L) he)
  rw [← Int.natCast_natAbs] at hs
  exact hh.not_ge ((Int.ofNat_le.mp hs).trans hk)

theorem capable (hmz : 12*M^4 < z) (hM : 0 < M) (hn : 64*N^2*(M+1) ≤ z) :
    h.pane.Capable M N := by
  exact ⟨Trajectory.highOfData (m := m) U (by have := h.ha; omega) (by have := h.hm; omega)
    h.hL hmz h.hza hM h.hl hn,rfl,rfl,fun _ _ he => he⟩

theorem angular (hmz : 12*M^4 < z) (hM : 0 < M)
    (hw : 3*M*L ≤ w) (hZ : 6*M^2*(1+2*M*Z) < z) : h.pane.Angular M Z :=
  ⟨w,_,U.regime h.ha h.hm h.hL hmz h.hza hM h.hl h.hw hw hZ⟩

end Fits
end Pane
end
end Erdos1183.Word
