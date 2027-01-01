import Erdos1183.TreeClockQuery
import Erdos1183.TreeTiny

/-! The active GRID and rectangle tests use the same scale as the
carried GRID test, with cube dimension u and cap at most 2^u. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Terminal Terminal.Run Growth Growth.Design Erdos1183.Tree.Dyadic Incoming
open scoped Classical BigOperators
noncomputable section

variable {B c n u w e d l m k p K : ℕ} {A : Recipe.Tuning}
    {S : Finset ℕ} {F : Profile B}

theorem local_prod (hp : p ≤ u) (hi : m < 2^level u) :
    ProductBound (splitGap (2*u)+1) (2*m+1) p (lossBits (level u) u) := by
  have hh : ProductBound (splitGap (2*u)+1) (2*m+1) (u+1) (lossBits (level u) u) :=
    few_product hi
  have ht := hp.trans (Nat.le_succ _)
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) ht)
    (Nat.pow_le_pow_right (Nat.succ_pos _) ht)).trans hh

variable (h : A.Large n u w l)
include h

def localGrid (h : A.Large n u w l) (hp : p ≤ u) (hk : K ≤ 2^u)
    (ht : ProductTests S p (side u (lg n)) (depth u (lg n)) (A.B*lg n))
    (hf : RectangleFree S K) : Local S (Nat.log 2 n) where
  B := A.B
  K := K
  q := p
  M := side u (lg n)
  T := depth u (lg n)
  L := A.B*lg n
  B' := depth u (lg n)
  i := level u
  D := lossBits (level u) u
  j := u
  pos := A.capRatio
  grid := scale h
  bound := le_rfl
  loss := save h (cost_aux (le_trans (by decide) h.big) le_rfl).2.1
  chains := hk.trans ((Dyadic.two_mono (by omega : u ≤ 2*u)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < (4:ℕ))))
  prod := local_prod hp (scale h).budget
  tests := ht
  free := hf

theorem room (hc : 0 < c) (hu : c ≤ u) (hk : K ≤ 2^u) :
    2*(A.B*lg n)*K ≤ 2^(Dyadic.units (lg n) c) := by
  have ht : 4*u*c ≤ lg n := by
    have hl := Nat.mul_le_mul (Nat.mul_le_mul (le_trans (by decide : 4 ≤ 2^32) h.big)
      (le_refl u)) hu
    rw [← sq,← pow_succ] at hl
    exact hl.trans (spare h (by decide))
  have hs := units_many hc ht
  have hw : 2*(A.B*lg n)*K ≤ 2^(1+(u+u)+u) := by
    rw [pow_add,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide)
      (Nat.mul_le_mul (h.B.trans Nat.lt_two_pow_self.le) h.visible.le)) hk
  exact hw.trans (Dyadic.two_mono (by have := h.pos;omega))

theorem native (hB : A.B = B) (hc : F.c ≤ u) (ha : sliceBase B F.R ≤ u)
    (hd : sliceStart B F.R ≤ u) (hp : p ≤ u) (hk : K ≤ 2^u)
    (ht : ProductTests S p (side u (lg n)) (depth u (lg n)) (A.B*lg n))
    (hf : RectangleFree S K) (hy : F.NoTiny n e S) :
    F.Native (fun _ => e) n S := by
  refine ⟨localGrid h hp hk ht hf,⟨hB,?_,?_,hd⟩,hy⟩
  · exact room h F.positive.2.2.1 hc hk
  exact slow h le_rfl (cost_aux (le_trans (by decide) h.big) le_rfl).2.1 ha

end
end Erdos1183.Tree.Compare.Clock

