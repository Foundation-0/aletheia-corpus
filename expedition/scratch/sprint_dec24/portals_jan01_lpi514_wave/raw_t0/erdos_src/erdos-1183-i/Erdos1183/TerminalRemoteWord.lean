import Erdos1183.TerminalRemoteTrajectory
import Erdos1183.TerminalRemoteBox

/-! Only the hidden positions below the local cutoff enter the
remote trajectory. Actual equalities still use the full word. -/

namespace Erdos1183.Word.Layout

open Finset Erdos1183.Terminal Erdos1183.Trajectory Erdos1183.Digits
open scoped Classical
noncomputable section

variable {U : Layout} {M N a b c e H i j k z : ℕ} {x y : ℤ}

theorem through (hc : c ≤ H) (he : U.W H e x = U.W H e y) :
    x-y = (∑ i ∈ U.hidden c e, U.diff x y i) + (U.D c:ℤ)*(U.Q c x-U.Q c y) := by
  have h := telescope (H := c) (fun i hi =>
    (w_eq.mp he).raw i (Nat.zero_le _) (hi.trans_le hc))
  have hh : ∑ i ∈ U.hidden c e, U.diff x y i = ∑ i ∈ range c, U.diff x y i := by
    apply sum_subset (filter_subset ..)
    intro i hi hn
    have hm : i ∉ U.hidden H e := fun hm =>
      hn (mem_hidden.mpr ⟨mem_range.mp hi,(mem_hidden.mp hm).2⟩)
    rw [diff,outside he ((mem_range.mp hi).trans_le hc) hm,sub_self,mul_zero]
  rwa [hh]

def Spaced.cut (T : Spaced U c e z M N) (hc : c ≤ H) :
    T.family.Cut (U.W H e) (U.D c) where
  pos := U.pos _
  flanks := T.flank
  readout := by
    intro x y he j
    have hi := (mem_hidden.mp (mem_filter.mp j.property).1).1.trans_le hc
    exact (T.good j j.property).metric.choose_spec.2.2 _ _
      ((w_eq.mp he).fine j (Nat.zero_le _) hi (Nat.zero_le _))
  unchanged := by
    intro x y he j
    have hi := (mem_hidden.mp (mem_filter.mp j.property).1).1.trans_le hc
    rw [T.r]
    exact ⟨(w_eq.mp he).raw (j.val-1) (Nat.zero_le _) (by omega),
      (w_eq.mp he).raw _ (Nat.zero_le _) hi⟩
  remainder := by
    intro x y he
    have h := through hc he
    have hsum : (∑ j : ↥(U.higher c e z), U.diff x y j) +
        (∑ j : ↥(U.lower c e z), U.diff x y j) = ∑ i ∈ U.hidden c e, U.diff x y i := by
      rw [sum_coe_sort,sum_coe_sort,higher,lower,sum_filter_add_sum_filter_not]
    rw [← hsum] at h
    simp only [T.r]
    exact h

end
end Erdos1183.Word.Layout

namespace Erdos1183.Terminal.Neighbourhood

open Finset Erdos1183.Trajectory
open scoped Classical

variable {α β J I : Type*} [DecidableEq α] [Fintype α] [Fintype J] [Fintype I]
variable {D : Neighbourhood} {F : ℤ → β} {S : Finset ℕ}
variable {q i k M n l bits step B : ℕ} {d : ℤ}
variable {H : Family J I M (projectionCost (k+1) M)}

theorem Hits.remote (h : D.Hits S q i F M d k step) (Z : H.Cut F B)
    (hm : 0 < M) (hc : n ≤ B)
    (hw : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ n)
    (hl : H.height n ≤ 2^l)
    (hb : PaletteBits (k+1) (Fintype.card H.Vector) (H.remoteCount k) l bits) :
    D.FibreInput S q i (2^(bits * bundleSize (Fintype.card H.Vector) bits (step+1))) α := by
  intro E T hT y hy hnear u b hpos hu t
  obtain ⟨⟨ref,hmatch⟩,hcap⟩ := h y hy
  have ht : ∀ U, IsIdeal U → b+weight u U ∈ D.patch S q i y := by
    intro U hi
    have hx := hu U hi
    exact mem_filter.mpr ⟨hT hx,hnear _ hx⟩
  have hw' : ∀ x ∈ D.patch S q i y, ∀ z ∈ D.patch S q i y, ((x:ℤ)-z).natAbs ≤ n :=
    fun x hx z hz => hw x (mem_filter.mp hx).1 z (mem_filter.mp hz).1
  exact (Z.bound hmatch hm hc hw' hl hb ht hpos hcap).2 t

end Erdos1183.Terminal.Neighbourhood
