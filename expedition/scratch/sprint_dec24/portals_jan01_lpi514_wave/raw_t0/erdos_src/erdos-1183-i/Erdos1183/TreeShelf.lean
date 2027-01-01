import Erdos1183.TreePhase
import Erdos1183.TreePair
import Erdos1183.WordAngle
import Erdos1183.WordDrift

/-! Read each hidden slot of a layout as a channel. The angular scale
may depend on the slot. Cross matches above the finite near list are
reported separately before any two-match extraction. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal Terminal.Giant Incoming Row Slot Word
open scoped Classical BigOperators
noncomputable section

variable {M : ℤ} {V : Channel M} {U : Layout} {H e a i l j x y Y n k r : ℕ}

structure Reads (U : Layout) (i : ℕ) (V : Channel M) : Prop where
  place : V.D = U.D i
  radix_eq : radix V.p = U.P i
  test : ∀ x y, U.fine i y = U.fine i x →
    joint V.b V.L V.B (y/(V.D:ℤ)) = joint V.b V.L V.B (x/(V.D:ℤ))

theorem ready_reads {m Z : ℕ} (T : Layout.Ready U H e m Z) (i : ↥(U.hidden H e)) :
    Reads U i.val (T.channel i) := ⟨rfl,rfl,fun _ _ h => h⟩

theorem Reads.alias (h : Reads U i V) (h₁ : U.fine i y = U.fine i x)
    (h₂ : ¬(U.P i : ℤ) ∣ U.Q i y - U.Q i x) : Alias V (reading x y) := by
  refine ⟨h.test _ _ h₁,?_⟩
  rw [h.radix_eq,h.place]
  exact h₂

structure Shelf (U : Layout) (H e : ℕ) where
  M : ℕ → ℤ
  channel : ∀ i : ↥(U.hidden H e), Channel (M i.val)
  models : ∀ i, Reads U i.val (channel i)
  Y : ℕ → ℕ
  margins : ∀ i, Margin (channel i) (Y i)
  near : Finset ℕ
  loss : ℕ → ℕ

namespace Shelf
variable (T : Shelf U H e)

def cutoff (i : ℕ) := if h : i ∈ U.hidden H e then Threshold.cutoff (T.channel ⟨i,h⟩) else 0

theorem cutoff_eq (hi : i ∈ U.hidden H e) :
    T.cutoff i = Threshold.cutoff (T.channel ⟨i,hi⟩) := dite_eq_left hi

def slots (T : Shelf U H e) (n : ℕ) : Slots where
  near := T.near
  cutoff := T.cutoff
  loss := T.loss
  hit := fun i x y => ∃ hi : i ∈ U.hidden H e, Slow (T.channel ⟨i,hi⟩) (T.Y i) n (reading x y)
  thin := fun x y => ∃ i ∈ T.near, ∃ hi : i ∈ U.hidden H e,
    Fast (T.channel ⟨i,hi⟩) (T.Y i) n (reading x y)
  far := fun x y => ∃ i ∉ T.near, ∃ hi : i ∈ U.hidden H e,
    Alias (T.channel ⟨i,hi⟩) (reading x y)

theorem coincidence (hxy : x ≠ y) (he : U.W H e x = U.W H e y) :
    ∃ i : ↥(U.hidden H e), Alias (T.channel i) (reading x y) := by
  obtain ⟨i,hi,hv⟩ : ∃ i ∈ U.hidden H e, U.val i (y:ℤ) ≠ U.val i (x:ℤ) := by
    by_contra! hz
    have hd := Layout.physical he.symm
    rw [sum_eq_zero (fun i hi => show U.diff y x i = 0 by
      rw [Layout.diff,hz i hi,sub_self,mul_zero])] at hd
    exact hxy (by omega)
  have h₁ := (Layout.w_eq.mp he.symm).fine i (Nat.zero_le _) (Layout.mem_hidden.mp hi).1 (Nat.zero_le _)
  refine ⟨⟨i,hi⟩,(T.models _).alias h₁ ?_⟩
  intro h
  have ht : U.Q i x ≡ U.Q i y [ZMOD (U.P i : ℤ)] := Int.modEq_iff_dvd.mpr h
  exact hv ht.symm

theorem classify {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} (hc : 10*(r+T.near.card+2) ≤ k) :
    Classify P wt (fun x : ℕ => U.plus H a l x) (fun x : ℕ => U.W H e x)
      r k (T.slots n) := by
  refine ⟨hc,fun _ _ he => Layout.w_plus he _ _,?_⟩
  intro x _ y _ hxy he
  obtain ⟨i,hi⟩ := T.coincidence hxy he
  by_cases h : i.val ∈ T.near
  · by_cases hh : Fast (T.channel i) (T.Y i) n (reading x y)
    · exact .inr (.inl ⟨_,h,i.property,hh⟩)
    · exact .inr (.inr ⟨_,h,i.property,hi,le_of_not_gt fun hu => hh ⟨hi.agree,hu⟩⟩)
  · exact .inl ⟨_,h,i.property,hi⟩

end Shelf
end
end Erdos1183.Tree.Remote


