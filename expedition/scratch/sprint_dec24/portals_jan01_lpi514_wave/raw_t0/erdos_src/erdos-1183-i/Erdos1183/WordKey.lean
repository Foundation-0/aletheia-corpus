import Erdos1183.Layout

/-! Slow keys use bands in [a,H), the finer observation on i ≥ b,
and an additional exact reading on i < e. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


def key (U : Layout) (H a b e : ℕ) (x : ℤ) :=
  (U.Q H x,fun i : ↥(Ico a H) =>
    (U.raw i x, U.rough i x, if b ≤ i.val then some (U.fine i x) else none,
      if i.val < e then U.val i x else 0))

structure Agree (U : Layout) (H a b e : ℕ) (x y : ℤ) : Prop where
  top : U.Q H x = U.Q H y
  raw : ∀ i, a ≤ i → i < H → U.raw i x = U.raw i y
  rough : ∀ i, a ≤ i → i < H → U.rough i x = U.rough i y
  fine : ∀ i, a ≤ i → i < H → b ≤ i → U.fine i x = U.fine i y
  val : ∀ i, a ≤ i → i < H → i < e → U.val i x = U.val i y

theorem key_eq : U.key H a b e x = U.key H a b e y ↔ Agree U H a b e x y := by
  constructor
  · intro h
    obtain ⟨ht,hf⟩ := Prod.mk.inj h
    have hh (i : ℕ) (ha : a ≤ i) (hi : i < H) := congrFun hf ⟨i,mem_Ico.mpr ⟨ha,hi⟩⟩
    simp only [Prod.mk.injEq] at hh
    refine ⟨ht,fun i ha hi => (hh i ha hi).1,fun i ha hi => (hh i ha hi).2.1,?_,?_⟩
    · intro i ha hi hb
      simpa only [ite_eq_left hb,Option.some.injEq] using (hh i ha hi).2.2.1
    · intro i ha hi he
      simpa only [ite_eq_left he] using (hh i ha hi).2.2.2
  · intro h
    refine Prod.ext h.top (funext ?_)
    rintro ⟨i,hi⟩
    obtain ⟨ha,hh⟩ := mem_Ico.mp hi
    refine Prod.ext (h.raw i ha hh) (Prod.ext (h.rough i ha hh) (Prod.ext ?_ ?_))
    · dsimp only [key]
      split
      · exact congrArg some (h.fine i ha hh ‹_›)
      · rfl
    · dsimp only [key]
      split
      · exact h.val i ha hh ‹_›
      · rfl

theorem Agree.mono (h : Agree U H a b e x y) (hc : a ≤ c) (hj : b ≤ j) (hk : k ≤ e) :
    Agree U H c j k x y :=
  ⟨h.top,fun i hi => h.raw i (hc.trans hi),fun i hi => h.rough i (hc.trans hi),
    fun i hi hh hf => h.fine i (hc.trans hi) hh (hj.trans hf),
    fun i hi hh hf => h.val i (hc.trans hi) hh (hf.trans_le hk)⟩

theorem Agree.of_quot (he : U.Q a x = U.Q a y) (ha : a ≤ H) : Agree U H a b e x y := by
  have h (i : ℕ) (hi : a ≤ i) := U.Q_higher hi he
  refine ⟨h H ha,?_,?_,?_,?_⟩
  · intro i hi _
    rw [U.raw_eq,U.raw_eq,h i hi]
  · exact fun i hi _ => congrArg (U.slot i).rough (h i hi)
  · exact fun i hi _ _ => congrArg (U.slot i).fine (h i hi)
  · exact fun i hi _ _ => congrArg (· % (U.P i:ℤ)) (h i hi)

def W (U : Layout) (H e : ℕ) := U.key H 0 0 e
def V (U : Layout) (H a i : ℕ) := U.key H a (i+1) 0
def plus (U : Layout) (H a i : ℕ) := U.key H a i 0

theorem w_eq : U.W H e x = U.W H e y ↔ Agree U H 0 0 e x y := key_eq

theorem w_plus (he : U.W H e x = U.W H e y) (a i : ℕ) :
    U.plus H a i x = U.plus H a i y :=
  key_eq.mpr ((w_eq.mp he).mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

end Layout
end
end Erdos1183.Word
