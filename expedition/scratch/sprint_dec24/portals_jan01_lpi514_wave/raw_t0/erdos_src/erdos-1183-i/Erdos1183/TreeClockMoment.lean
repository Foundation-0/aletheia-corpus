import Erdos1183.TreeClockSetup
import Erdos1183.TimeEpoch

/-! Uniform clock choices from one local index. The refined key is
read two bands below that index, and any epoch in the upper half
of the available range may be used for the full key. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Terminal Terminal.Run Terminal.Neighbourhood Growth Growth.Design
open Erdos1183.Tree.Dyadic Incoming Recipe.Tuning Filter
open scoped Classical BigOperators
noncomputable section

variable {H B n c k C V d i m L N J : ℕ} {F : Profile B} {A : Setup F}
    {v : Kit H}

structure Moment (A : Setup F) (H n J : ℕ) : Prop extends A.Scales H n where
  fresh : idx n ≤ 2*J
  before : J ≤ idx n

theorem Scales.moment (h : A.Scales H n) (h₀ : c < idx n-2)
    (hj : idx n-2 ≤ i) (hi : i ≤ idx n) : A.Moment H n (Time.epoch c i) := by
  refine ⟨h,?_,(Time.epoch_le (h₀.trans_le hj)).trans hi⟩
  have hh := Time.epoch_end c i
  unfold Time.nextEpoch at hh
  have := h.first
  omega

namespace Moment
variable (t : A.Moment H n J)

def active (t : A.Moment H n J) : Query H B F.c n :=
  ⟨A.light,uAt n,wAt n,A.lower n,Time.exacted J,padAt n,
    Time.back (idx n-2),idx n-2,A.k,A.C,uAt n,uAt n,
    t.good J t.fresh t.before,t.light,t.light.pos,le_rfl,le_rfl⟩

def stop (t : A.Moment H n J) : Query H B F.c n :=
  ⟨A.heavy,uAt n,wAt n,A.lower n,Time.exacted J,padAt n,
    Time.back (idx n-2),idx n-2,A.k,A.C,uAt n,uAt n,
    t.good J t.fresh t.before,t.heavy,t.heavy.pos,le_rfl,le_rfl⟩

include t

theorem horizon (v : Kit H) (hm : idx n < m) :
    Remote.Horizon v m t.stop.e t.stop.a t.stop.b n := by
  have hi : idx n-2 < idx n := by have := t.first;omega
  exact t.stop.z.horizon v t.heavy.npos (Nat.pow_pos (by decide))
    t.old (t.query.trans_lt hi) hi hm

theorem charge {rate : ℝ} (hr : (A.rate:ℝ) ≤ rate) :
    (t.active.recipe.coefficient:ℝ)+1 ≤ rate ∧
    (quoteCost t.stop.C (fibreCost t.stop.k 1):ℝ) ≤ rate+1 ∧
    ((8*t.stop.recipe.coefficient:ℕ):ℝ) ≤ rate+1 := by
  have h₁ : t.active.recipe.coefficient+1 ≤ A.rate := by
    change ((A.light.C+1)*(2*(3*A.light.base))+1)+1 ≤ _
    unfold Setup.rate
    omega
  have h₂ : quoteCost t.stop.C (fibreCost t.stop.k 1) ≤ A.rate := Nat.le_add_left _ _
  have h₃ : 8*t.stop.recipe.coefficient ≤ A.rate :=
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  have hs : (A.rate:ℝ) ≤ rate+1 := by linarith
  exact ⟨le_trans (by exact_mod_cast h₁) hr,le_trans (Nat.cast_le.mpr h₂) hs,
    le_trans (Nat.cast_le.mpr h₃) hs⟩

end Moment
end
end Erdos1183.Tree.Compare.Clock.Setup
