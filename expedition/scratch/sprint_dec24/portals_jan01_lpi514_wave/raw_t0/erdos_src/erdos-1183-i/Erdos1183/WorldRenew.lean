import Erdos1183.WorldAssess

/-! The opening pass preserves every reference comparison whose old
groups use frozen observations. Pay one charge per observed component
and a single survival denominator per nonempty query. -/
namespace Erdos1183.World.Lid.Setup
open Finset Law Growth Growth.Time Word Near Near.Schedule Near.Remote Near.Remote.Plane
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {i j k l m n u A B D J x y : ℕ}
    {G Ω Ξ Y ι : Type*} [Fintype G] [DecidableEq G] (v : Setup P S L J n G)
variable [Fintype Ω] {R : Ω → Record} {μ ν : Law Ω} {k : v.First Ω}
namespace Division
variable {v} (d : v.Division k R μ A B)
    {a b : Ω} {c : ℝ} {ρ : Law (Ω × v.Draws)}

theorem renew (hb : B ≤ J) (h : v.Passed k R μ ρ) (ha : P.Against S A B R μ ν c) :
    P.Against S A B (v.next R) ρ (ν.step d.target) (c + openFee B J) := by
  apply against_nonempty
  intro T ht hn
  let W := wanted P J ht
  let m := W.card * (Fintype.card G+1)
  have h₁ : m ≤ T.card * (J+1) := by
    have hi := v.ready.high
    have hj : lg J+1 ≤ J := (Nat.lt_two_pow_self (n := lg J)).trans_le
      (lg_lo (by omega))
    exact Nat.mul_le_mul (wanted_size _ _ ht) (Nat.succ_le_succ (v.groups.count.trans hj))
  have hh := v.ready.ordinary.tiny
  have hp : 0 < 1 - Levy.charge J := by linarith only [hh]
  refine Dominates.bound ?_ (openFee_paid (B := B) (c := c) hh (card_pos.mpr hn) h₁)
  refine Stage.Result.upper (v := m) h hp (Real.exp_pos _).le
    ((ha _ ht).shrink (Set.subset_univ _)) ?_ ?_ (d.stable ht hb)
  · intro a _
    exact ⟨v.plane.watch W,v.plane.watch_size W,(v.observe_draws (A := A) hb ht (R a)).read⟩
  intro a ha'
  exact d.compare ht hb ha'.1

end Division
end
end Erdos1183.World.Lid.Setup
