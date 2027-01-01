import Erdos1183.CleanZLevy
import Erdos1183.CleanZTrack
import Erdos1183.CleanZTail

/-!
A single physical cover per key suffices for all earlier lists.
Each track allows varying actual cap lengths and uses the ordinary
thresholds at gate J.
-/
namespace Erdos1183.Near.Opening.Grid
open Finset Law Schedule Schedule.Levy Erdos1183.Growth.Time
open scoped Classical
noncomputable section

variable {Ω W M ι τ δ B : Type*} {κ : ι → Type*} {J : ℕ}
  [∀ i, Fintype (κ i)] [DecidableEq M] [DecidableEq W]
  {v : Grid Ω τ W M ι κ J} {k : W} {h : List τ}

structure Book (v : Grid Ω τ W M ι κ J) (k : W) (δ B : Type*) where
  classes : Finset δ
  candidates : δ → Finset τ
  cover : ∀ j, v.active k j → ∃ a ∈ classes, j ∈ candidates a
  bound : classes.card ≤ 2^((J+1)^6)
  track : ∀ a ∈ classes, candidates a = ∅ ∨
    ∃ i, J ≤ i ∧ Nonempty (v.Track k (candidates a) (moment J) i B)

variable [Fintype τ]

theorem Book.sum (d : v.Book k δ B) (a : Ready J) (hq : h.length < moment J) :
    ∑ j, v.price k h j ≤ Real.exp (-gain J) := by
  have hh : ∑ j, (v.ordinary k h j).upper ≤ Real.exp (-0) := by
    refine Paid.uniform (A := d.classes) (T := d.candidates) (v := (((J+1)^6:ℕ):ℝ)) ?_ ?_ ?_
    · intro j
      by_cases ha : v.active k j
      · exact Or.inr (d.cover j ha)
      exact Or.inl (ordinary_zero ha)
    · exact (show (d.classes.card:ℝ) ≤ 2^((J+1)^6) by exact_mod_cast d.bound).trans (two _)
    intro x hx
    rcases d.track x hx with he|⟨i,hi,⟨t⟩⟩
    · simp [Paid,he,(Real.exp_pos _).le]
    exact (t.paid hq).trans (Real.exp_le_exp.mpr (by linarith only [a.slack i hi]))
  simp only [neg_zero,Real.exp_zero] at hh
  refine (sum_le_sum (fun j _ => reduced (v := v) (k := k) (h := h) a.high j)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hh

variable {β Ξ Y A : Type*}
    [Fintype Ω] [Fintype Ξ] [Fintype Y] [Fintype A] [DecidableEq A]
    {μ : Law Ω}

theorem Book.check (d : v.Book k δ B) (a : Ready J)
    (report : ∀ h : List τ, h.length = moment J → v.present k h →
      Nonempty (v.Report μ h (seed J) β Ξ Y A)) :
    v.Check μ k (moment J) (seed J) (threshold J) (gain J) (prune J) β Ξ Y A :=
  ⟨Real.exp_pos _,a.funding,fun _ => d.sum a,report⟩

end
end Erdos1183.Near.Opening.Grid
