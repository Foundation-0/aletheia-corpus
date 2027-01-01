import Erdos1183.Proportional
import Erdos1183.Bowl
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Short quadratic lifts on a common ordered parameter set. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


variable {x y h : α → ℤ}

def Bend (s : Finset α) (h x : α → ℤ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≤ b → b ≤ c →
    (h c - h a) * x b ≤ (h c - h b) * x a + (h b - h a) * x c

theorem Bend.bowl (hx : Bend s h x) (hh : StrictMonoOn h (s : Set α)) : Bowl s x := by
  intro a ha b hb c hc hab hbc
  rcases (hab.trans hbc).eq_or_lt with e|he
  · have he' := le_antisymm hab (e.symm ▸ hbc : b ≤ a)
    rw [← he']; exact le_max_left _ _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hh ha hc he))
  have hl := mul_le_mul_of_nonneg_left (le_max_left (x a) (x c))
    (sub_nonneg.mpr (hh.monotoneOn hb hc hbc))
  have hr := mul_le_mul_of_nonneg_left (le_max_right (x a) (x c))
    (sub_nonneg.mpr (hh.monotoneOn ha hb hab))
  linarith only [hl,hr,hx a ha b hb c hc hab hbc]

theorem Bend.add (hx : Bend s h x) (hy : Bend s h y) :
    Bend s h (fun i => x i + y i) := by
  intro a ha b hb c hc hab hbc
  dsimp only
  linarith only [hx a ha b hb c hc hab hbc,hy a ha b hb c hc hab hbc]

theorem Bend.translate (hx : Bend s h x) (d : ℤ) :
    Bend s h (fun i => d + x i) := by
  intro a ha b hb c hc hab hbc
  dsimp only
  linarith only [hx a ha b hb c hc hab hbc]

theorem Bend.scale (hx : Bend s h x) {d : ℤ} (hd : 0 ≤ d) :
    Bend s h (fun i => d*x i) := by
  intro a ha b hb c hc hab hbc
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (hx a ha b hb c hc hab hbc) hd]

theorem Bend.sum {ι : Type*} (t : Finset ι) (f : ι → α → ℤ)
    (hf : ∀ i ∈ t, Bend s h (f i)) : Bend s h (fun j => ∑ i ∈ t, f i j) := by
  intro a ha b hb c hc hab hbc
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => hf i hi a ha b hb c hc hab hbc

theorem OnLine.linear (hx : OnLine s h x) (a : α) (ha : a ∈ s)
    (b : α) (hb : b ∈ s) (c : α) (hc : c ∈ s) :
    (h c - h a) * x b = (h c - h b) * x a + (h b - h a) * x c := by
  linarith only [hx a ha b hb,hx b hb c hc,hx c hc a ha]

theorem OnLine.bend (hx : OnLine s h x) : Bend s h x :=
  fun a ha b hb c hc _ _ => (hx.linear a ha b hb c hc).le

theorem OnLine.square (hx : OnLine s h x) (hh : MonotoneOn h (s : Set α)) :
    Bend s h (fun i => x i ^ 2) := by
  intro a ha b hb c hc hab hbc
  have hl := mul_nonneg (sub_nonneg.mpr (hh hb hc hbc)) (sq_nonneg (x a - x b))
  have hr := mul_nonneg (sub_nonneg.mpr (hh ha hb hab)) (sq_nonneg (x c - x b))
  have he := congrArg (· * x b) (hx.linear a ha b hb c hc)
  dsimp only
  linarith only [he,hl,hr]

end
end Erdos1183.Row
