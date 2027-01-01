import Erdos1183.WorldRetoss

/-! A lower bound on the total conditional risk controls the event
of avoiding all failures at distinct sites. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}

variable [DecidableEq ι] [Fintype ι]

theorem escape {E : Set (ι → Bool)} {Z : ℕ → Finset ι} {F : ℕ → Set (ι → Bool)}
    {D : ℕ → ℝ} (hs : Separate H Z)
    (hr : ∀ x ∈ H, Reads (κ := fun _ : ι => Bool) (Z x) (fun y => y ∈ F x))
    (hp : ∀ x ∈ H, D x / 2 ≤ b.law.P (F x))
    (he : ∀ y ∈ E, c ≤ ∑ x ∈ H, D x)
    (hm : ∀ y ∈ E, ∀ x ∈ H, y ∉ F x) :
    b.law.P E ≤ Real.exp (-(c/2)) := by
  rcases E.eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h,empty_mass]
    exact (Real.exp_pos _).le
  let C := fun x => Set.univ \ F x
  have hC : ∀ x ∈ H, Reads (κ := fun _ : ι => Bool) (Z x) (ind (C x)) := by
    intro x hx
    apply readInd
    intro f g hh
    simp only [C,Set.mem_sdiff,Set.mem_univ, true_and,hr x hx f g hh]
  refine (b.law.P_mono (B := {y | ∀ x ∈ H, y ∈ C x})
    (fun y h x hx => ⟨trivial,hm y h _ hx⟩)).trans ?_
  rw [Law.P,← show (fun y => ∏ x ∈ H, ind (C x) y) = _ from funext (ind_all H C),
    Bank.law,factors _ (f := fun x => ind (C x)) hC hs]
  change (∏ x ∈ H, b.law.P (C x)) ≤ _
  refine le_trans (b := ∏ x ∈ H, Real.exp (-(D x/2))) ?_ ?_
  · apply prod_le_prod₀ (fun _ _ => b.law.P_nn _)
    intro x hx
    have hh := b.law.P_split Set.univ (F x)
    rw [Set.univ_inter,P_univ] at hh
    unfold C
    linarith only [hh,hp x hx,Real.add_one_le_exp (-(D x/2))]
  rw [← Real.exp_sum,sum_neg_distrib,← sum_div]
  exact Real.exp_le_exp.mpr (by linarith only [he y hy])
end Barrier
end World
end
end Erdos1183
