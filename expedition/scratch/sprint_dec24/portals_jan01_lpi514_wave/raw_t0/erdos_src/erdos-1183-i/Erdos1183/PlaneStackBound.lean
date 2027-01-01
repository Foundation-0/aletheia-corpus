import Erdos1183.PlanePeel

/-! Component independence gives a thinned avoidance comparison
through a prescribed finite family of old records. -/
namespace Erdos1183.Near.Remote
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n A : ℕ}
    [Fintype W] [DecidableEq W] {μ : Law (W → Bool)}

variable {Z : Type*} [DecidableEq Z] {z : Z} {T : Finset Z}
  {N : W → Finset Z} {q : W → ℝ} {R : ℝ} {I : Finset W}

namespace StackCost

variable [Fintype Z] (π : Z → Law (W → Bool))
    (hr : R ∈ Set.Icc (0:ℝ) 1) (ha : ∀ z U, (π z).P (allNo U) ≤ (1-R)^U.card)
include hr ha

theorem portion (N : W → Finset Z) (T : Finset Z) (hq : ∀ w ∈ I, q w ∈ Set.Icc (0:ℝ) 1) :
    (product π).E (bill N I T q) ≤ ∏ w ∈ I, (1 - q w * ∏ z ∈ T, if z ∈ N w then R else 1) := by
  induction T using Finset.induction_on generalizing q with
  | empty =>
    have he : bill N I ∅ q = (fun _ => ∏ w ∈ I, (1 - q w)) := by
      funext y
      apply prod_congr rfl
      intro w _
      simp [ind,cut,live]
    rw [he,E_const]
    simp
  | @insert z T hz ih =>
    have he := E_replace π z (π z) (bill N I (insert z T) q)
    rw [Function.update_eq_self] at he
    rw [he]
    refine ((product π).E_mono (fun y => peel (N := N) hz hq (ha z) y)).trans ?_
    refine (ih (next_bound (z := z) (N := N) hr hq)).trans_eq ?_
    apply prod_congr rfl
    intro w _
    by_cases hw : z ∈ N w <;> simp [next,prod_insert hz,hw,mul_assoc]

theorem full (N : W → Finset Z) (hq : ∀ w ∈ I, q w ∈ Set.Icc (0:ℝ) 1) :
    (product π).E (fun y => ∏ w ∈ I,
      (1 - q w * ind {y : Z → W → Bool | ∀ z ∈ N w, y z w = true} y)) ≤
      ∏ w ∈ I, (1 - q w * R^(N w).card) := by
  have he := portion π hr ha N univ hq
  have hh (w : W) : (∏ z : Z, if z ∈ N w then R else 1) = R^(N w).card := by
    rw [← prod_filter,show univ.filter (fun z => z ∈ N w) = N w by ext; simp,prod_const]
  have hl (w) : live N univ w = {y : Z → W → Bool | ∀ z ∈ N w, y z w = true} := by
    ext y
    simp [live]
  unfold bill at he
  simpa only [hl,hh] using he

end StackCost
end
end Erdos1183.Near.Remote
