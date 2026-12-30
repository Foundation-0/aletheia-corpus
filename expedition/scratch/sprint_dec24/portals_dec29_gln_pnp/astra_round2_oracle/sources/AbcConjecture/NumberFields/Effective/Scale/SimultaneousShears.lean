import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

variable {B σ : Type} [Fintype B] [DecidableEq σ]

theorem app_simultaneousShear_of_forall_eq_zero (top bot : B → σ) (c : B → ℤ) (Z : σ → IVar) (hc : ∀ β, c β = 0) :
    app (shA top bot c) Z = Z := by
  funext α ω
  simp [app, shA, hc]

theorem variableShear_one_zero_eq_self (Z : σ → IVar) (α γ : σ) : variableShear Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [variableShear]
  · simp [variableShear, Function.update_apply, h]

theorem app_simultaneousShear_bot (top bot : B → σ) (hs : Sep top bot) (c : B → ℤ) (Z : σ → IVar) (β : B) :
    app (shA top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp only [app, shA]
  rw [Finset.sum_eq_zero fun β' _ => if_neg (hs.2 β' β), add_zero]

theorem app_simultaneousShear_insert [DecidableEq B] (top bot : B → σ) (hs : Sep top bot) (c : B → ℤ) (Z : σ → IVar) {b : B}
    {s : Finset B} (hb : b ∉ s) :
    app (shA top bot fun β => if β ∈ insert b s then c β else 0) Z =
      variableShear (app (shA top bot fun β => if β ∈ s then c β else 0) Z) (top b) (bot b) 1 (c b) := by
  funext α ω
  by_cases hα : α = top b
  · subst hα
    simp only [variableShear, Function.update_self]
    rw [app_simultaneousShear_bot top bot hs]
    simp only [app, shA]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ)]
    simp [hb]
  · simp only [variableShear, Function.update_of_ne hα]
    simp only [app, shA]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have hne : β ≠ b := fun h => hα (h ▸ hβ.symm)
      simp [hβ, hne]
    · simp [hβ]

theorem ite_mem_univ_coeff_eq [DecidableEq B] (c : B → ℤ) : (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) = c := by
  funext β
  simp

end AbcNumberFields.E.Scale
