import AbcConjecture.NumberFields.Effective.Scale.SimultaneousShears

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep

theorem isRep_app_simultaneousShear_iff (hShr : RepresentativeShear) {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ) (Z : σ → IVar) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e p m : ℝ) (hs : Sep top bot)
    (hlev : ∀ β, c β = 0 ∨ ∀ l, lev (fun j => a (top β, j)) l ≤ lev (fun j => a (bot β, j)) l) :
    IsRep S (app (shA top bot c) Z) a y e p m ↔ IsRep S Z a y e p m := by
  classical
  have key : ∀ s : Finset B,
      IsRep S (app (shA top bot fun β => if β ∈ s then c β else 0) Z) a y e p m ↔ IsRep S Z a y e p m := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [app_simultaneousShear_of_forall_eq_zero top bot _ Z fun β => by simp]
    · intro b s hb ih
      rw [app_simultaneousShear_insert top bot hs c Z hb, ← ih]
      rcases hlev b with h0 | hl
      · rw [h0, variableShear_one_zero_eq_self]
      · have h := hShr S (app (shA top bot fun β => if β ∈ s then c β else 0) Z) a y e p m (top b) (bot b) 1 (c b) 0
          (hs.2 b b) one_ne_zero (by simp) hl
        exact ⟨fun h' => by simpa using h.2 h', fun h' => by simpa using h.1 h'⟩
  simpa [ite_mem_univ_coeff_eq] using key Finset.univ

theorem rpShearOf : ShearInvarianceReduction := by
  intro kits A d n K σ _ _ B _ top bot c Z a y e i m hs hlev
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hShr, -⟩ := kits.rep
  exact and_congr_right' (isRep_app_simultaneousShear_iff hShr K.S top bot c Z a y e _ _ hs hlev)

end AbcNumberFields.E.Scale
