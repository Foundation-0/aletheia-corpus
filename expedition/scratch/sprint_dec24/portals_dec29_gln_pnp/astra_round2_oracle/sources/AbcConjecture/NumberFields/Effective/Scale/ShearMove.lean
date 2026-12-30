import AbcConjecture.NumberFields.Effective.Scale.SimultaneousShears

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

theorem configuration_simultaneous_shear (hShr : ConfigurationShear) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
    (top bot : B → σ) (c : B → ℤ) (Z : σ → IVar) (z : σ → ℝ) (π ε : ℝ) (hs : Sep top bot) (hZ : IsConfiguration₂ Z z π)
    (hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε) :
    IsConfiguration₂ (app (shA top bot c) Z) z (π + Fintype.card B * ε) := by
  classical
  have key : ∀ s : Finset B,
      IsConfiguration₂ (app (shA top bot fun β => if β ∈ s then c β else 0) Z) z (π + ∑ _β ∈ s, ε) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [app_simultaneousShear_of_forall_eq_zero top bot _ Z fun β => by simp, Finset.sum_empty, add_zero]
      exact hZ
    · intro b s hb ih
      rw [app_simultaneousShear_insert top bot hs c Z hb, Finset.sum_insert hb]
      have h := hShr _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by linarith [hc b])⟩
  simpa [ite_mem_univ_coeff_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using key Finset.univ

theorem shearMoveOf : ShearMoveOf := by
  intro kits A d n K hK σ _ _ B _ top bot c Z z hs hcard hZ hsmall
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hShr, hMv⟩ := kits.var
  have he : 0 < Real.exp (-K.zX) := Real.exp_pos _
  have hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ 2 * Real.exp (-K.zX) := by
    intro β
    have e1 : Real.exp (z (bot β) - z (top β)) = Real.exp (z (bot β) + K.zX) * Real.exp (-K.zX - z (top β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (z (top β)) * Real.exp (-K.zX - z (top β)) = Real.exp (-K.zX) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.zX) * Real.exp (-K.zX - z (top β))) := by rw [e1]; ring
      _ ≤ 2 * (Real.exp (z (top β)) * Real.exp (-K.zX - z (top β))) := by gcongr; exact hsmall β
      _ = 2 * Real.exp (-K.zX) := by rw [e2]
  obtain ⟨g, hg⟩ := hMv Z _ z 0 _ hZ (configuration_simultaneous_shear hShr top bot c Z z 0 _ hs hZ hc)
  refine ⟨g, ?_⟩
  unfold Off at hg ⊢
  refine hg.trans ?_
  have hB : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hcard
  have h100 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.mul_pow_le (by norm_num)
  rw [pow_one] at h100
  have hp := hK.prob.2.1
  have hQ := hK.Q_pos
  have h1 : (Fintype.card B : ℝ) * (2 * Real.exp (-K.zX)) ≤ K.Q * (2 * Real.exp (-K.zX)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h100 he.le]

end AbcNumberFields.E.Scale
