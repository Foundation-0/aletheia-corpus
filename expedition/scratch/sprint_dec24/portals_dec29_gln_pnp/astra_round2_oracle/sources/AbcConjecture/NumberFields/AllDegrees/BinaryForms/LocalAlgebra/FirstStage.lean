import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.StagesStatement
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStage

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Form
open AbcNumberFields.BinaryForm (formClassO aExp betaExp degBound leadExp leadPow sizeBound stageSize)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (oneCap)
open AbcNumberFields.BinaryForm.AlgebraAtPrime.FirstStageOf (mem_dLe_of_le mem_mul_of_le dLe_mono bar_X_mem_dLe mem_null_succ size_facts)

private theorem stageSize_zero (q r s l m κ : ℕ) (τ : Letter r → ℝ) :
    stageSize 1 q r s l m κ (τ ∘ letterEmb r) 0 =
      (aExp q s l m + degBound s l m) * pointWeight q r τ - betaExp r s l m * τ Letter.beta := by
  simp only [stageSize, AbcNumberFields.BinaryForm.pointWeight, pointWeight, Function.comp_apply, Nat.cast_one, one_mul]
  rfl

theorem firstStage : FirstStage := by
  intro hIso hBeta hPsi hBar hOne q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ hh hδ hbar τ hτ
  obtain ⟨-, hS2, -⟩ := size_facts (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, Pt, A, h1, h2⟩ := hOne hIso hBeta hPsi hBar q s l m κ r k hq hr hl hk p (JetTheory.Kb p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ hbar
  have hc : 16 * oneCap q r s l m κ ≤ sizeBound 1 q r s l m κ := by unfold oneCap; omega
  have hck : (4 * oneCap q r s l m κ : ℝ) ≤ k := by exact_mod_cast (show 4 * oneCap q r s l m κ ≤ k by omega)
  have hN : (2 * oneCap q r s l m κ : ℝ) + betaExp r s l m + κ ≤ ((sizeBound 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * oneCap q r s l m κ + betaExp r s l m + κ ≤ sizeBound 1 q r s l m κ / 2 by omega)
  have hPt : ∀ j, Pt j ∈ formStages p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, hτd, hlead⟩ := h2 j
    refine mem_null_succ (j := 0) (γ := stageSize 1 q r s l m κ (τ ∘ letterEmb r))
      (mem_dLe_of_le hd (by linarith)) ?_ fun _ => mem_mul_of_le le_sup_left (dLe_mono hck) hlead
    rw [stageSize_zero]
    exact hτd τ hτ
  have hy : bar p (depOne r m) (JetTheory.Kb p) (X Letter.numer ^ aExp q s l m *
        aeval ![X Letter.numer, X Letter.denom] h) =
      barVar p (JetTheory.Kb p) r m Letter.numer ^ aExp q s l m *
        bar p (depOne r m) (JetTheory.Kb p) (aeval ![X Letter.numer, X Letter.denom] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, barVar p (JetTheory.Kb p) r m Letter.beta ^ betaExp r s l m * Pt j * A j)]
  refine add_mem (mem_mul_of_le le_sup_right (dLe_mono (by linarith)) h1) (Submodule.sum_mem _ fun j _ => ?_)
  rw [show barVar p (JetTheory.Kb p) r m Letter.beta ^ betaExp r s l m * Pt j * A j =
    Pt j * (barVar p (JetTheory.Kb p) r m Letter.beta ^ betaExp r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (hPt j))
    (mem_dLe_of_le (dLe_mul (dLe_pow (bar_X_mem_dLe m Letter.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
