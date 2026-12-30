import AbcConjecture.NumberFields.Effective.Fiber.StatementImplications
import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Fiber.FiberCurveBound.NrmFib
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Fiber

theorem norm_center_fibre_sq₂ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (t : ℤ × ℤ) (ht : F.E.Off (qq t)) :
    nrm (F.fib t).ctr ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.RR), FiniteLengthSystem.lg (F.E.Gam (e + 1)) -
        (2 * F.E.RR + 1) * ∑ v, (F.E.z v).mean - F.E.RR * (F.E.RR + 1) * A.M.mass -
        (∑ v, (F.E.z v).mean) ^ 2 := by
  have a := HarderNarasimhan.Data.sum_length_sections F.E.toData ht.1
  have b := HarderNarasimhan.Data.mean_fib F.E.toData ht.1
  rw [HarderNarasimhan.Data.hnCurve_fiber_of_off F.E.toData ht] at a b
  have hm : mass (A.M.Sub Unit) = 1 := A.mass
  rw [Fil.norm_centered_sq hm, Datum.fib]
  rw [b]
  linarith

theorem nrmFibEq (hOff : OffNodesOfAdmissible) : NrmFibEq := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ nrm (F.fib s).ctr := dist_nonneg
  have n2 : 0 ≤ nrm (F.fib s').ctr := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq n2, norm_center_fibre_sq₂ F s (hOff F s hs), norm_center_fibre_sq₂ F s' (hOff F s' hs')]

theorem nrmFibEq_of : NrmFibEq_of := fun _ _ _ hOff => nrmFibEq hOff

end AbcNumberFields.E.Fiber.FiberCurveBound.NrmFib
