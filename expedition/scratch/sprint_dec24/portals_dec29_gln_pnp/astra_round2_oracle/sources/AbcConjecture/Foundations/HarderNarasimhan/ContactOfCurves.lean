module

public import AbcConjecture.Foundations.HarderNarasimhan.FibersOfCurves
import AbcConjecture.Foundations.HarderNarasimhan.CurveContact.Limit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace CurveFiltration
variable (ξ η : CurveFiltration Λ M) (s : OnePoint K) (z z' : M.F)
theorem con_cst : con s z (cst Λ z') = ip z z' := by
  rw [con, cst, Fil.choquet_mapVal, coneInner_comm, Fil.inner_eq_choquet₂]
  exact congrArg (Fil.choquet · z') (funext fun S => Cv.con_cst s z S)
theorem con_zero_left : con s (0 : M.F) ξ = 0 := CurveContact.con_zero_left ξ s
theorem con_zero_right : con s z (0 : CurveFiltration Λ M) = 0 := Fil.choquet_zero (CurveContact.con_bot s z)
theorem con_smul (a : ℝ≥0) : con s z (a • ξ) = a * con s z ξ := CurveContact.con_smul s z a ξ
theorem integratedDegree_smul (a : ℝ≥0) : IntegratedDegree (a • ξ) = a * ξ.IntegratedDegree :=
  Fil.lintegral_step_smul (Cv.cst_bot (Λ := Λ) (M := M) ▸ Cv.degree_const₃ ⊥) (Cv.cst_top (Λ := Λ) (M := M) ▸ Cv.degree_const₃ ⊤) a ξ
theorem con_lip_right : con s z ξ - con s z η ≤ nrm z * dist ξ η := CurveContact.con_lip_right ξ η s z
theorem con_box : con s z ξ + ip (cst Λ z') ξ ≤ con s (z ⊞₂ z') ξ :=
  CurveContact.le_of_curve (F := fun ξ => con s z ξ + ip (cst Λ z') ξ) (by unfold ip nrm; fun_prop) (by fun_prop)
    (fun f c => CurveContact.fin_box c f s z z') ξ
theorem con_le_fib : con s z ξ ≤ ip z (ξ.fib s) :=
  CurveContact.le_of_curve (by fun_prop) (continuous_coneInner.comp (continuous_const.prodMk (CurveContact.continuous_fib s)))
    (fun f c => CurveContact.fin_le_fib c f s z) ξ
theorem con_quad : (con s z ξ - con s z' ξ) - (con s z η - con s z' η) ≤ dist z z' * dist ξ η :=
  CurveContact.le_of_curves (F := fun ξ η => (con s z ξ - con s z' ξ) - (con s z η - con s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop) (fun f c c' => CurveContact.fin_quad c c' f s z z') ξ η
theorem con_lip : con s z ξ - con s z' ξ ≤ dist z z' * nrm ξ := by
  simpa only [con_zero_right, sub_zero, nrm] using con_quad ξ 0 s z z'
theorem con_concave : GConcave fun z => con s z ξ := fun z z' t ht =>
  CurveContact.le_of_curve (F := fun ξ => (1 - t) * con s z ξ + t * con s z' ξ) (by fun_prop) (by fun_prop)
    (fun f c => CurveContact.fin_concave c f s z z' t ht) ξ
theorem con_ray_err : ip ξ η - √(dist z z' ^ 2 + nrm ξ ^ 2 - 2 * (con s z' ξ - con s z ξ)) * nrm η ≤
    con s z' η - con s z η :=
  CurveContact.le_of_curves
    (F := fun ξ η => ip ξ η - √(dist z z' ^ 2 + nrm ξ ^ 2 - 2 * (con s z' ξ - con s z ξ)) * nrm η)
    (G := fun _ η => con s z' η - con s z η) (by unfold ip nrm; fun_prop) (by fun_prop)
    (fun f c c' => CurveContact.fin_ray c c' f s z z') ξ η
theorem con_ray (h : dist z z' * nrm ξ ≤ con s z' ξ - con s z ξ) :
    dist z z' * ip ξ η ≤ nrm ξ * (con s z' η - con s z η) := by
  rcases (nrm_nonneg ξ).eq_or_lt with h₀ | pos
  · rw [← h₀, nrm_eq_zero.1 h₀.symm, coneInner_zero_left, mul_zero, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, dist z z' = a * nrm ξ :=
    ⟨⟨dist z z' / nrm ξ, div_nonneg dist_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  have err := con_ray_err (a • ξ) η s z z'
  rw [con_smul, con_smul, nrm_smul, coneInner_smul_left, ← ha, Real.sqrt_eq_zero_of_nonpos, zero_mul, sub_zero] at err
  · rw [ha, mul_comm (a : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left err pos.le
  · have := mul_le_mul_of_nonneg_left h a.coe_nonneg
    rw [mul_left_comm, ← ha] at this
    linarith
section
variable {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
  (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)
theorem hom_fib : (ξ.hom φ hφ).fib s = FiniteLengthSystem.mapFiltration₂ φ hφ (ξ.fib s) := rfl
theorem con_hom : con s (FiniteLengthSystem.mapFiltration₂ φ hφ z) (ξ.hom φ hφ) = con s z ξ := by
  rw [con, hom, Fil.choquet_mapVal, funext (Cv.con_hom φ hφ s z), con]
end
theorem mobius_fib [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.filtrationMobius γ).fib s = ξ.fib (γ • s) := rfl
theorem mobius_spec [DecidableEq K] (γ : GL (Fin 2) K) : ip (ξ.filtrationMobius γ) (η.filtrationMobius γ) = ip ξ η ∧ (ξ.filtrationMobius γ).IntegratedDegree = ξ.IntegratedDegree ∧
    con s z (ξ.filtrationMobius γ) = con (γ • s) z ξ :=
  ⟨Fil.product_mapVal _ _ _ (Cv.mobiusOrderIso γ).map_inf ξ η, lintegral_congr fun a => Cv.degree_mobius γ (ξ.step a),
    (Fil.choquet_mapVal ..).trans (congrArg (Fil.choquet · ξ) (funext (Cv.con_mobius γ s z)))⟩
theorem frob_fib : ξ.frob.fib s = ξ.fib (Λ.up 1 s) := rfl
theorem frob_spec : ip ξ.frob η.frob = ip ξ η ∧ ξ.frob.IntegratedDegree = Λ.q * ξ.IntegratedDegree ∧
    con s ((Λ.q : ℝ≥0) • z) ξ.frob = Λ.q * con (Λ.up 1 s) z ξ :=
  ⟨Fil.product_mapVal _ _ _ (Cv.frob (Λ := Λ) (M := M)).map_inf ξ η,
    (lintegral_congr fun a => Cv.degree_frobenius (ξ.step a)).trans (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)),
    (Fil.choquet_mapVal ..).trans ((congrArg (Fil.choquet · ξ) (funext (Cv.con_frob s z))).trans
      (Fil.choquet_const_mul ..))⟩
theorem inner_le_inner_degeneration {N : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M N) :
    ip ξ η ≤ ip (ξ.degen d) (η.degen d) ∧ nrm (ξ.degen d) = nrm ξ := Fil.inner_le_mapVal _ _ _ ξ η
end CurveFiltration
end HarderNarasimhan
end AbcFoundations
