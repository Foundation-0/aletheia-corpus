import PCurvature.Monodromy.VersalFamily.InverseFunctionTheorem
import PCurvature.Monodromy.Periods.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace PCurvatureTheory.Monodromy.Versal
open Polynomial Matrix
variable {F T r τ : Type} [Field F] [Fintype r] [DecidableEq r] [Fintype τ] [DecidableEq τ] [NormedCommRing T] [NormedAlgebra ℂ T]
  {P : Finset ℂ} {k : ℕ} (J : Free ℂ T τ k) (ι : F →+* ℂ) (S : Sys F r) (B : τ → Matrix r r F[X])

theorem frames_raise {M : Cochain P _} {Y} (h : (S.map ι).Frames M Y) (m) : ((raise S m).map ι).Frames M Y := by
  have ne z (hz : z ∉ P) : S.q.eval₂ ι z ≠ 0 := by simpa [Sys.map, eval_map] using h.regular z hz
  refine { h with regular z hz := ?_, deriv i z hz a b := (h.deriv i z hz a b).congr_deriv ?_ }
  · simp [raise, Sys.scale, Sys.map, eval_map, ne z hz]
  have := ne z fun h => by simpa using hz ⟨z, h⟩
  simp [raise, Sys.scale, Sys.map, eval_map, mul_apply, mul_assoc, ← Finset.mul_sum, this]

noncomputable def Free.sys : Sys T r := (Zero.family S B).map (J.μ.toRingHom.comp (MvPolynomial.map ι))

section
omit [Fintype r] [DecidableEq r]

theorem Free.sys_q : (J.sys ι S B).q = (S.map ι).q.map (algebraMap ℂ T) := by
  ext; simp [sys, Zero.family, Sys.map]

theorem Free.sys_A (a b) :
    (J.sys ι S B).A a b = ((S.map ι).A a b).map (algebraMap ℂ T) + ∑ t, J.μ (.X t) • ((B t a b).map ι).map (algebraMap ℂ T) := by
  ext; simp [sys, Zero.family, Sys.map, Matrix.sum_apply]

theorem Free.sys_map : (J.sys ι S B).map (J.ρ : T →+* ℂ) = S.map ι := by
  refine (Sys.mk.injEq ..).mpr ⟨?_, ?_⟩ <;> ext <;> simp [sys_q, sys_A, J.zero, Sys.map]

end

theorem Free.hasPeriods [FiniteDimensional ℂ T] {M : Cochain P _} {Y} {Y₀ : Chart P → ℂ → Matrix r r ℂ} (h : (J.sys ι S B).Frames M Y)
    (hY : ∀ i : Chart P, ∀ z ∈ i.set, Y₀ i z = (Y i z).map J.ρ) (t : τ) :
    HasPeriods (S.map ι) (fun i j => (M i j).map J.ρ) Y₀ ((B t).map (Polynomial.map ι)) fun i j => (M i j).map (J.d t) := by
  refine ⟨fun i z => (Y i z).map (J.d t), fun i z hz a b => ?_, fun i j z hi hj => ?_⟩
  · refine ((J.d t).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (h.deriv i z hz a b)).congr_deriv ?_
    have inv (c : ℂ) : Ring.inverse (algebraMap ℂ T c) = algebraMap ℂ T c⁻¹ := by
      obtain rfl | h := eq_or_ne c 0
      exacts [by simp, Ring.inverse_unit ((Units.mk0 c h).map (algebraMap ℂ T).toMonoidHom)]
    simp only [hY i z hz, Matrix.add_apply, mul_apply, map_apply, sys_q, sys_A, eval_add, eval_finsetSum, eval_smul, eval_map_apply, inv]
    simp [J.der t _ _, (J.der t).const, J.zero, J.dual, Finset.sum_add_distrib, add_comm]
  ext a b
  have : Y i z a b = ∑ c, M i j b c * Y j z a c := congrFun (h.glued a hi hj) b
  simp [this, hY j z hj, mul_apply, J.der t _ _, Finset.sum_add_distrib, add_comm, mul_comm]

end PCurvatureTheory.Monodromy.Versal
