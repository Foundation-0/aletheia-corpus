import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Basic

noncomputable section
namespace PCurvatureTheory.Conjugate.Rational
open Polynomial Filter Topology Bornology

theorem exists_polynomial (n : ℕ) {f : ℂ → ℂ} {c : ℂ} (hf : Differentiable ℂ f) (h : Tendsto (fun t => t ^ n * f t⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    ∃ P : ℂ[X], ∀ z, f z = P.eval z := by
  induction n generalizing f with
  | zero =>
    refine ⟨C c, fun z => hf.apply_eq_of_tendsto_cocompact z ?_⟩
    simpa [Function.comp_def, ← Metric.cobounded_eq_cocompact] using h.comp tendsto_inv₀_cobounded'
  | succ n ih =>
    have h0 : Tendsto (fun t : ℂ => t ^ (n + 1) * f 0) (𝓝[≠] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨P, hP⟩ := ih (f := dslope f 0) (differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)) <| by
      refine (sub_zero c ▸ h.sub h0).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [dslope_of_ne _ (inv_ne_zero ht), slope_def_field, sub_zero, div_inv_eq_mul]
      ring
    refine ⟨X * P + C (f 0), fun z => ?_⟩
    simpa [← hP, sub_eq_iff_eq_add] using (sub_smul_dslope f 0 z).symm

theorem exists_denominator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {Q : ℂ[X]} (hQ : Q ≠ 0)
    (hf : ∀ z, Q.eval z ≠ 0 → DifferentiableAt ℂ f z) (hm : ∀ s, MeromorphicAt f s) (hi : MeromorphicAt (fun t => f t⁻¹) 0) :
    ∃ Δ : ℂ[X], (∀ z, Q.eval z ≠ 0 → Δ.eval z ≠ 0) ∧ ∀ l : E →L[ℂ] ℂ, ∃ P : ℂ[X], ∀ z, l (Δ.eval z • f z) = P.eval z := by
  classical
  choose n hn using hm
  let Δ := ∏ s ∈ Q.roots.toFinset, (X - C s) ^ n s
  have hd : Differentiable ℂ fun z => Δ.eval z • f z := fun z => by
    by_cases hz : Q.eval z = 0
    · obtain ⟨w, hw⟩ : (X - C z) ^ n z ∣ Δ := Finset.dvd_prod_of_mem (fun s => (X - C s) ^ n s) (by simp [hQ, hz])
      simpa [hw, mul_comm _ w, mul_smul] using w.differentiableAt.fun_smul (hn z).differentiableAt
    · exact Δ.differentiableAt.smul (hf z hz)
  have hΔ : MeromorphicAt (fun t : ℂ => Δ.eval t⁻¹) 0 := by
    simp only [eval_eq_sum_range]
    exact .fun_sum fun k _ => (MeromorphicAt.const _ _).mul ((MeromorphicAt.id 0).inv.pow k)
  obtain ⟨m, hm⟩ := hΔ.smul hi
  refine ⟨Δ, fun z hz => ?_, fun l => exists_polynomial m (l.differentiable.comp hd)
    (((l.continuous.continuousAt.comp hm.continuousAt).mono_left nhdsWithin_le_nhds).congr fun t => by simp)⟩
  simp [Δ, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, hz]

end PCurvatureTheory.Conjugate.Rational
