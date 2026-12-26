/- Reading edition
Combines the saturation fact of the input with several local hypotheses on sets, maps and
functions to establish a conditional final local bound.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem final_local_bound_assembly : CongruenceLiftStep := by
  intro T hb hI _ h1 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE A hA φ hφ ha g hg'
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hBoundAtM := hb L Ω F t₀ hB X b S M hM.pre
  choose! a a1 a2 using ha
  choose! d d1 d2 using h1 L Ω F t₀ hB hg X b S M hM hS 30 (by norm_num) E hE
  choose ρ r1 u u1 v v1 r2 using fun β => (T.loc.split L Ω F t₀ hB X b S M hM.pre β).2 _ (((hBoundAtM 30).1 g).mp hg' β)
  have a3 : ∀ β ∈ E, a β ∈ gaussSupNormUnitBall X b.1 2 := fun β h => (hBoundAtM 2).2.2.1 (integralSpan_mono_of_subset (fun _ h => subset_integralSpan (hA h)) (a1 β h))
  have m1 : ∑ β ∈ E, ρ β • (a β * d β) ∈ linearCombinations (valuationReal b.1) (setProduct A (gaussSupNormUnitBall X b.1 30)) := sum_mem_integral_span _ _ fun β h =>
    smul_mem_integral_span (r1 β) (map_mem_integral_span (.mulRight Ω (d β)) (fun a h' => subset_integralSpan (by exact ⟨a, h', _, d1 β h, rfl⟩)) (a1 β h))
  refine ⟨φ * g - ∑ β ∈ E, ρ β • (a β * d β), (hBoundAtM 32).2.2.1 ?_, fun β hβ => ?_, by simpa using m1⟩
  · rw [sub_eq_add_neg, ← neg_one_smul Ω (_ : F)]
    refine add_mem_integral_span (subset_integralSpan ((hBoundAtM 2).2.2.2 30 ⟨φ, hφ, g, hg', rfl⟩)) (smul_mem_integral_span (by simp) (integralSpan_mono_of_subset ?_ m1))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact subset_integralSpan ((hBoundAtM 2).2.2.2 30 ⟨x, hA hx, y, hy, rfl⟩)
  obtain ⟨-, hZero, hAdd, hJSurjective, -, hCubic, -⟩ := hI L Ω F t₀ hB X b S M hM.pre β
  have hSum := Finset.sum_induction _ (inBranchIdeal M β) hAdd hZero fun γ (h : γ ∈ E) =>
    hJSurjective _ (hCubic (-ρ γ) (by simpa using r1 γ) _ (((hBoundAtM 2).1 _).mp (a3 γ h) β)) _ (d2 γ h β hβ)
  convert hAdd _ _ (hAdd _ _ (hJSurjective _ (((hBoundAtM 30).1 g).mp hg' β) _ (a2 β hβ))
    (hJSurjective _ (((hBoundAtM 2).1 _).mp (a3 β hβ) β) _ ⟨_, u1 β, _, v1 β, rfl⟩)) hSum using 1
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hβ, sub_mul,
    Finset.sum_mul, map_neg, neg_mul, Finset.sum_neg_distrib, Algebra.smul_def]
  rw [Finset.sum_congr rfl fun γ _ => show algebraMap Ω F (ρ γ) * (a γ * d γ) * M.gen X β ^ 32 =
    algebraMap Ω F (ρ γ) * (a γ * M.gen X β ^ 2) * (d γ * M.gen X β ^ 30) by ring]
  linear_combination a β * M.gen X β ^ 2 * r2 β

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
