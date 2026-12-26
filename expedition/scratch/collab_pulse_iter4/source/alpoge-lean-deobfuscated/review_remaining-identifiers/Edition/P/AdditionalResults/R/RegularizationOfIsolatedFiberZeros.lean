/- Reading edition
Approximates isolated zeros of a smooth nonnegative function on coordinate fibers by
points where selected partial derivatives take common values and the resulting system is
nonsingular.
-/

import Mathlib
import P.AdditionalResults.P.PfaffianCountingProofFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PfaffianCounting.H

open Filter Topology Finset
open ContinuousLinearMap (proj)

theorem gram_determinant_and_generation_bounds : GramDeterminantAndGenerationBounds := by
  intro ι _ _ g coordSet P δ hgContDiff hCond δ0 h
  have dg : Differentiable ℝ g := (hgContDiff 1).differentiable (by simp)
  have dp : ∀ i, Differentiable ℝ (partialDeriv i g) := fun i =>
    (((hgContDiff 2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by simp)
  obtain ⟨Q, hQ⟩ : ∃ Q : (ι → ℝ) →L[ℝ] ι → ℝ, ∀ ξ i, Q ξ i = if i ∈ coordSet then 0 else ξ i :=
    ⟨.pi fun i => if i ∈ coordSet then 0 else proj i, fun ξ i => by rw [ContinuousLinearMap.pi_apply]; split_ifs <;> rfl⟩
  have hQEqSelf : ∀ ξ, (∀ i ∈ coordSet, ξ i = 0) → Q ξ = ξ := fun ξ a => funext fun i => by rw [hQ]; split_ifs with b; exacts [(a i b).symm, rfl]
  obtain ⟨π, hPiFDeriv, hPiApply⟩ : ∃ π : (ι → ℝ) → (ι → ℝ) → ι → ℝ, (∀ p x, HasFDerivAt (π p) Q x) ∧ ∀ p x i, π p x i = if i ∈ coordSet then p i else x i :=
    ⟨fun p x => Q x + (p - Q p), fun p x => Q.hasFDerivAt.add_const _, fun p x i => by
      simp only [Pi.add_apply, Pi.sub_apply, hQ]; split_ifs <;> simp⟩
  obtain ⟨D, hD⟩ : ∃ D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ, D = fun q => .pi fun i => if i ∈ coordSet then proj i else (fderiv ℝ (partialDeriv i g) q).comp Q :=
    ⟨_, rfl⟩
  have s1 : ∀ᵐ c : ι → ℝ, ∀ p ∈ P, c ∉ (fun x i => if i ∈ coordSet then x i else partialDeriv i g (π p x)) '' {x | (D (π p x)).det = 0} :=
    (eventually_all_finset P).2 fun p _ => MeasureTheory.measure_eq_zero_iff_ae_notMem.1
      (MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (f' := fun x => D (π p x)) (fun x _ => by
        rw [hD]
        refine (hasFDerivAt_pi.2 fun i => ?_).hasFDerivWithinAt
        split_ifs
        exacts [hasFDerivAt_apply i x, (dp i _).hasFDerivAt.comp x (hPiFDeriv p x)]) fun _ a => a)
  have s2 : ∀ᶠ c : ι → ℝ in 𝓝 0, ∀ p ∈ P, ∃ q, dist q p < δ ∧ (∀ i ∈ coordSet, q i = p i) ∧ ∀ i ∉ coordSet, partialDeriv i g q = c i :=
    (eventually_all_finset P).2 fun p hp => by
      obtain ⟨r, hrPos, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((h p hp).2.and (Metric.ball_mem_nhds p δ0))
      have cl : IsClosed {x : ι → ℝ | ∀ i ∈ coordSet, x i = p i} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
      have hContObj : Continuous fun z : (ι → ℝ) × (ι → ℝ) => g z.2 - ∑ i, z.1 i * (z.2 i - p i) := (dg.continuous.comp continuous_snd).sub (by fun_prop)
      refine (((isCompact_sphere p r).inter_right cl).eventually_forall_of_forall_eventually (P := fun c x => 0 < g x - ∑ i, c i * (x i - p i))
        fun x a => hContObj.continuousAt.eventually (lt_mem_nhds ?_)).mono fun c hc => ?_
      · simpa using (hCond x).lt_of_ne' fun e => hrPos.ne (by simpa [(hr (Metric.sphere_subset_closedBall a.1)).1 e a.2] using a.1)
      obtain ⟨q, hqMem, hqMin⟩ := ((isCompact_closedBall p r).inter_right cl).exists_isMinOn ⟨p, Metric.mem_closedBall_self hrPos.le, fun _ _ => rfl⟩
        (f := fun x => g x - ∑ i, c i * (x i - p i)) (hContObj.comp (Continuous.prodMk_right c)).continuousOn
      have hDistLtR : dist q p < r := lt_of_le_of_ne hqMem.1 fun e => (hc q ⟨e, hqMem.2⟩).not_ge
        (le_of_le_of_eq (hqMin ⟨Metric.mem_closedBall_self hrPos.le, fun _ _ => rfl⟩) (by simp [(h p hp).1]))
      have e : π p q = q := funext fun i => by rw [hPiApply]; split_ifs with b; exacts [(hqMem.2 i b).symm, rfl]
      have m : IsLocalMin ((fun x => g x - ∑ i, c i * (x i - p i)) ∘ π p) q := ((hPiFDeriv p q).continuousAt.eventually
        (Metric.closedBall_mem_nhds_of_mem (e.symm ▸ hDistLtR))).mono fun x a => by
          rw [Function.comp_apply, e]; exact hqMin ⟨a, fun i b => by rw [hPiApply, if_pos b]⟩
      refine ⟨q, (hr hqMem.1).2, hqMem.2, fun i b => ?_⟩
      have := DFunLike.congr_fun (m.hasFDerivAt_eq_zero (((dg _).hasFDerivAt.fun_sub (HasFDerivAt.fun_sum fun j _ =>
        ((hasFDerivAt_apply j _).sub_const (p j)).const_mul (c j))).comp q (hPiFDeriv p q))) (Pi.single i 1)
      rw [ContinuousLinearMap.comp_apply, hQEqSelf _ fun j a => Pi.single_eq_of_ne (by rintro rfl; exact b a) _, e] at this
      simpa [partialDeriv, Pi.single_apply, sub_eq_zero] using this
  obtain ⟨c, c1, c2⟩ := ((mem_closure_iff_frequently.1 (MeasureTheory.Measure.dense_of_ae s1 0)).and_eventually s2).exists
  choose! pt p1 p2 hVanish35 using c2
  refine ⟨c, pt, fun p hp => ⟨p1 p hp, hVanish35 p hp, fun ξ a => not_not.1 fun b => ?_⟩⟩
  have e : π p (fun i => if i ∈ coordSet then c i else pt p i) = pt p := funext fun i => by
    rw [hPiApply]; split_ifs with b; exacts [(p2 p hp i b).symm, rfl]
  have z : ∀ i ∈ coordSet, ξ i = 0 := fun i b => by
    have := a i
    simp only [if_pos b] at this
    rwa [(hasFDerivAt_apply i _).fderiv] at this
  refine c1 p hp ⟨fun i => if i ∈ coordSet then c i else pt p i, LinearMap.det_eq_zero_iff_ker_ne_bot.2 ((Submodule.ne_bot_iff _).2
    ⟨ξ, funext fun i => ?_, b⟩), funext fun i => ?_⟩
  · have := a i
    rw [e, hD]
    by_cases d : i ∈ coordSet
    · simpa [d] using z i d
    · simpa [d, hQEqSelf ξ z, fderiv_sub_const] using this
  · simp only [e]; split_ifs with d; exacts [rfl, hVanish35 p hp i d]

end PfaffianCounting.H
