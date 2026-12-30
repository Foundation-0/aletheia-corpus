import PCurvature.ConjugateConnections.HorizontalMaps.Defs
import PCurvature.ConjugateConnections.RationalMaps.LocalMeromorphy
import PCurvature.ConjugateConnections.RationalMaps.PuiseuxTruncation
import PCurvature.ConjugateConnections.RationalMaps.Liouville
import PCurvature.KatzTheorems.RegularityFromGalochkin

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Rational
open scoped Matrix.Norms.Operator

variable {μ : Type} [Fintype μ] [DecidableEq μ] {q q' : ℂ[X]} {A A' : Matrix μ μ ℂ[X]} {S : Sys ℂ μ}

def Rational.Everywhere (q : ℂ[X]) (A : Matrix μ μ ℂ[X]) : Prop :=
  (∀ s, Fuchsian fun t => rate q A (t + s)) ∧ Fuchsian fun t => -(t ^ 2)⁻¹ • rate q A t⁻¹

theorem Rational.of_tame (h : S.Tame) : Everywhere S.q S.A :=
  have hq := S.q_ne_zero
  ⟨fun s => fuchsian_taylor hq (regular_of_puiseux (by simpa) (h.2.1 s)),
    fuchsian_reflect hq S.natDegree_q_lt S.natDegree_A_lt (regular_of_puiseux (by simpa) h.2.2)⟩

theorem Rational.of_galochkin (h : Galochkin q A) : Everywhere q A := by
  obtain ⟨h₁, h₂⟩ := regular_of_galochkin h.1 h.2.1 h.2.2
  obtain ⟨d, hd, hA⟩ := ((eventually_gt_atTop q.natDegree).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_gt_atTop (A i j).natDegree)).exists
  exact ⟨fun s => fuchsian_taylor h.1 (h₁ s), fuchsian_reflect h.1 hd hA (h₂ d hd hA)⟩

theorem Rational.equivalent (h : Isomonodromic q A q' A') (hA : Everywhere q A) (hA' : Everywhere q' A') : Equivalent q A q' A' := by
  obtain ⟨R, ⟨z₀, h₀, hu⟩, h⟩ := h
  have hQ : q * q' ≠ 0 := fun h => h₀ (by rw [h, eval_zero])
  have hR (z) (hz : (q * q').eval z ≠ 0) : HasDerivAt R (rate q' A' z * R z - R z * rate q A z) z :=
    hasDerivAt_entries.2 fun i j => (h z hz i j).congr_deriv (by simp [rate, div_eq_inv_mul])
  have near {φ : ℂ → ℂ} (hφ : φ.Injective) : ∀ᶠ t in 𝓝[≠] 0, (q * q').eval (φ t) ≠ 0 :=
    (hφ.tendsto_cofinite.eventually (cofinite_eval_ne hQ)).filter_mono (nhdsNE_le_cofinite 0)
  have hm (s) : MeromorphicAt R s := by
    rw [← zero_add s, ← meromorphicAt_comp_add_const_iff_meromorphicAt]
    exact (hA.1 s).meromorphicAt (hA'.1 s) ((near (add_left_injective s)).mono fun t ht => (hR _ ht).comp_add_const t s)
  have hi : MeromorphicAt (fun t => R t⁻¹) 0 := by
    refine hA.2.meromorphicAt hA'.2 ?_
    filter_upwards [near inv_injective, self_mem_nhdsWithin] with t hq ht
    exact ((hR _ hq).scomp t (hasDerivAt_inv ht)).congr_deriv (by rw [smul_sub, smul_mul_assoc, mul_smul_comm])
  obtain ⟨Δ, hΔ, hP⟩ := exists_denominator hQ (fun z hz => (hR z hz).differentiableAt) hm hi
  obtain ⟨P, hP⟩ : ∃ P : Matrix μ μ ℂ[X], ∀ z, P.map (eval z) = Δ.eval z • R z := by
    choose P hP using fun i j => hP (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    exact ⟨P, fun z => Matrix.ext fun i j => (hP i j z).symm⟩
  refine ⟨Δ, P, fun h => hΔ _ h₀ (by simp [h]), fun h => ?_, Matrix.ext fun i j => ?_⟩
  · have : P.det.eval z₀ = (P.map (eval z₀)).det := (evalRingHom z₀).map_det P
    simp [h, hP, hΔ _ h₀, ((isUnit_iff_isUnit_det _).1 hu).ne_zero] at this
  refine eq_zero_of_infinite_isRoot _ (frequently_cofinite_iff_infinite.1 ((cofinite_eval_ne hQ).frequently.mono fun z hz => ?_))
  suffices (defect q A q' A' Δ P).map (eval z) = 0 from congr($this i j)
  have := hasDerivAt_eval P z
  simp only [hP] at this
  have e := this.unique ((Δ.hasDerivAt z).smul (hR z hz))
  obtain ⟨hq, hq'⟩ := mul_ne_zero_iff.1 (eval_mul (p := q) ▸ hz)
  simp only [defect, eval_smul_matrix, Matrix.map_add _ fun _ _ => eval_add, Matrix.map_sub _ fun _ _ => eval_sub .., eval_mul_matrix,
    eval_mul, e, hP, rate, smul_mul_assoc, mul_smul_comm]
  match_scalars <;> field

theorem Isomonodromic.equivalent (h : Isomonodromic S.q S.A q A) (hS : S.Tame) (hG : Galochkin q A) : Equivalent S.q S.A q A :=
  Rational.equivalent h (of_tame hS) (of_galochkin hG)

end PCurvatureTheory.Conjugate
