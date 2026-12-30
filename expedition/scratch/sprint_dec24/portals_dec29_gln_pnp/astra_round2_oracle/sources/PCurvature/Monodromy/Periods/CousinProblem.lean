import PCurvature.Monodromy.Periods.PartitionOfUnity
import PCurvature.VectorBundles.CauchyTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
namespace PCurvatureTheory.Monodromy.Periods
open Metric Topology Filter MeasureTheory Set GaussianFoundations.Existence.Dbar
open scoped ContDiff ComplexConjugate
variable {P : Finset ℂ} {g : ℂ → ℂ} {z : ℂ} {C : ℝ}

theorem cauchy_bounded (hg : Integrable g) (hC : ∀ᵐ t, ‖g t‖ ≤ C) :
    ∃ D, ∀ z, Integrable (fun t => (z - t)⁻¹ * g t) ∧ ‖∫ t, (z - t)⁻¹ * g t‖ ≤ D := by
  let k := (closedBall (0 : ℂ) 1).indicator fun t => ‖t⁻¹‖ * C
  have hk : Integrable k := (integrable_indicator_iff measurableSet_closedBall).2
    ((locallyIntegrable_inv.integrableOn_isCompact (isCompact_closedBall ..)).norm.mul_const C)
  refine ⟨(∫ t, ‖g t‖) + ∫ t, k t, fun z => ?_⟩
  have le : ∀ᵐ t, ‖(z - t)⁻¹ * g t‖ ≤ ‖g t‖ + k (z - t) := by
    filter_upwards [hC] with t ht
    by_cases m : z - t ∈ closedBall 0 1
    · simp only [k, indicator_of_mem m, norm_mul]; exact le_add_of_nonneg_of_le (norm_nonneg _) (by gcongr)
    · simp only [k, indicator_of_notMem m, norm_mul, add_zero, norm_inv]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (le_of_lt (by simpa using m)))
  have i := hg.norm.add (hk.comp_sub_left z)
  refine ⟨i.mono' (.mul (Measurable.aestronglyMeasurable (by fun_prop)) hg.1) le, (norm_integral_le_of_norm_le i le).trans_eq ?_⟩
  rw [integral_add' hg.norm (hk.comp_sub_left z), integral_sub_left_eq_self]

theorem cauchy_holo (hg : Integrable g) (hi : Integrable fun t => (z - t)⁻¹ * g t) (h : ∀ᶠ t in 𝓝 z, g t = 0) :
    DifferentiableAt ℂ (fun z => ∫ t, (z - t)⁻¹ * g t) z := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  have alt (t) {x} (hx : x ∈ ball z (ε / 2)) : g t = 0 ∨ ε / 2 ≤ ‖x - t‖ := or_iff_not_imp_right.2 fun n => h <| by
    linarith [dist_triangle_left t z x, dist_eq_norm x t, mem_ball.1 hx, not_le.1 n]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z t => (z - t)⁻¹ * g t) (F' := fun x t => -1 / (x - t) ^ 2 * g t)
    (ball_mem_nhds z (half_pos hε)) (.of_forall fun _ => .mul (Measurable.aestronglyMeasurable (by fun_prop)) hg.1) hi
    (.mul (Measurable.aestronglyMeasurable (by fun_prop)) hg.1) (.of_forall fun t x hx => ?_) (hg.norm.const_mul (1 / (ε / 2) ^ 2))
    (.of_forall fun t x hx => ?_)).2.differentiableAt <;> rcases alt t hx with e | e
  · simp [e]
  · rw [norm_mul, norm_div, norm_neg, norm_one, norm_pow]; gcongr
  · simpa [e] using hasDerivAt_const x (0 : ℂ)
  · exact (((hasDerivAt_id x).sub_const t).inv (norm_pos_iff.1 ((half_pos hε).trans_le e))).mul_const _

def Solvable (P : Finset ℂ) (g : ℂ → ℂ) : Prop := ∃ u ∈ moderate P (↑P)ᶜ, ∀ z ∉ P, DifferentiableAt ℝ u z ∧ PCurvatureTheory.dbar u z = g z

theorem ae_notMem (P : Finset ℂ) : ∀ᵐ t : ℂ, t ∉ P := P.countable_toSet.ae_notMem _

theorem solvable_of_integrable (hs : ∀ z ∉ P, ContDiffAt ℝ ∞ g z) (hg : Integrable g) (hC : ∀ᵐ t, ‖g t‖ ≤ C) : Solvable P g := by
  obtain ⟨D, hD⟩ := cauchy_bounded hg hC
  refine ⟨PCurvatureTheory.cauchy g, moderate_of_le (one_mem _) le_rfl (‖(mass : ℂ)⁻¹‖ * D) fun z _ => ?_, fun z hz => ?_⟩
  · grw [PCurvatureTheory.cauchy_eq, norm_smul, ← (hD z).2]; simp
  obtain ⟨ε, hε, sub⟩ := nhds_basis_closedBall.mem_iff.1 (P.isClosed.compl_mem_nhds hz)
  let χ : ContDiffBump z := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let f t := χ t • g t
  have hf : ContDiff ℝ ∞ f := contDiff_of_tsupport fun t ht =>
    χ.contDiffAt.smul (hs t (sub (χ.tsupport_eq.le (tsupport_smul_subset_left _ _ ht))))
  have hc : HasCompactSupport f := χ.hasCompactSupport.smul_right
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨_, hE⟩ := cauchy_bounded hi (.of_forall (hc.exists_bound_of_continuous hf.continuous).choose_spec)
  have d := (cauchy_holo (z := z) (hg.sub hi) (((hD z).1.sub (hE z).1).congr (.of_forall fun t => by simp [mul_sub]))
    (χ.eventuallyEq_one.mono fun t ht => by simp [f, ht])).const_mul (mass : ℂ)⁻¹
  have e : PCurvatureTheory.cauchy g = fun z => PCurvatureTheory.cauchy f z + (mass : ℂ)⁻¹ * ∫ t, (z - t)⁻¹ * (g - f) t := by
    ext z; simp only [PCurvatureTheory.cauchy_eq, smul_eq_mul, Pi.sub_apply, mul_sub, integral_sub (hD z).1 (hE z).1]; ring
  have d' := (PCurvatureTheory.contDiff_cauchy hf hc).differentiable (by simp) z
  obtain ⟨d₁, d₂⟩ := differentiableAt_iff_dbar.1 d
  rw [e]
  exact ⟨d'.add d₁, by rw [PCurvatureTheory.dbar_add d' d₁, d₂, PCurvatureTheory.dbar_cauchy hf hc]; simp [f, χ.eventuallyEq_one.self_of_nhds]⟩

theorem solvable_of_le (n : ℕ) (hs : ∀ z ∉ P, ContDiffAt ℝ ∞ g z) (hC : ∀ z ∉ P, ‖g z‖ * far z ^ 3 ≤ C * far z ^ n) : Solvable P g := by
  induction n generalizing g C with
  | zero =>
    simp only [pow_zero, mul_one] at hC
    have m : AEStronglyMeasurable g (volume.restrict (↑P)ᶜ) :=
      ContinuousOn.aestronglyMeasurable (fun z hz => (hs z hz).continuousAt.continuousWithinAt) P.measurableSet.compl
    rw [Measure.restrict_eq_self_of_ae_mem (s := (P : Set ℂ)ᶜ) (ae_notMem P)] at m
    refine solvable_of_integrable hs (((integrable_one_add_norm (r := 3) (by norm_num)).const_mul C).mono' m ((ae_notMem P).mono fun z hz => ?_))
      ((ae_notMem P).mono fun z hz => (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_far z))).trans (hC z hz))
    rw [Real.rpow_neg (by positivity), le_mul_inv_iff₀ (by positivity), Real.rpow_ofNat]
    refine le_trans ?_ (hC z hz); unfold far; gcongr; norm_num
  | succ n ih =>
    have step (c : ℂ → ℂ) (hc : ContDiff ℝ ∞ c) (le : ∀ z, ‖c z‖ ≤ far z) : Solvable P fun z => (1 + ‖z‖ ^ 2)⁻¹ • (c z * g z) := by
      refine ih (C := 5 * C) (fun z hz => ((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt.inv (by positivity)).smul (hc.contDiffAt.mul (hs z hz)))
        fun z hz => le_of_mul_le_mul_right ?_ (far_pos z)
      have p := far_pos z
      have : (1 + ‖z‖ ^ 2)⁻¹ * (‖c z‖ * far z) ≤ 5 := by
        grw [inv_mul_le_iff₀ (by positivity), le, far]; nlinarith [sq_nonneg (2 * ‖z‖ - 1)]
      rw [norm_smul_of_nonneg (by positivity), norm_mul]
      linear_combination mul_le_mul this (hC z hz) (by positivity) (by norm_num)
    obtain ⟨u, mu, hu⟩ := step (fun _ => 1) contDiff_const (by simpa using one_le_far)
    obtain ⟨v, mv, hv⟩ := step conj Complex.conjCLE.contDiff (by simpa using norm_le_far)
    refine ⟨fun z => u z + z * v z, add_mem mu (mul_mem (by simpa using moderate_eval .X) mv), fun z hz => ?_⟩
    have d : DifferentiableAt ℝ (fun z => z * v z) z := differentiableAt_id.mul (hv z hz).1
    refine ⟨(hu z hz).1.add d, ?_⟩
    rw [PCurvatureTheory.dbar_add (hu z hz).1 d, PCurvatureTheory.dbar_mul differentiableAt_fun_id (hv z hz).1, (hu z hz).2, (hv z hz).2,
      PCurvatureTheory.dbar_eq_zero differentiableAt_fun_id, zero_mul, add_zero, mul_smul_comm, ← smul_add, inv_smul_eq_iff₀ (by positivity)]
    simp [← mul_assoc, Complex.mul_conj', add_mul]

theorem exists_le_far (hg : g ∈ moderate P (↑P)ᶜ) : ∃ m n : ℕ, ∀ z ∉ P, ‖(punctures P).eval z ^ m * g z‖ ≤ far z ^ n := by
  obtain ⟨k, hk⟩ := hg
  obtain ⟨C, hC⟩ := exists_punctures_mul_pole_le P
  refine ⟨k, C * k, fun z hz => ?_⟩
  have := pole_pos P z
  grw [norm_mul, norm_pow, hk z hz, ← mul_pow, hC z hz, pow_mul]

theorem solvable (hs : ∀ z ∉ P, ContDiffAt ℝ ∞ g z) (hg : g ∈ moderate P (↑P)ᶜ) : Solvable P g := by
  obtain ⟨m, n, le⟩ := exists_le_far hg
  obtain ⟨u, mu, hu⟩ := solvable_of_le (P := P) (g := fun z => (punctures P).eval z ^ m * g z) (C := 1) (n + 3)
    (fun z hz => ((contDiffAt_of_holo (punctures P).differentiableOn univ_mem).pow m).mul (hs z hz))
    fun z hz => by have := far_pos z; grw [le z hz, one_mul, pow_add]
  have ne {z} (hz : z ∉ P) := mt eval_punctures_eq_zero.1 hz
  have : (fun z => ((punctures P).eval z)⁻¹) ∈ moderate P (↑P)ᶜ := ⟨1, fun z hz => by
    rw [norm_inv, pow_one, inv_le_iff_one_le_mul₀' (norm_pos_iff.2 (ne hz))]; exact one_le_punctures_mul_pole hz⟩
  refine ⟨fun z => ((punctures P).eval z)⁻¹ ^ m * u z, mul_mem (pow_mem this m) mu, fun z hz => ?_⟩
  obtain ⟨d, e⟩ := differentiableAt_iff_dbar.1 (((punctures P).differentiableAt.fun_inv (ne hz)).fun_pow m)
  exact ⟨d.mul (hu z hz).1, by rw [PCurvatureTheory.dbar_mul d (hu z hz).1, e, (hu z hz).2]; simp [ne hz]⟩

theorem cousin {W : Chart P → Chart P → ℂ → ℂ} (hd : ∀ i j : Chart P, DifferentiableOn ℂ (W i j) (i.set ∩ j.set))
    (hm : ∀ i j : Chart P, W i j ∈ moderate P (i.set ∩ j.set))
    (hc : ∀ ⦃i j k : Chart P⦄ ⦃z⦄, z ∈ i.set → z ∈ j.set → z ∈ k.set → W i k z = W j k z + W i j z) :
    ∃ G : Chart P → ℂ → ℂ, (∀ i : Chart P, ∀ z ∈ i.set, DifferentiableAt ℂ (G i) z) ∧ (∀ i : Chart P, G i ∈ moderate P i.set) ∧
      ∀ ⦃i j : Chart P⦄ ⦃z⦄, z ∈ i.set → z ∈ j.set → G i z = G j z + W i j z := by
  obtain ⟨φ, sum, sm, van, m₀, m₁⟩ := exists_partition P
  let G i z := ∑ k, φ k z * W i k z
  have nh {i j : Chart P} {z} (hi : z ∈ i.set) (hj : z ∈ j.set) := inter_mem (Chart.mem_nhds hi) (Chart.mem_nhds hj)
  have dW {i j : Chart P} {z} (hi : z ∈ i.set) (hj : z ∈ j.set) := differentiableAt_iff_dbar.1 ((hd i j).differentiableAt (nh hi hj))
  have term {i : Chart P} {z} (hi : z ∈ i.set) (k) : ContDiffAt ℝ ∞ (fun z => φ k z * W i k z) z ∧
      PCurvatureTheory.dbar (fun z => φ k z * W i k z) z = PCurvatureTheory.dbar (φ k) z * W i k z := by
    have s := sm k z (Chart.notMem hi)
    by_cases hk : z ∈ k.set
    · exact ⟨s.mul (contDiffAt_of_holo (hd i k) (nh hi hk)), by simp [PCurvatureTheory.dbar_mul (s.differentiableAt (by simp)) (dW hi hk).1, (dW hi hk).2]⟩
    have e := van k z (Chart.notMem hi) hk
    have e' : ∀ᶠ w in 𝓝 z, φ k w * W i k w = 0 := e.mono fun w hw => by simp [hw]
    exact ⟨contDiffAt_const.congr_of_eventuallyEq e', by simp [dbar_of_eventually e, dbar_of_eventually e']⟩
  have sG {i : Chart P} {z} (hi : z ∈ i.set) : ContDiffAt ℝ ∞ (G i) z := ContDiffAt.sum fun k _ => (term hi k).1
  have dG {i : Chart P} {z} (hi : z ∈ i.set) := (sG hi).differentiableAt (by simp)
  have glue {i j : Chart P} {z} (hi : z ∈ i.set) (hj : z ∈ j.set) : G i z = G j z + W i j z := by
    rw [← one_mul (W i j z), ← sum z (Chart.notMem hi), Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : z ∈ k.set
    · rw [hc hi hj hk, mul_add]
    · simp [(van k z (Chart.notMem hi) hk).self_of_nhds]
  have md (i : Chart P) {ψ : Chart P → ℂ → ℂ} (h : ∀ k, ψ k ∈ moderate P (↑P)ᶜ) (h₀ : ∀ k : Chart P, ∀ z ∉ P, z ∉ k.set → ψ k z = 0) :
      (fun z => ∑ k, ψ k z * W i k z) ∈ moderate P i.set := moderate_sum fun k => by
    obtain ⟨n, hn⟩ := mul_mem (moderate_mono (s := i.set ∩ k.set) (h k) fun z hz => Chart.notMem hz.1) (hm i k)
    refine ⟨n, fun z hi => ?_⟩
    by_cases hk : z ∈ k.set
    · exact hn z ⟨hi, hk⟩
    · simpa [h₀ k z (Chart.notMem hi) hk] using (pow_pos (pole_pos P z) n).le
  let g z := PCurvatureTheory.dbar (G (.at P z)) z
  have eq {i : Chart P} {z} (hi : z ∈ i.set) : g z = PCurvatureTheory.dbar (G i) z := by
    have ha := Chart.mem_at (Chart.notMem hi)
    refine (PCurvatureTheory.dbar_congr (g := fun w => G i w + W (.at P z) i w) (mem_of_superset (nh ha hi) fun w hw => glue hw.1 hw.2)).trans ?_
    rw [PCurvatureTheory.dbar_add (dG hi) (dW ha hi).1, (dW ha hi).2, add_zero]
  obtain ⟨u, mu, hu⟩ := solvable (P := P) (g := g)
    (fun z hz => (contDiffAt_dbar (sG (Chart.mem_at hz))).congr_of_eventuallyEq (mem_of_superset (Chart.mem_nhds (Chart.mem_at hz)) fun _ => eq))
    (moderate_of_cover (fun i => md i (ψ := fun k => PCurvatureTheory.dbar (φ k)) (fun k => add_mem (m₁ k 1) (Subalgebra.smul_mem _ (m₁ k .I) .I))
      fun k z a b => dbar_of_eventually (van k z a b)) fun z hz => ⟨_, Chart.mem_at hz,
        (PCurvatureTheory.dbar_sum fun k _ => (term (Chart.mem_at hz) k).1.differentiableAt (by simp)).trans
          (Finset.sum_congr rfl fun k _ => (term (Chart.mem_at hz) k).2)⟩)
  refine ⟨fun i z => G i z - u z, fun i z hi => ?_, fun i => sub_mem (md i m₀ fun k z a b => (van k z a b).self_of_nhds)
    (moderate_mono mu fun _ => Chart.notMem), fun i j z hi hj => by dsimp only; rw [glue hi hj]; ring⟩
  obtain ⟨d, e⟩ := hu z (Chart.notMem hi)
  exact differentiableAt_iff_dbar.2 ⟨(dG hi).sub d, by rw [PCurvatureTheory.dbar_sub (dG hi) d, e, eq hi, sub_self]⟩

end PCurvatureTheory.Monodromy.Periods
