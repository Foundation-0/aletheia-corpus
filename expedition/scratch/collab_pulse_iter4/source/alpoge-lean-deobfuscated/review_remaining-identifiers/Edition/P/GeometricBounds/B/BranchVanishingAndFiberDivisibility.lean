/- Reading edition
Converts vanishing estimates along every local branch into boundedness after division by
the base coordinate difference, then deduces divisibility and independence of basis
evaluations.
-/

import P.GeometricBounds.R.RegularCoverChartsAndLocalBranches
import P.GeometricBounds.P.PlaneCurveChartConstructionAndContinuity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : WeightedPlaneAndMonicCoefficients k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}


private theorem HasLocalBranchCharts.fst_ne_branch_center (hE : HasLocalBranchCharts u Δ β e σ r) {z : ℂ × ℂ} (hz : z ∈ u.separableRootLocus univ) : z.1 ≠ β := by
  intro h
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨h ▸ mem_ball_self hE.pos, hz.2⟩
  exact pow_ne_zero _ hs.1 (add_eq_left.1 ((hE.mem i s hs).2.symm.trans h))

private theorem exists_punctured_disc_power_bound {F : ℂ → ℂ} {n : ℕ} (hF : Count2.orderBoundAtZero F n) :
    ∃ c : ℝ, ∃ ρ > 0, ∀ s ∈ puncturedRootDisc n ρ, ‖F s‖ ≤ c * ‖s‖ ^ n := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c, δ ^ n, pow_pos hδ n, fun s hs => ?_⟩
  simpa using h (by simpa using lt_of_pow_lt_pow_left₀ n hδ.le hs.2) hs.1

private theorem HasLocalBranchCharts.bounded_div_near (hE : HasLocalBranchCharts u Δ β e σ r) {h : ℂ × ℂ → ℂ}
    (hh : ∀ i, Count2.orderBoundAtZero (fun s => h (σ i s)) (e i)) :
    ∃ ρ > 0, ∃ M, ∀ z ∈ u.separableRootLocus (ball β ρ), ‖h z * (z.1 - β)⁻¹‖ ≤ M := by
  choose c ρ hρ hc using fun i => exists_punctured_disc_power_bound (hh i)
  have hEventually : ∀ᶠ t in 𝓝 (0 : ℝ), t < r ∧ ∀ i, t < ρ i :=
    (eventually_lt_nhds hE.pos).and (eventually_all.2 fun i => eventually_lt_nhds (hρ i))
  obtain ⟨t, ⟨htr, htRho⟩, ht⟩ := ((hEventually.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨t, ht, ∑ i, |c i|, fun z hz => ?_⟩
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨ball_subset_ball htr.le hz.1, hz.2⟩
  have hn : ‖(σ i s).1 - β‖ = ‖s‖ ^ e i := by rw [(hE.mem i s hs).2, add_sub_cancel_left, norm_pow]
  have hlt : ‖s‖ ^ e i < t := hn ▸ mem_ball_iff_norm.1 hz.1
  rw [norm_mul, norm_inv, hn, mul_inv_le_iff₀ (pow_pos (norm_pos_iff.2 hs.1) _)]
  refine (hc i s ⟨hs.1, hlt.trans (htRho i)⟩).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity))
  exact Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem HasLocalBranchCharts.exists_factor_of_vanishing_limits (hE : HasLocalBranchCharts u Δ β e σ r) (H : RegularPlaneModel φ f b u Δ x) (hM : RegularFunctionFacts)
    {y : B} (hy : ∀ i, Count2.orderBoundAtZero (fun s => x (σ i s) y) (e i)) : ∃ y', y = (φ - algebraMap ℂ B β) * y' := by
  obtain ⟨hPolyRegular, hMulRegular, hRegularOfEq, -, hinv, -⟩ := hM 1 _ _ H.patchState
  obtain ⟨hRegularAt, hLocalBound⟩ := (H.regular fun z => x z y).1 ⟨y, fun _ _ => rfl⟩
  have hShiftRegular : (planeCurvePropagation u Δ).IsRegularFunction fun z => z.1 - β :=
    hRegularOfEq _ _ (hPolyRegular (MvPolynomial.X 0 - MvPolynomial.C β)) fun z _ => by
      rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rfl
  have hreg : IsLocallyBoundedRegular u Δ fun z => x z y * (z.1 - β)⁻¹ := by
    refine ⟨(hMulRegular _ _ hRegularAt (hinv _ hShiftRegular fun z hz => sub_ne_zero.2 (hE.fst_ne_branch_center hz))).2, fun β' => ?_⟩
    rcases eq_or_ne β' β with rfl | hNonzero
    · exact hE.bounded_div_near (h := fun z => x z y) hy
    obtain ⟨ρ, hρ, M, hBoundSpec⟩ := hLocalBound β'
    have hd : 0 < ‖β' - β‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hNonzero))
    refine ⟨min ρ (‖β' - β‖ / 2), lt_min hρ hd, M * (‖β' - β‖ / 2)⁻¹, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (mem_ball_iff_norm.1 hz.1)
    have h₃ := hBoundSpec z ⟨mem_ball_iff_norm.2 h₁, hz.2⟩
    have h₄ : ‖β' - β‖ ≤ ‖z.1 - β‖ + ‖z.1 - β'‖ := by
      simpa using norm_sub_le (z.1 - β) (z.1 - β')
    rw [norm_mul, norm_inv]
    exact mul_le_mul h₃ (inv_anti₀ hd (by linarith)) (by positivity) ((norm_nonneg _).trans h₃)
  obtain ⟨y', hy'⟩ := (H.regular _).2 hreg
  refine ⟨y', sub_eq_zero.1 (H.projector_eq_zero_of_radius_lt fun z hz => ?_)⟩
  have hNonzero := sub_ne_zero.2 (hE.fst_ne_branch_center hz)
  rw [map_sub, map_mul, map_sub, AlgHom.commutes, (H.point z hz).1, ← hy' z hz, Algebra.algebraMap_self_apply,
    mul_left_comm, mul_inv_cancel₀ hNonzero, mul_one, sub_self]

theorem HasLocalBranchCharts.projector_eq_zero_of_radius_lt (hE : HasLocalBranchCharts u Δ β e σ r) (H : RegularPlaneModel φ f b u Δ x) (hM : RegularFunctionFacts)
    {c : Fin k → ℂ} (hc : ∀ i, Count2.orderBoundAtZero (fun s => ∑ a, c a * x (σ i s) (b a)) (e i)) : c = 0 := by
  obtain ⟨y', hy'⟩ := hE.exists_factor_of_vanishing_limits H hM (y := ∑ a, aeval φ (C (c a)) * b a) fun i => by
    simpa only [map_sum, map_mul, algHom_aeval_eq_eval, eval_C] using hc i
  obtain ⟨q, hq, -⟩ := H.basis y'
  have h : (fun a => C (c a)) = fun a => (X - C β) * q a := H.basis.basis_coeffs_injective (by
    rw [hy', hq, Finset.mul_sum]
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_assoc])
  funext a
  simpa using congrArg (eval β) (congrFun h a)

end ArithmeticCore.MilnorWood2.LaurentBasics
