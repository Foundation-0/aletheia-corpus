/- Reading edition
Builds a bounded differential system of theta-type functions on the Siegel parameter
domain and assembles analytic, algebraic and moment hypotheses into a reduced Siegel
parametrization statement.
-/

import P.AdditionalResults.D.DerivativeRankDistance
import P.AdditionalResults.R.RegularZeroTowerBoundAssembly
import P.SpecialSubvarieties.R.ReducedSiegelPointChart
import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g : ℕ}

theorem exists_bounded_theta_differential_system (profileMoment : ThetaAnalyticFoundations) (auxInput5 : NormalizedThetaEstimates) (shiftDerivation : existsWeightZeroQuotient) (alg : AnalyticAlgebraicDependence) {M b : ℕ} (hRelation3 : Good g M b) :
    ∃ (φ : Option (hPos13 g M) → Point3 g → ℂ), ∃ δ s, (∀ a, φ (some a) = twistedBlock M a) ∧ BoundedThetaDifferentialSystem M (E 2 b) φ (energy M) δ (periodDeterminant M) s := by
  classical
  have hM : BoxInputIndex g M := ⟨hRelation3.low, dvd_trans ⟨16, rfl⟩ hRelation3.dvd⟩
  obtain ⟨e1, e2, hNegSpec⟩ := auxInput5 g M hM
  obtain ⟨shiftData, d⟩ := shiftDerivation g M hM
  have op : IsOpen (LevelFunction g) := (profileMoment g).2.2.2.2.1
  have hBig2 := hRelation3.hundred_le_lam
  have gb := hRelation3.le_bound
  set N := Fintype.card (archimedeanSum g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have hNMulLeB : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ slotDegree 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (tower_mono_height (show 2 ≤ 3 by norm_num) (g + 8)).trans (hRelation3.low.trans hRelation3.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have hSmallLeE : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (le_E_one_of_Le hBig2 (((Le.pairSub le_rfl).mul Le.discriminant_estimates_le_bound).of_le2 h))
  have hBLarge : 65536 ≤ b := hBig2
  let φ : Option (hPos13 g M) → Point3 g → ℂ := fun o => o.elim (fun v => (perturbedDerivativeMatrix M v).det⁻¹) (twistedBlock M)
  have hRankLift : ∀ {k f}, Place2 (twistedBlock M) k f → Place2 φ k f := fun h => h.rename some fun _ => rfl
  have pd : Place2 (twistedBlock M) (N * 200) fun v => (perturbedDerivativeMatrix M v).det := Place2.det fun p k => (d p).2.1 k
  have hDetNe2 : ∀ v ∈ LevelFunction g, (perturbedDerivativeMatrix M v).det ≠ 0 := fun v hWitness => (hNegSpec v hWitness).2.2.1
  have hInvRank : ∀ k p, Place2 φ (1 + N * 200) fun v => (perturbedDerivativeMatrix M v)⁻¹ k p := fun k p =>
    ((Place2.coord3 (φ := φ) none).mul (hRankLift (Place2.det (A := fun v => (perturbedDerivativeMatrix M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [Place2.const _, (d i).2.1 j]))).congr fun v _ => inv_apply_eq_det_updateRow _ k p
  let δ : archimedeanSum g → Point3 g → Point3 g := fun k v => ∑ p, (perturbedDerivativeMatrix M v)⁻¹ k p • mul_apply4 M p v
  have fd : ∀ (f : Point3 g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (perturbedDerivativeMatrix M v)⁻¹ k p * fderiv ℂ f v (mul_apply4 M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analytic_rank_distance_deriv (X := 0) (b' := 0) op shiftData (fun a => (Place2.const 0).congr fun _ _ => by simp) pd).1
  choose Ω hMapAux10 hPos22 using fun p => (d p).2.2
  refine ⟨φ, δ, fun v => (zeroCharTheta M v)⁻¹, fun _ => rfl, ?_, ?_, e1, fun k v hWitness => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (perturbedDerivativeMatrix M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v hWitness i j => ?_⟩, fun v hWitness => ?_,
    fun i j v hWitness => ?_, ?_, fun c => ⟨some (.inl c), fun v hWitness => ⟨inv_ne_zero (theta_char_ne_zero auxInput5 hM hWitness 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact hRelation3.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (le_E_one_of_Le hBig2 ?_)
    repeat' first | exact Le.pairSub hm | exact Le.pairSub gb | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v hWitness => (ad v hWitness).fun_inv (hDetNe2 v hWitness), shiftData a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (hDetNe2 v hWitness).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, Place2 φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (mul_apply4 M p v) := fun p => by
      rcases a with _ | a
      · refine (((hRankLift (analytic_rank_distance_deriv op shiftData (d p).1 pd).2).mul ((Place2.coord3 none).mul (Place2.coord3 none))).neg2).congr fun v hWitness => ?_
        exact (HasDirectionalDeriv.comp ⟨ad v hWitness, rfl⟩ (analyticAt_inv (hDetNe2 v hWitness)) (hasDerivAt_inv (hDetNe2 v hWitness))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (hRankLift ((d p).1 a)).mono (by omega)
    exact ((Place2.sum2 Finset.univ fun p => (hInvRank k p).mul (this p)).mono (hSmallLeE (by omega))).congr fun v _ => fd _ k v
  · exact ((Place2.sum2 Finset.univ fun p => (hInvRank k p).mul (hRankLift (hMapAux10 p i j))).mono (hSmallLeE (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [hPos22 p v hWitness, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have hDetNe := (hNegSpec v hWitness).2.1
    have h2 := mul_nonsing_inv _ hDetNe.isUnit
    have h3 : (firstMomentMatrix M v)⁻¹ᵀ * (firstMomentMatrix M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (mul_supported M v)ᵀ = mul_supported M v := by ext i j; simp [mul_supported, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, sym_transpose]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [periodDeterminant, fromBlocks_multiply]
    · simpa [periodDeterminant, fromBlocks_multiply] using hDetNe
  · obtain ⟨k1_2, k2, hLower8⟩ := e2 i j v hWitness
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast hSmallLeE (a := 4) (by omega)
    exact ⟨k1_2, k2.trans this, fun Δ => (hLower8 Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, k1_2, k2, hLower8⟩ := alg g M b hRelation3 _ _ (Place2.const 1) (pd.mono hNMulLeB) hDetNe2
      exact ⟨P, k1_2, up k2, fun v hWitness => by have := hLower8 v hWitness; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, k1_2, k2, hLower8⟩ := alg g M b hRelation3 _ _ ((Place2.coord3 a).mono (by omega)) (Place2.const 1) fun _ _ => one_ne_zero
      exact ⟨P, k1_2, up k2, fun v hWitness => by have := hLower8 v hWitness; simp only [div_one] at this; exact this⟩
  · rw [← ((profileMoment g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

theorem entries_via_schur_complement (M : ℕ) (v : Point3 g) (i j : Fin g) : firstMomentMatrix M v i j = periodDeterminant M v (.inr j) (.inr i) ∧
    logHeight2 M v i j = (2 * Real.pi * I)⁻¹ * ((periodDeterminant M v).toBlocks₂₂.det⁻¹ * ((periodDeterminant M v).toBlocks₂₂.adjugate * (periodDeterminant M v).toBlocks₂₁) i j) := by
  have a : (periodDeterminant M v).toBlocks₂₂ = (firstMomentMatrix M v)ᵀ := by simp [periodDeterminant, fromBlocks_multiply]
  have b : (periodDeterminant M v).toBlocks₂₁ = (2 * Real.pi * I : ℂ) • (mul_supported M v * (firstMomentMatrix M v)⁻¹) := by simp [periodDeterminant, fromBlocks_multiply]
  refine ⟨(congrFun₂ a j i).symm, ?_⟩
  rw [a, b, logHeight2, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.inv_def (firstMomentMatrix M v)ᵀ, Ring.inverse_eq_inv', Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

end GrowthBounds.P

namespace ZilberPink3.C
open Siegel2 GrowthBounds GrowthBounds.P GrowthBounds.GraphParametrization Matrix
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym)

theorem sym_injective {g : ℕ} {u v : Point3 g} (e : sym u = sym v) : u = v :=
  funext fun p => (sym_norm_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (sym_norm_le _ p.2))

theorem sign_matrix_mem_level_function {g : ℕ} (t : GraphParametrization.KernelTestBounds g → ℝ) : signMatrix t ∈ LevelFunction g := (mem_domain_of_mem_small_ball (Metric.mem_closedBall_self (by positivity))).1

theorem mem_domain_of_reduced_siegel (g : ℕ) (v : Point3 g) (h : IsReducedSiegelMatrix (sym v)) : v ∈ LevelFunction g := by
  obtain ⟨t, e⟩ := exists_param_of_reduced (ψ := fun _ => 0) (T := signMatrix) (fun p u _ => ⟨analyticAt_const, by simp, fun Δ => by
    rw [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)⟩) (fun t => ⟨sign_matrix_mem_level_function t, add_zero _⟩) h
  exact sym_injective e ▸ sign_matrix_mem_level_function t

theorem reduced_siegel_parametrization_holds (profileMoment : ThetaAnalyticFoundations) (auxInput5 : NormalizedThetaEstimates) (shiftDerivation : existsWeightZeroQuotient) (alg : AnalyticAlgebraicDependence) (quartic_theta_moment_degree_bound : QuarticThetaMomentDegreeBound) : ReducedSiegelParametrization := by
  refine ⟨mem_domain_of_reduced_siegel, fun g M b₀ hRelation3 => ?_⟩
  obtain ⟨cover, adj, lin, -, hSupplement⟩ := RegularZeroBounds.all
  obtain ⟨φ, δ, s, hφ, h⟩ := exists_bounded_theta_differential_system profileMoment auxInput5 shiftDerivation alg hRelation3
  obtain ⟨n1, hSupTwo, hSampleDeg, hPeriod⟩ := bounds_of_slot_degree_le (le_E_of_le 2 (hRelation3.low.trans hRelation3.le.1))
  have hBig2 : 65536 ≤ E 2 b₀ := hRelation3.hundred_le_lam.E 2
  have hELe : E (1 + 2) b₀ ≤ E 4 b₀ := up le_rfl
  rw [E_comp] at hSampleDeg hPeriod
  change _ ≤ E 3 b₀ at hSampleDeg hPeriod
  change E 3 b₀ ≤ _ at hELe
  generalize E 3 b₀ = B at hSampleDeg hPeriod hELe ⊢
  generalize E 4 b₀ = B' at hELe ⊢
  generalize E 2 b₀ = b at h n1 hSupTwo hSampleDeg hPeriod hBig2
  have hBLarge2 : 500 * b ≤ B := by nlinarith
  obtain ⟨T, hChartTangent, hFlagTransfer, hTSpec, Ti, hBase, hTiSpec⟩ := exists_analytic_map_with_width_bound h.small h.dual
  obtain ⟨L₁, a1, a2, a3, hL1Spec⟩ := exists_bounded_family2 cover adj hSupplement h n1 hSampleDeg hChartTangent hFlagTransfer hBase
  obtain ⟨L₂, c1, c2, hL2Spec, hSlots⟩ := extend_bounded_family lin hSupplement h n1 hSupTwo hSampleDeg hPeriod hChartTangent hFlagTransfer hBase (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (parameterFamily2 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    hTiSpec t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 hL1Spec
  have g2 : ∀ i j, ComplexDegreeBound L₂ 4 fun t => (periodDeterminant M (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (hFlagTransfer t).1).2
  obtain ⟨L₃, d1, d2, d3, hL3Spec⟩ := exists_extension_with_inverse adj hSupplement (by omega) (show 4 * b ≤ B by omega)
    (complexDegreeBound_mono_degree (complexDegreeBound_det g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) hL2Spec hSlots
  refine ⟨GraphParametrization.KernelTestBounds g, inferInstance, inferInstance, L₃, T, by rw [Fintype.card_sum, two_mul], hL3Spec, fun f hf => (d3 f hf).1,
    fun t => ⟨(hFlagTransfer t).1, Ti t⟩, fun v hWitness => (hTSpec _ hWitness).imp fun _ => sym_injective, fun p => ?_, fun a => ?_⟩
  · have e : ∀ t, T t p = ((periodDeterminant M (T t)).toBlocks₂₂.det)⁻¹ *
        ((periodDeterminant M (T t)).toBlocks₁₂ * (periodDeterminant M (T t)).toBlocks₂₂.adjugate) p.1.1 p.1.2 := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2, sym_norm_le _ p.2]
    rw [funext e]
    exact complexDegreeBound_mono_degree (complexDegreeBound_mul d2 (complexDegreeBound_mono_list d1 (complexDegreeBound_matrix_mul (fun i j => c2 (.inl i) (.inr j)) (complexDegreeBound_adjugate g2) _ _)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨P, p1, p2⟩ := quartic_theta_moment_degree_bound g M ⟨hRelation3.low, dvd_trans ⟨16, rfl⟩ hRelation3.dvd⟩ a.1 a.2.1 a.2.2 none none
    have e : ∀ t, normExponent M a (T t, 0) = MvPolynomial.eval (fun c => hCoeffZeroNe M c (T t)) P := fun t => by
      rw [← p2 _ (hFlagTransfer t).1]
      simp only [normExponent, expDot, dotProduct_zero, Complex.exp_zero, mul_one, show ∀ u, optionalCoordinate (g := g) none u = 1 from fun _ => rfl]
    rw [funext e]
    refine complexDegreeBound_mono_degree ((hSupplement _ L₃ (5 * b) 100 0 0).2.2.2.1 _ (fun c t => hCoeffZeroNe M c (T t)) P ?_ p1) (by omega)
    rintro (c | c | c)
    · exact complexDegreeBound_mono_degree (complexDegreeBound_mono_list d1 (complexDegreeBound_mono_list c1 (hφ c ▸ a2 (some c)))) (by omega)
    · simp only [hCoeffZeroNe, Sum.elim_inr, Sum.elim_inl, (entries_via_schur_complement M _ c.1 c.2).1]
      exact complexDegreeBound_mono_degree (complexDegreeBound_mono_list d1 (c2 _ _)) (by omega)
    · simp only [hCoeffZeroNe, Sum.elim_inr, (entries_via_schur_complement M _ c.1 c.2).2]
      exact complexDegreeBound_mono_degree (complexDegreeBound_const_mul _ (complexDegreeBound_mul d2 (complexDegreeBound_mono_list d1 (complexDegreeBound_matrix_mul (complexDegreeBound_adjugate g2) (fun i j => c2 (.inr i) (.inl j)) _ _))))
        (by rw [Fintype.card_fin]; omega)

end ZilberPink3.C
