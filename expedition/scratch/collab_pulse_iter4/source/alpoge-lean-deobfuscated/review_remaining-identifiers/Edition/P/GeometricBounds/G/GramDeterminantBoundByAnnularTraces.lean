/- Reading edition
Combines annular averages of trace polynomials with residue duality to bound differential
coefficients by their norms and obtain a lower bound for the Gram determinant.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

namespace gram_lower_bound_of_duality

def unitWidthAnnulus (R : ℝ) : Set ℂ := ball (0 : ℂ) (R + 1) \ closedBall 0 R

lemma measurableSet_annulus (R : ℝ) : MeasurableSet (unitWidthAnnulus R) :=
  measurableSet_ball.diff measurableSet_closedBall

lemma volume_annulus_lt_top (R : ℝ) : volume (unitWidthAnnulus R) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma volume_annulus_pos (R : ℝ) (hR : 0 ≤ R) : 0 < volume (unitWidthAnnulus R) := by
  refine (isOpen_ball.sdiff isClosed_closedBall).measure_pos (μ := volume) ?_
  refine ⟨((R + 1 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

lemma integral_annulus_pow_eq_zero (R : ℝ) (i : ℕ) (hi : 0 < i) : ∫ T in unitWidthAnnulus R, T ^ i = 0 := by
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (Real.pi / i)) with hLDef
  have hExpPow : ((Circle.exp (Real.pi / i) : Circle) : ℂ) ^ i = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have : (i : ℂ) * (↑(Real.pi / i) * Complex.I) = Real.pi * Complex.I := by
      have : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hpre : L ⁻¹' unitWidthAnnulus R = unitWidthAnnulus R := by
    ext T
    simp only [unitWidthAnnulus, mem_preimage, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      L.norm_map]
  have := hL.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding (fun T => T ^ i) (unitWidthAnnulus R)
  rw [hpre] at this
  simp only [hLDef, rotation_apply, mul_pow, hExpPow] at this
  rw [integral_const_mul] at this
  linear_combination (-1 / 2 : ℂ) * this

lemma integral_annulus_eval_eq_const (R : ℝ) (Q : ℂ[X]) :
    ∫ T in unitWidthAnnulus R, Q.eval T = (volume (unitWidthAnnulus R)).toReal * Q.coeff 0 := by
  have hint : ∀ i, IntegrableOn (fun T : ℂ => Q.coeff i * T ^ i) (unitWidthAnnulus R) := fun i =>
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 (R + 1))
      (by fun_prop)).mono_set (sdiff_subset.trans ball_subset_closedBall)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  rw [Finset.sum_eq_single 0]
  · simp [measureReal_def]
  · intro i _ hi; rw [integral_const_mul, integral_annulus_pow_eq_zero R i (Nat.pos_of_ne_zero hi), mul_zero]
  · intro h; simp at h

lemma inv_pow_le_det_re_of_quadratic_bound {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (K : ℝ) (hK : 0 < K)
    (h : ∀ c : Fin g → ℂ, ∑ b, ‖c b‖ ^ 2 ≤ K * (star c ⬝ᵥ H.mulVec c).re) :
    K⁻¹ ^ g ≤ H.det.re := by
  have hh := hH.1
  have hDetRe : H.det.re = ∏ i, hh.eigenvalues i := by
    rw [hh.det_eq_prod_eigenvalues]
    rw [← RCLike.ofReal_prod]; rfl
  rw [hDetRe]
  calc K⁻¹ ^ g = ∏ _i : Fin g, K⁻¹ := by simp
    _ ≤ ∏ i, hh.eigenvalues i := ?_
  gcongr with i
  have hWitness := h (hh.eigenvectorBasis i)
  have he := hh.eigenvalues_eq i
  have hn : ∑ b, ‖(hh.eigenvectorBasis i) b‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hh.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hn] at hWitness
  simp only [RCLike.re_to_complex] at he
  rw [← he] at hWitness
  rw [inv_le_iff_one_le_mul₀' hK]; linarith

end gram_lower_bound_of_duality

namespace gram_lower_bound_of_duality

lemma order_of_monic_pole2 {k : ℕ} {y : ℂ⸨X⸩} (h : IsMonicPole k y) : y.order = -(k : ℤ) := by
  have hy : y ≠ 0 := by
    intro h0; have := h.1; rw [h0] at this; simp at this
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)
  · by_contra hlt
    push Not at hlt
    have h1 := h.2 _ hlt
    rw [← HahnSeries.leadingCoeff_eq] at h1
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy h1

lemma order_nonneg_of_neg_coeff_eq_zero {z : ℂ⸨X⸩} (hz : z ≠ 0) (h : ∀ n < 0, z.coeff n = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have h1 := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h1
  exact HahnSeries.leadingCoeff_ne_zero.mpr hz h1

lemma no_negative_coeffs_of_mul_pole {k : ℕ} {φ z : ℂ⸨X⸩} (hφ : IsMonicPole k φ)
    (h : ∀ n < -(k : ℤ), (z * φ).coeff n = 0) : ∀ n < 0, z.coeff n = 0 := by
  intro n hn
  by_contra hz
  have hzNeZero : z ≠ 0 := by rintro rfl; simp at hz
  have ho : z.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hz
  have hm := HahnSeries.coeff_mul_order_add_order z φ
  rw [order_of_monic_pole2 hφ] at hm
  rw [h _ (by omega)] at hm
  have hφ1 : φ.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, order_of_monic_pole2 hφ, hφ.1]
  rw [hφ1, mul_one] at hm
  exact HahnSeries.leadingCoeff_ne_zero.mpr hzNeZero hm.symm

lemma coeff_neg_one_mul_eq_zero {u ω : ℂ⸨X⸩} (hu : ∀ n < 0, u.coeff n = 0) (hω : ∀ n < 0, ω.coeff n = 0) :
    (u * ω).coeff (-1) = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hOmegaZero3 : ω = 0
  · simp [hOmegaZero3]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 hOmegaZero3]
  have := order_nonneg_of_neg_coeff_eq_zero hu0 hu
  have := order_nonneg_of_neg_coeff_eq_zero hOmegaZero3 hω
  omega

lemma residue_div_pole_eq_coeff {k : ℕ} (n : ℤ) {φ y ω : ℂ⸨X⸩} (hφ : IsMonicPole k φ) (hω : ∀ m < 0, ω.coeff m = 0)
    (hy : ∀ m < -(k : ℤ), (y - φ * HahnSeries.single (-n) 1).coeff m = 0) :
    (y * ω / φ).coeff (-1) = ω.coeff (n - 1) := by
  have hPhiNeZero : φ ≠ 0 := by
    intro h0; have := hφ.1; rw [h0] at this; simp at this
  set δ := y - φ * HahnSeries.single (-n) 1 with hδ
  have hsplit : y * ω / φ = HahnSeries.single (-n) 1 * ω + (δ / φ) * ω := by
    rw [hδ]; field_simp; ring
  have hq : ∀ m < 0, (δ / φ).coeff m = 0 := by
    apply no_negative_coeffs_of_mul_pole hφ
    rw [div_mul_cancel₀ _ hPhiNeZero]; exact hy
  rw [hsplit, HahnSeries.coeff_add, coeff_neg_one_mul_eq_zero hq hω, add_zero]
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ω) (a := n - 1) (b := -n)
  rw [show n - 1 + -n = -1 by ring, one_mul] at this
  exact this

def mapLaurentSeries2 {R : Type} [CommRing R] (ρ : R →+* ℂ) : R⸨X⸩ →+* ℂ⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* ℂ)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

lemma mapLaurent_apply {R : Type} [CommRing R] (ρ : R →+* ℂ) (y : R⸨X⸩) : mapLaurentSeries2 ρ y = y.map ρ := rfl

lemma mapLaurent_aeval {R : Type} [CommRing R] (ρ : R →+* ℂ) (P : R[X]) (φ : R⸨X⸩) :
    mapLaurentSeries2 ρ (aeval φ P) = aeval (mapLaurentSeries2 ρ φ) (P.map ρ) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext a n
  simp only [RingHom.comp_apply, algebraMap_eq_single_zero, mapLaurent_apply]
  show ρ ((HahnSeries.single (0 : ℤ) a).coeff n) = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

def boundedStepPoints (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {h | ∃ M, ∀ p, ‖h p‖ ≤ M}
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' c := ⟨‖c‖, fun p => le_of_eq (by simp)⟩

abbrev ev {P : Type} (p : P) : boundedStepPoints P →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp (boundedStepPoints P).val.toRingHom

lemma ev_apply {P : Type} (p : P) (h : boundedStepPoints P) : ev p h = (h : P → ℂ) p := rfl

lemma uniform_eval_bound_on_ball {P : Type} (Q : (boundedStepPoints P)[X]) (R : ℝ) :
    ∃ M, ∀ p (T : ℂ), ‖T‖ ≤ R → ‖Q.eval₂ (ev p) T‖ ≤ M := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((Q.coeff i : boundedStepPoints P) : P → ℂ) p‖ ≤ M := fun i => (Q.coeff i).2
  choose M hM using hc
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), |M i| * |R| ^ i, fun p T hT => ?_⟩
  rw [eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow, ev_apply]
  exact mul_le_mul ((hM i p).trans (le_abs_self _))
    (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (le_abs_self _)) i) (by positivity) (abs_nonneg _)

lemma monic_eval_norm_ge_one_at_infinity {P : Type} (χ : (boundedStepPoints P)[X]) (hχ : χ.Monic) :
    ∃ R ≥ (1 : ℝ), ∀ p (T : ℂ), R ≤ ‖T‖ → 1 ≤ ‖χ.eval₂ (ev p) T‖ := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((χ.coeff i : boundedStepPoints P) : P → ℂ) p‖ ≤ M := fun i => (χ.coeff i).2
  choose M hM using hc
  set n := χ.natDegree
  set M' := ∑ i ∈ Finset.range n, |M i|
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M' + 1, by linarith, fun p T hT => ?_⟩
  have hOneLeNorm : 1 ≤ ‖T‖ := by linarith
  have hsum : ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤ M' * ‖T‖ ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, ev_apply]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul ((hM i p).trans (le_abs_self _)) (pow_le_pow_right₀ hOneLeNorm hi')
      (by positivity) (abs_nonneg _)
  have heval : χ.eval₂ (ev p) T = T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i := by
    conv_lhs => rw [hχ.as_sum]
    simp [eval₂_finsetSum, n]
  rw [heval]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have hPowSplit : ‖T‖ ^ n = ‖T‖ * ‖T‖ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ ‖T‖ ^ (n - 1) := one_le_pow₀ hOneLeNorm
  have h2 : ‖T ^ n‖ - ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤
      ‖T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ := by
    have := norm_sub_norm_le (T ^ n) (-(∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i))
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_pow, hPowSplit] at h2
  nlinarith

end gram_lower_bound_of_duality

namespace gram_lower_bound_of_duality

lemma mul_le_weighted_sq_sum (u h ε : ℝ) (hε : 0 < ε) : u * h ≤ u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) := by
  have h0 : 0 ≤ (u * ε - h) ^ 2 / (2 * ε) := by positivity
  have e : (u * ε - h) ^ 2 / (2 * ε) = u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) - u * h := by
    field_simp; ring
  linarith

lemma sq_le_of_forall_pos_bound {q α β : ℝ} (hq : 0 ≤ q) (hα : 0 < α) (hβ : 0 ≤ β)
    (h : ∀ ε > 0, q ≤ α * ε + β / ε) : q ^ 2 ≤ 4 * α * β := by
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith
  have h1 := h (q / (2 * α)) (by positivity)
  have e1 : β / (q / (2 * α)) = 2 * α * β / q := by field_simp
  have e2 : α * (q / (2 * α)) = q / 2 := by field_simp
  rw [e1, e2] at h1
  have h3 : q / 2 ≤ 2 * α * β / q := by linarith
  rw [le_div_iff₀ hpos] at h3
  nlinarith

lemma trace_const_sq_le_norm_sq {A : Subalgebra ℂ ℂ⸨X⸩} (φ a y : A) (D Q : ℂ[X]) (k : ℕ) (B R : ℝ)
    (hR : 0 ≤ R) (hD : D ≠ 0) (hB0 : 0 < B) (hk : 0 < k)
    (hQ : ∀ᶠ T in cofinite, ∑ᶠ x ∈ algHomFiber φ T, x y * x a = D.eval T * Q.eval T)
    (hfin : ∀ᶠ T in cofinite, (algHomFiber φ T).Finite ∧ (algHomFiber φ T).ncard ≤ k)
    (hB : ∀ T ∈ unitWidthAnnulus R, ∀ x ∈ algHomFiber φ T, ‖x y‖ ≤ B) (hE : differentialNormSq φ a D ≠ ⊤) :
    ‖Q.coeff 0‖ ^ 2 * (volume (unitWidthAnnulus R)).toReal ≤ k * B ^ 2 * (differentialNormSq φ a D).toReal := by
  set V := (volume (unitWidthAnnulus R)).toReal with hV
  have hVPos : 0 < V := ENNReal.toReal_pos (volume_annulus_pos R hR).ne' (volume_annulus_lt_top R).ne
  set E := (differentialNormSq φ a D).toReal with hEEq
  have hENonneg : 0 ≤ E := ENNReal.toReal_nonneg
  set G : ℂ → ℝ≥0∞ := fun T => ∑' x : algHomFiber φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 with hG
  have hIntEq : differentialNormSq φ a D = ∫⁻ T, G T := rfl
  have hD' : ∀ᶠ T in cofinite, D.eval T ≠ 0 := by
    rw [Filter.eventually_cofinite]
    exact (Polynomial.finite_setOfPred_isRoot hD).subset (fun T hT => by simpa using hT)
  have hEventually := hD'.and (hQ.and hfin)
  rw [Filter.eventually_cofinite] at hEventually
  have hae : ∀ᵐ T ∂volume, D.eval T ≠ 0 ∧
      (∑ᶠ x ∈ algHomFiber φ T, x y * x a = D.eval T * Q.eval T) ∧
      ((algHomFiber φ T).Finite ∧ (algHomFiber φ T).ncard ≤ k) := by
    rw [ae_iff]; exact hEventually.measure_zero _
  have hCoeffBound : ∀ ε > 0, ‖Q.coeff 0‖ ≤ (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
    intro ε hε
    set c1 := k * B ^ 2 * ε / 2 with hc1
    have hAeBound : ∀ᵐ T ∂(volume.restrict (unitWidthAnnulus R)), ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (measurableSet_annulus R)] with
        T ⟨hDT, hLogQ, hf, hk'⟩ hT6
      set Fs := hf.toFinset with hFs
      have hGEq : G T = ∑ x ∈ Fs, ‖x a / D.eval T‖ₑ ^ 2 := by
        simp only [hG]
        rw [tsum_subtype (algHomFiber φ T) (fun x => ‖x a / D.eval T‖ₑ ^ 2)]
        rw [tsum_eq_sum (s := Fs) (fun x hx => Set.indicator_of_notMem (by simpa [hFs] using hx) _)]
        exact Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (by simpa [hFs] using hx) _)
      have hQe : Q.eval T = ∑ x ∈ Fs, x y * (x a / D.eval T) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hf] at hLogQ
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, hLogQ]
        field_simp
      have hcard : (Fs.card : ℝ) ≤ k := by
        rw [hFs, ← Set.ncard_eq_toFinset_card _ hf]; exact_mod_cast hk'
      have hEvalBound : ‖Q.eval T‖ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
        rw [hQe]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ x ∈ Fs, ‖x y * (x a / D.eval T)‖
            ≤ ∑ x ∈ Fs, (B ^ 2 * ε / 2 + ‖x a / D.eval T‖ ^ 2 / (2 * ε)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [norm_mul]
              have hxp : x ∈ algHomFiber φ T := by simpa [hFs] using hx
              calc ‖x y‖ * ‖x a / D.eval T‖ ≤ B * ‖x a / D.eval T‖ :=
                    mul_le_mul_of_nonneg_right (hB T hT6 x hxp) (norm_nonneg _)
                _ ≤ _ := mul_le_weighted_sq_sum _ _ _ hε
          _ = Fs.card * (B ^ 2 * ε / 2) + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              ring
          _ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [hc1]
              have : (Fs.card : ℝ) * (B ^ 2 * ε / 2) ≤ k * (B ^ 2 * ε / 2) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              linarith
      rw [hGEq]
      refine (ENNReal.ofReal_le_ofReal hEvalBound).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hint : ∫⁻ T in unitWidthAnnulus R, ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 * volume (unitWidthAnnulus R) + ENNReal.ofReal (1 / (2 * ε)) * differentialNormSq φ a D := by
      calc _ ≤ ∫⁻ T in unitWidthAnnulus R, (ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T) :=
            lintegral_mono_ae hAeBound
        _ = ENNReal.ofReal c1 * volume (unitWidthAnnulus R) +
              ENNReal.ofReal (1 / (2 * ε)) * ∫⁻ T in unitWidthAnnulus R, G T := by
            rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            rw [hIntEq]
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)
    have hfinite : ENNReal.ofReal c1 * volume (unitWidthAnnulus R) + ENNReal.ofReal (1 / (2 * ε)) * differentialNormSq φ a D
        ≠ ⊤ := by
      apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_annulus_lt_top R).ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE⟩
    have h3 := ENNReal.toReal_mono hfinite hint
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_annulus_lt_top R).ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
    have h1 : ‖Q.coeff 0‖ * V = ‖∫ T in unitWidthAnnulus R, Q.eval T‖ := by
      rw [integral_annulus_eval_eq_const, norm_mul, Complex.norm_real, Real.norm_of_nonneg hVPos.le]; ring
    have h2 := norm_integral_le_lintegral_norm (μ := volume.restrict (unitWidthAnnulus R)) (fun T => Q.eval T)
    rw [← h1] at h2
    have h4 : ‖Q.coeff 0‖ * V ≤ c1 * V + 1 / (2 * ε) * E := by
      rw [← hV, ← hEEq] at h3; linarith
    have h5 : ‖Q.coeff 0‖ ≤ c1 + (1 / (2 * ε) * E) / V := by
      rw [← sub_nonneg]
      have : c1 + (1 / (2 * ε) * E) / V - ‖Q.coeff 0‖ =
          (c1 * V + 1 / (2 * ε) * E - ‖Q.coeff 0‖ * V) / V := by field_simp
      rw [this]; apply div_nonneg (by linarith) hVPos.le
    have e : c1 + (1 / (2 * ε) * E) / V = (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
      rw [hc1]; field_simp
    linarith
  have hPos64 : (0 : ℝ) < k := by exact_mod_cast hk
  have := sq_le_of_forall_pos_bound (norm_nonneg _) (by positivity) (by positivity) hCoeffBound
  have e : 4 * (k * B ^ 2 / 2) * (E / (2 * V)) = k * B ^ 2 * E / V := by field_simp; ring
  rw [e, le_div_iff₀ hVPos] at this
  linarith

end gram_lower_bound_of_duality

namespace gram_lower_bound_of_duality

lemma monic_pole_of_two_genus_le (hStandardSpan : LaurentBasics.StandardFiltrationSpan) {R : Type} [CommRing R] {g : ℕ} (C : SaturatedFiltration R g)
    (hC : C.IsStandard) (j : ℕ) (hj : 2 * g ≤ j) : IsMonicPole j (C.f j) := by
  have hjNotMem : j ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range j h).2; omega
  refine ⟨?_, fun n hn => (hStandardSpan g R C hC).2.2.1 j n hn (by push_cast; omega)⟩
  simpa using hC.coeffSingle j hjNotMem j hjNotMem

lemma filtration_generator_mem_ring {R : Type} [CommRing R] {g : ℕ} (C : SaturatedFiltration R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

def lift {g : ℕ} (C : SaturatedFiltration ℂ g) (n : ℕ) : C.ring :=
  ∑ i ∈ Finset.range (n + 1),
    algebraMap ℂ C.ring (C.c (2 * g) ((n - i : ℕ) : ℤ)) * ⟨C.f (2 * g + i), filtration_generator_mem_ring C _⟩

lemma lift_val_eq_sum {g : ℕ} (C : SaturatedFiltration ℂ g) (n : ℕ) : (lift C n).1 =
    ∑ i ∈ Finset.range (n + 1), C.c (2 * g) ((n - i : ℕ) : ℤ) • C.f (2 * g + i) := by
  unfold lift
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_algebraMap_mul]

lemma lift_sub_shift_coeff_eq_zero (hStandardSpan : LaurentBasics.StandardFiltrationSpan) {g : ℕ} (C : SaturatedFiltration ℂ g) (hC : C.IsStandard) (n : ℕ) :
    ∀ m < -((2 * g : ℕ) : ℤ),
      ((lift C n).1 - C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m = 0 := by
  intro m hm
  have h3 := (hStandardSpan g ℂ C hC).2.2.1
  have hMonicPole := monic_pole_of_two_genus_le hStandardSpan C hC (2 * g) le_rfl
  have hng : ∀ j, 2 * g ≤ j → j ∉ C.order_nonpos_and_gap_encard_eq := fun j hj h => by have := (hC.range j h).2; omega
  rw [lift_val_eq_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  have hmul : (C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m =
      (C.f (2 * g)).coeff (m + n) := by
    have := HahnSeries.coeff_mul_single_add (x := C.f (2 * g)) (r := (1 : ℂ)) (a := m + n)
      (b := -(n : ℤ))
    rw [show m + n + -(n : ℤ) = m by ring, mul_one] at this
    exact this
  rw [hmul]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hRange33 : m < -((2 * g + n : ℕ) : ℤ)
  · rw [Finset.sum_eq_zero, hMonicPole.2 _ (by push_cast at hRange33 ⊢; omega)]
    · simp
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h3 (2 * g + i) m (by push_cast at hRange33 ⊢; omega) (by push_cast at hm ⊢; omega), mul_zero]
  · push Not at hRange33
    set i0 := (-m - 2 * g).toNat with hiBound3
    have hmEq3 : m = -((2 * g + i0 : ℕ) : ℤ) := by push_cast at hm hRange33 ⊢; omega
    have hiZeroLe : i0 ≤ n := by push_cast at hm hRange33 ⊢; omega
    rw [Finset.sum_eq_single i0]
    · rw [hmEq3, hC.coeffSingle _ (hng _ (by omega)) _ (hng _ (by omega)),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one,
        SaturatedFiltration.c]
      rw [sub_eq_zero]
      congr 1
      push_cast [Nat.cast_sub hiZeroLe]
      ring
    · intro i _ hi2
      rw [hmEq3, hC.coeffSingle _ (hng _ (by omega)) _ (hng _ (by omega)), if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end gram_lower_bound_of_duality

namespace gram_lower_bound_of_duality

lemma posDef_re_quad_nonneg {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (c : Fin g → ℂ) :
    0 ≤ (star c ⬝ᵥ H.mulVec c).re := by
  have := hH.posSemidef.dotProduct_mulVec_nonneg c
  exact (by simpa using (Complex.le_def.mp this).1)

set_option maxHeartbeats 800000 in
theorem frame_bound_of_estimates : GramLowerBoundOfDuality := by
  intro _hL hE hF hGram g C hg hPolyBasis
  obtain ⟨r, hr, hdiff, hBasisProp⟩ := hPolyBasis
  have hPos64 : 0 < 2 * g := by omega
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, hPos64⟩⟩
  have hStandardSpan := hE.coordinateData3
  set P : Set ℂ := closedBall (0 : ℂ) (r / 2) with hPEq
  have hBallMem : ∀ p : P, (p : ℂ) ∈ ball (0 : ℂ) r :=
    fun p => closedBall_subset_ball (by linarith) p.2
  have : Nonempty P := ⟨⟨0, mem_closedBall_self (by linarith)⟩⟩
  have hcb : ∀ j (w : ℤ), (fun p : P => (C p).c j w) ∈ gram_lower_bound_of_duality.boundedStepPoints P := by
    intro j w
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn
      ((hdiff j w).continuousOn.mono (closedBall_subset_ball (by linarith)))
    exact ⟨M, fun p => hM p p.2⟩
  have hFamily : ∀ p : P, (C p).IsStandard ∧ (C p).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq :=
    fun p => ⟨(hBasisProp p (hBallMem p)).2, (hBasisProp p (hBallMem p)).1⟩
  obtain ⟨C₀, hC0Spec, hC₀⟩ := hE.family g P (gram_lower_bound_of_duality.boundedStepPoints P) (C 0).order_nonpos_and_gap_encard_eq (fun p => C p) hFamily hcb
  have hf : ∀ (p : P) j, (C p).f j = gram_lower_bound_of_duality.mapLaurentSeries2 (gram_lower_bound_of_duality.ev p) (C₀.f j) :=
    fun p j => by rw [← hC₀ p]; rfl
  obtain ⟨χ, hχ, hq, -⟩ := hE.lattice g (2 * g) _ C₀ (C₀.f (2 * g)) hC0Spec hPos64
    (gram_lower_bound_of_duality.filtration_generator_mem_ring C₀ _) (gram_lower_bound_of_duality.monic_pole_of_two_genus_le hStandardSpan C₀ hC0Spec _ le_rfl)
  have hQExists : ∀ a0 a1 : Fin (2 * g), ∃ q : Fin (2 * g) → (gram_lower_bound_of_duality.boundedStepPoints P)[X],
      aeval (C₀.f (2 * g)) χ * (C₀.f (2 * g + a0) * C₀.f (2 * g + a1)) =
        ∑ a, aeval (C₀.f (2 * g)) (q a) * C₀.f (2 * g + a) :=
    fun a0 a1 => hq _ (Subalgebra.mul_mem _ (gram_lower_bound_of_duality.filtration_generator_mem_ring C₀ _)
      (gram_lower_bound_of_duality.filtration_generator_mem_ring C₀ _))
  choose q hQExists using hQExists
  obtain ⟨R, hR1, hRBound⟩ := gram_lower_bound_of_duality.monic_eval_norm_ge_one_at_infinity χ hχ
  have hqb : ∀ a0 a1 a, ∃ M, ∀ (p : P) (T : ℂ), ‖T‖ ≤ R + 1 →
      ‖(q a0 a1 a).eval₂ (gram_lower_bound_of_duality.ev p) T‖ ≤ M :=
    fun a0 a1 a => gram_lower_bound_of_duality.uniform_eval_bound_on_ball _ _
  choose Mq hMq using hqb
  set coeffSum := ∑ a0, ∑ a1, ∑ a, |Mq a0 a1 a| with hMQT
  have hMqBoundNonneg : 0 ≤ coeffSum := by positivity
  have hsub : ∀ a0 a1, ∑ a, |Mq a0 a1 a| ≤ coeffSum := by
    intro a0 a1
    calc ∑ a, |Mq a0 a1 a| ≤ ∑ rowIdx3, ∑ a, |Mq a0 rowIdx3 a| :=
          Finset.single_le_sum (f := fun rowIdx3 => ∑ a, |Mq a0 rowIdx3 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a1)
      _ ≤ coeffSum := Finset.single_le_sum (f := fun firstIndex => ∑ rowIdx3, ∑ a, |Mq firstIndex rowIdx3 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a0)
  have hEvalAt2 : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ gram_lower_bound_of_duality.unitWidthAnnulus R →
      x ⟨(C p).f (2 * g), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩ = T → ∀ a : Fin (2 * g),
        ‖x ⟨(C p).f (2 * g + a), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩‖ ≤ coeffSum := by
    intro p x T hT hNormT
    set v : Fin (2 * g) → ℂ := fun a => x ⟨(C p).f (2 * g + a), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩
      with hWitness
    have hrel : ∀ a0 a1, χ.eval₂ (gram_lower_bound_of_duality.ev p) T * (v a0 * v a1) =
        ∑ a, (q a0 a1 a).eval₂ (gram_lower_bound_of_duality.ev p) T * v a := by
      intro a0 a1
      have h := congrArg (gram_lower_bound_of_duality.mapLaurentSeries2 (gram_lower_bound_of_duality.ev p)) (hQExists a0 a1)
      simp only [map_mul, map_sum, gram_lower_bound_of_duality.mapLaurent_aeval, ← hf] at h
      have hA : aeval (⟨(C p).f (2 * g), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩ : (C p).ring)
            (χ.map (gram_lower_bound_of_duality.ev p)) *
          ((⟨(C p).f (2 * g + a0), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩ : (C p).ring) *
            ⟨(C p).f (2 * g + a1), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩) =
          ∑ a, aeval (⟨(C p).f (2 * g), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩ : (C p).ring)
            ((q a0 a1 a).map (gram_lower_bound_of_duality.ev p)) *
            ⟨(C p).f (2 * g + a), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩ := by
        apply Subtype.ext
        push_cast [aeval_subalgebra_coe]
        exact h
      have hx := congrArg x hA
      simp only [map_mul, map_sum, ← aeval_algHom_apply, hNormT] at hx
      simpa [coe_aeval_eq_eval, eval_map, hWitness] using hx
    obtain ⟨am, ham⟩ := Finite.exists_max (fun a => ‖v a‖)
    have hvZero : v ⟨0, hPos64⟩ = T := by simp [hWitness, hNormT]
    have hNormRange : R < ‖T‖ ∧ ‖T‖ < R + 1 := by
      simp only [gram_lower_bound_of_duality.unitWidthAnnulus, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        not_le] at hT
      exact ⟨hT.2, hT.1⟩
    have hvm : 0 < ‖v am‖ := lt_of_lt_of_le (by rw [hvZero]; linarith) (ham ⟨0, hPos64⟩)
    intro a0
    have h1 : 1 ≤ ‖χ.eval₂ (gram_lower_bound_of_duality.ev p) T‖ := hRBound p T hNormRange.1.le
    have h2 : ‖χ.eval₂ (gram_lower_bound_of_duality.ev p) T‖ * ‖v a0‖ * ‖v am‖ ≤ coeffSum * ‖v am‖ := by
      have := congrArg norm (hrel a0 am)
      rw [norm_mul, norm_mul, ← mul_assoc] at this
      rw [this]
      calc ‖∑ a, (q a0 am a).eval₂ (gram_lower_bound_of_duality.ev p) T * v a‖
          ≤ ∑ a, ‖(q a0 am a).eval₂ (gram_lower_bound_of_duality.ev p) T‖ * ‖v a‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
        _ ≤ ∑ a, |Mq a0 am a| * ‖v am‖ := Finset.sum_le_sum fun a _ =>
            mul_le_mul ((hMq a0 am a p T hNormRange.2.le).trans (le_abs_self _)) (ham a) (norm_nonneg _)
              (abs_nonneg _)
        _ = (∑ a, |Mq a0 am a|) * ‖v am‖ := by rw [Finset.sum_mul]
        _ ≤ coeffSum * ‖v am‖ := mul_le_mul_of_nonneg_right (hsub a0 am) (norm_nonneg _)
    have h3 : ‖χ.eval₂ (gram_lower_bound_of_duality.ev p) T‖ * ‖v a0‖ ≤ coeffSum := le_of_mul_le_mul_right h2 hvm
    calc ‖v a0‖ ≤ ‖χ.eval₂ (gram_lower_bound_of_duality.ev p) T‖ * ‖v a0‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ ≤ coeffSum := h3
  have hCoeffBound2 : ∀ w : ℕ, ∃ M, ∀ p : P, ‖(C p).c (2 * g) (w : ℤ)‖ ≤ M := fun w => hcb (2 * g) w
  choose coeffs30 hCoeffBound59 using hCoeffBound2
  set absSum2 := ∑ w ∈ Finset.range (2 * g + 1), |coeffs30 w| with hAbsSumDef
  have hAbsSumNonneg : 0 ≤ absSum2 := by positivity
  obtain ⟨B, hBDef⟩ : ∃ B : ℝ, B = 2 * g * absSum2 * coeffSum + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hBDef]; positivity
  have hEvalAt : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ gram_lower_bound_of_duality.unitWidthAnnulus R →
      x ⟨(C p).f (2 * g), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩ = T → ∀ n < 2 * g,
        ‖x (gram_lower_bound_of_duality.lift (C p) n)‖ ≤ B := by
    intro p x T hT hNormT n hn
    simp only [gram_lower_bound_of_duality.lift, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), ‖(C p).c (2 * g) ((n - i : ℕ) : ℤ) *
          x ⟨(C p).f (2 * g + i), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩‖
        ≤ ∑ i ∈ Finset.range (n + 1), absSum2 * coeffSum := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < 2 * g := by have := Finset.mem_range.mp hi; omega
          rw [norm_mul]
          refine mul_le_mul ?_ (hEvalAt2 p x T hT hNormT ⟨i, hi'⟩) (norm_nonneg _) hAbsSumNonneg
          calc _ ≤ |coeffs30 (n - i)| := (hCoeffBound59 (n - i) p).trans (le_abs_self _)
            _ ≤ absSum2 := Finset.single_le_sum (f := fun w => |coeffs30 w|) (fun _ _ => abs_nonneg _)
                (Finset.mem_range.mpr (by omega))
      _ = (n + 1) * (absSum2 * coeffSum) := by simp
      _ ≤ B := by
          have : ((n : ℝ) + 1) ≤ 2 * g := by exact_mod_cast hn
          have : 0 ≤ absSum2 * coeffSum := by positivity
          rw [hBDef]; nlinarith
  obtain ⟨V, hVDef⟩ : ∃ V : ℝ, V = (volume (gram_lower_bound_of_duality.unitWidthAnnulus R)).toReal := ⟨_, rfl⟩
  have hV : 0 < V := hVDef ▸ ENNReal.toReal_pos (gram_lower_bound_of_duality.volume_annulus_pos R (by linarith)).ne'
    (gram_lower_bound_of_duality.volume_annulus_lt_top R).ne
  have hKey : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ H, IsDifferentialGramMatrix (C s) H → ∀ (c : Fin g → ℂ) (b : Fin g),
      ‖c b‖ ^ 2 * V ≤ ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re := by
    intro s hs H hH c b
    set p : P := ⟨s, ball_subset_closedBall hs⟩ with hp
    have hvs : (C s).IsStandard := (hFamily p).1
    set Φ : (C s).ring := ⟨(C s).f (2 * g), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩ with hΦ
    set f1 : (C s).ring := ⟨(C s).f (2 * g + 1), gram_lower_bound_of_duality.filtration_generator_mem_ring _ _⟩ with hf1
    have hRingProp : HasGapCount (C s).ring g := hE.coordinates3.1 g (C s) hvs
    have hPhiPole : IsMonicPole (2 * g) Φ.1 := gram_lower_bound_of_duality.monic_pole_of_two_genus_le hStandardSpan _ hvs _ le_rfl
    have hF1Pole : IsMonicPole (2 * g + 1) f1.1 := gram_lower_bound_of_duality.monic_pole_of_two_genus_le hStandardSpan _ hvs _ (by omega)
    have hFProp := hF g (C s) hvs
    set ω := ∑ i, c i • gapDifferential (C s) i with hω
    have hωc : ∀ a, ω.coeff (nthGap (C s) a - 1 : ℤ) = c a := by
      intro a
      rw [hω, HahnSeries.coeff_sum]
      simp only [HahnSeries.coeff_smul, smul_eq_mul, hFProp.1, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hOmegaMem : ω ∈ forms2 (C s).ring := by
      rw [hFProp.2.1]
      simp_rw [hωc]
      exact hω
    obtain ⟨D, hDiv⟩ : ∃ D, DetectsGeometricGoodReduction (2 * g) Φ D := by
      obtain ⟨D, ⟨-, hD⟩, -⟩ := (hE.equations2 _ g (2 * g) Φ f1 hRingProp hPos64 hPhiPole hF1Pole).1
      exact ⟨D, hD⟩
    have hdu := hGram _ g (2 * g) Φ f1 ω hRingProp hPos64 hPhiPole hF1Pole
    obtain ⟨a', hrep⟩ := (hdu.1 hOmegaMem.2).1 D hDiv
    have hpos : 1 ≤ nthGap (C s) b ∧ nthGap (C s) b < 2 * g := by
      have hMemSet : nthGap (C s) b ∈ ((C s).order_nonpos_and_gap_encard_eq : Set ℕ) := by rw [← hFProp.2.2.1.2.2]; exact ⟨b, rfl⟩
      have hmem : nthGap (C s) b ∈ (C s).order_nonpos_and_gap_encard_eq := Finset.mem_coe.mp hMemSet
      exact hvs.range _ hmem
    obtain ⟨Q, hQCoeff, hQ⟩ := (hdu.1 hOmegaMem.2).2 a' D (gram_lower_bound_of_duality.lift (C s) (nthGap (C s) b)) hrep
    have hres : ((gram_lower_bound_of_duality.lift (C s) (nthGap (C s) b)).1 * ω / Φ.1).coeff (-1) = c b := by
      rw [gram_lower_bound_of_duality.residue_div_pole_eq_coeff (k := 2 * g) (nthGap (C s) b : ℤ) hPhiPole hOmegaMem.1
        (gram_lower_bound_of_duality.lift_sub_shift_coeff_eq_zero hStandardSpan (C s) hvs _), ← hωc b]
    have hCoeffNorm : ‖Q.coeff 0‖ = ‖c b‖ := by rw [hQCoeff, hres, norm_neg]
    have hHBound := hH.2 c Φ a' D (by rw [gram_lower_bound_of_duality.order_of_monic_pole2 hPhiPole]; omega) hrep
    have hfin : ∀ᶠ T in cofinite, (algHomFiber Φ T).Finite ∧ (algHomFiber Φ T).ncard ≤ 2 * g := by
      have hFamilyAux := hE.equationData _ g (2 * g) Φ f1 hRingProp hPos64 hPhiPole hF1Pole
      obtain ⟨c0, hc0, -⟩ := hFamilyAux.2.1
      have hu := hFamilyAux.2.2.2 0 (c0, Fin.elim0) hc0
      filter_upwards [hu.1] with T hT
      refine ⟨hFamilyAux.2.2.1 T, ?_⟩
      obtain ⟨-, hMapsTo, hbij⟩ := hu.2 T
      rw [(hbij hT).ncard_eq]
      exact (Polynomial.ncard_rootSet_le _ _).trans hMapsTo.le
    have hB' : ∀ T ∈ gram_lower_bound_of_duality.unitWidthAnnulus R, ∀ x ∈ algHomFiber Φ T,
        ‖x (gram_lower_bound_of_duality.lift (C s) (nthGap (C s) b))‖ ≤ B :=
      fun T hT x hx => hEvalAt p x T hT hx _ hpos.2
    have hNeTop : differentialNormSq Φ a' D ≠ ⊤ := by rw [hHBound]; exact ENNReal.ofReal_ne_top
    have hGramBound := gram_lower_bound_of_duality.trace_const_sq_le_norm_sq Φ a' _ D Q (2 * g) B R (by linarith) hrep.1 hB0 hPos64
      hQ hfin hB' hNeTop
    rw [hHBound, hCoeffNorm, ENNReal.toReal_ofReal (gram_lower_bound_of_duality.posDef_re_quad_nonneg H hH.1 c), ← hVDef] at hGramBound
    exact hGramBound
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = g * (((2 * g : ℕ) : ℝ) * B ^ 2) / V := ⟨_, rfl⟩
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨K⁻¹ ^ g, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith : 0 < r / 2)] with s hs H hH
  apply gram_lower_bound_of_duality.inv_pow_le_det_re_of_quadratic_bound H hH.1 K hK0
  intro c
  calc ∑ b, ‖c b‖ ^ 2
      ≤ ∑ _b : Fin g, ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re / V := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [le_div_iff₀ hV]; exact hKey s hs H hH c b
    _ = K * (star c ⬝ᵥ H.mulVec c).re := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
        ring

end gram_lower_bound_of_duality

theorem gram_lower_bound_of_duality : GramLowerBoundOfDuality := by
  exact gram_lower_bound_of_duality.frame_bound_of_estimates

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
