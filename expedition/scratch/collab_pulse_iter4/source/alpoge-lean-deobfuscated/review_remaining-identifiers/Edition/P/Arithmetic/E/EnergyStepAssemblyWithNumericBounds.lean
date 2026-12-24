/- Reading edition
Assembles the energy step from shear-matrix fiber data, centered rational fibers with
fixed first moment, good primes separating integer nodes, and elementary bounds on
logarithms, heights, degree costs and exception rates.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationInvariants

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow residueRatio)

namespace EnergyStep

private theorem norm_from_zero_renaming_smul {K : Type} [Field K] {W : EquivariantModel K} (g : RenamingGroup) (x : W.M.F) : norm2 (g • x) =
    norm2 x := by
  rw [norm2, norm2, ← dist_smul g x 0, action_zero]

private theorem integer_step_of_discrete_bounded {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {y : M.F} {R : ℝ}
    (hR : 0 ≤ R)
    (h : IsDiscreteBounded y 1 R) : LocalModels.IsIntegerStep y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step : ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl : ((⌊R⌋₊ : ℕ) : ℝ) = ((⌊R⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ) : ℝ)), fl, Int.ceil_neg, Int.ceil_neg,
        Int.floor_intCast]
  · exact Nat.lt_floor_add_one R

private def translationData {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (hWitness : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, LocalModels.IsIntegerStep (z a) (R a)) : LocalModels.Data2 M k where
  g a := intMatrixCast K !![1, -(v a : ℤ); 0, 1]
  det a := by simp [intMatrixCast, Matrix.det_fin_two]
  pairwise_first_rows_independent a b h e := h (hWitness (by simpa [intMatrixCast] using e.symm))
  z := z
  R := R
  int := hz

private theorem cast_injective_of_not_dvd_sub {K : Type} [Field K] (p : ℕ) [CharP K p] {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ a b, a ≠ b → ¬ (p : ℤ) ∣ (v a : ℤ) - v b) : Function.Injective fun a =>
        ((v a : ℤ) : K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)

private theorem translation_data_adapted {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (hWitness : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, LocalModels.IsIntegerStep (z a) (R a)) {x : ℤ} (hx : ∀ a, ((x - v a : ℤ) : K) ≠ 0) :
    (translationData v hWitness z R hz).IsAdapted ((x : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [translationData, LocalModels.Data2.formValue, intMatrixCast, sub_eq_add_neg] using this⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n k : ℕ} {lam η : ℝ}

private theorem fiber_zero_dist_le_sum (S : TowerTransport target3 n lam η) {v : Fin k → ℕ}
    (hWitness : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p))) (z : Fin k → target3.M.F)
    (R : Fin k → ℕ)
    (hz : ∀ a, LocalModels.IsIntegerStep (z a) (R a)) (h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0)
    (y : Fin k → S.W.M.F) :
    dist ((translationData v hWitness z R hz).eval2 (((0 : ℤ) : AlgebraicClosure (ZMod p)),
        ((1 : ℤ) : AlgebraicClosure (ZMod p))))
      (S.pushforward (fiberInterpInt p (fun a => (v a : ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.pushforward (y a)) := by
  set D := translationData v hWitness z R hz
  have hQ : D.IsAdapted (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) :=
    translation_data_adapted v hWitness z R hz fun a => by simpa using h0 a
  have hg : ∀ a, D.g a = LocalModels.chartMatrix ((((v a : ℤ) : AlgebraicClosure (ZMod p))) : OnePoint _) :=
      fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, translationData, LocalModels.chartMatrix, intMatrixCast]
  have e : D.eval2 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) =
      fiberInterpInt p (fun a => (v a : ℤ)) D.z 0 := by
    rw [eval_int_eq_generic_fiber p hWitness target3.mass D hg, ← D.supportFiltration_eval_of_adapted hQ, Int.cast_one]
  rw [e, TowerTransport.pushforward, ← eval_int_map p hWitness]
  exact dist_eval_int_le_sum p hWitness _ _ 0

private def translationIntegralSupportData {A : ArithmeticModel} {k : ℕ} (E : LocalModels.Data2 A.M k) (v : Fin k → ℕ) (H : ℕ)
    (hg : ∀ a, E.g a = intMatrixCast ℚ !![1, -(v a : ℤ); 0, 1]) (hf : ∀ a, A.isFiniteBasic (E.z a))
    (hH : ∀ a, v a ≤ H)
    (h1 : 1 ≤ H) : ArithmeticModel.IntegralSupportData A k where
  toData2 := E
  integralMatrices a := !![1, -(v a : ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem centered_fiber_rat_and_first_moment {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) {k R₀ : ℕ}
    (hk : 0 < k)
    (E : ArithmeticModel.IntegralSupportData A k) (incidentLineFiber : E.IsAdapted (intPairToRat (0, 1))) (hR : ∀ a, E.R a = R₀) {B L μ : ℝ}
    (hD : ∀ a, d.D (E.z a) ≤ B) (hμ : ∀ a, (E.z a).firstMoment = μ) (hAbsMuLeTwo : |μ| ≤ 2)
    (hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * E.H * (k * R₀)) ≤ k * L) :
    IsRat d ((k : ℝ≥0)⁻¹ • E.eval2 (intPairToRat (0, 1))).centerByFirstMoment (R₀ + 2) (B + L) ∧
      ((k : ℝ≥0)⁻¹ • E.eval2 (intPairToRat (0, 1))).firstMoment = μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ne : intPairToRat (0, 1) ≠ 0 := incidentLineFiber.1
  have degree2 : (E.totalRadius : ℝ) = k * R₀ := by
    simp [LocalModels.Data2.totalRadius, hR]
  have fib := E.supportFiltration_eval_of_adapted incidentLineFiber
  have mean : ((k : ℝ≥0)⁻¹ • E.eval2 (intPairToRat (0, 1))).firstMoment = μ := by
    rw [Filtration2.firstMoment_smul, ← fib, LocalModels.Data2.supportFiltration_degree_eq_sum _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range : IsBoundedBy ((k : ℝ≥0)⁻¹ • E.eval2 (intPairToRat (0, 1))) R₀ := by
    have := (EventMeasure.bounded_of_integerStep2 (E.supportFiltration_eval_boundedBy ne)).smul (k : ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [degree2]
    push_cast
    field_simp
  have fin := (ArithmeticModel.finite_basic_data_fiber E.toData2 E.fin (intPairToRat (0, 1))).smul (k : ℝ≥0)⁻¹
  refine ⟨(IsRat.centerByFirstMoment hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have hHeightZeroOne : ht ((0 : ℤ), (1 : ℤ)) = 0 := by simp [ht]
  have h₁ := hA.evaluationDegree E (0, 1) (isCoprime_zero_left.2 isUnit_one) incidentLineFiber
  have hs : d.D ((k : ℝ≥0)⁻¹ • E.eval2 (intPairToRat (0, 1))) = (k : ℝ)⁻¹ * d.D (E.eval2 (intPairToRat (0, 1))) := by
    simpa using d.D_smul_translate (k : ℝ≥0)⁻¹ 0 (E.eval2 (intPairToRat (0, 1)))
  have hsum : ∑ a, d.D (E.z a) ≤ k * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [hHeightZeroOne, degree2] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith

private theorem most_primes_separate_nodes {C₀ : ℕ} {J ε V : ℝ} {k : ℕ} {v : Fin k → ℕ} (hWitness : Function.Injective v)
    (hOneLeV4 : ∀ a, 1 ≤ v a) (hV : ∀ a, (v a : ℝ) ≤ V) (hLogBound28 : 2 * Real.log V ≤ ε * goodPrimeCount C₀ J)
    (hε : 0 ≤ ε) :
    ForMostGoodPrimes ((k * k + k) * ε) fun p : PrimeInDyadicInterval C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a,
          ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := by
  have hTwiceLogAbsLe : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ V → 2 * Real.log |(m : ℝ)| ≤ ε * goodPrimeCount C₀ J :=
      fun m hm h =>
    le_trans (by gcongr) hLogBound28
  have pair : ∀ a b : Fin k, ForMostGoodPrimes ε fun p : PrimeInDyadicInterval C₀ J => a ≠ b →
      ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b := fun a b => by
    by_cases hab : a = b
    · exact ForMostGoodPrimes.of_forall2 hε fun _ h => absurd hab h
    have hm : (v a : ℤ) - v b ≠ 0 := sub_ne_zero.2 fun e => hab (hWitness (by exact_mod_cast e))
    refine (ForMostGoodPrimes.not_dvd_of_log_bound hm (hTwiceLogAbsLe _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃ : (1 : ℝ) ≤ v a := by exact_mod_cast hOneLeV4 a
    have h₄ : (1 : ℝ) ≤ v b := by exact_mod_cast hOneLeV4 b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one : ∀ a : Fin k, ForMostGoodPrimes ε fun p : PrimeInDyadicInterval C₀ J => ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := fun a => by
    have hm : (v a : ℤ) ≠ 0 := by have := hOneLeV4 a; omega
    refine ForMostGoodPrimes.not_dvd_of_log_bound hm (hTwiceLogAbsLe _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((ForMostGoodPrimes.forall_fin fun a => ForMostGoodPrimes.forall_fin (pair a)).conj2 (ForMostGoodPrimes.forall_fin one)).mono
      (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩

private theorem expect_fin_congr_card {N N' : ℕ} (h : N = N') (F : ℕ → ℝ) :
    (𝔼 t : Fin N, F t) = 𝔼 t : Fin N', F t := by
  subst h
  rfl

private theorem log_le_eleven_mul {x J t : ℝ} (hx : 0 ≤ x) (h : x ≤ J ^ 11) (hIndexJ : 1 ≤ J)
    (ht : Real.log J ≤ t) :
    Real.log x ≤ 11 * t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg hIndexJ).trans ht
  · calc Real.log x ≤ Real.log (J ^ 11) := Real.log_le_log hx h
      _ = 11 * Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11 * t := by linarith

private theorem degree_cost_le_mul_fourth_pow {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t) (t1 : 1 ≤ t)
    (hTLeL : t ^ 6 ≤ l)
    (hK6 : 0 ≤ k) (hk : k ≤ 2 * l) (hNonnegR : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2)
    (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * l ^ 4 := by
  have t0 : 0 ≤ t := by linarith
  have hLNonneg6 : 0 ≤ l := le_trans (by positivity) hTLeL
  calc C * (k * R₀) ^ 2 * Real.log X ≤ C * (k * R₀) ^ 2 * (11 * t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hK6
        refine mul_le_mul_of_nonneg_right
            (mul_le_mul hk (pow_le_pow_left₀ hNonnegR hR 2) (by positivity) (by positivity)) t0
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = k * (l ^ 3 * t ^ 6) := by ring
    _ ≤ k * (l ^ 3 * l) := by gcongr
    _ = k * l ^ 4 := by ring

private theorem height_product_le_pow_eleven {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (hTLeL : t ^ 6 ≤ l) (hSixLeLam : 10 ^ 6 ≤ l)
    (hLamPowLe : l ^ 20 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (hK6 : 0 ≤ k) (hk : k ≤ 2 * l) (hNonnegR : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have hLNonneg6 : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) hTLeL
  have hkRadiusLe : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR hNonnegR (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have hCubeLeJ : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := hLamPowLe
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem log_height_le_exception_budget {t l J N : ℝ} (hTLeL : t ≤ l) (hSixLeLam : 10 ^ 6 ≤ l) (hLamPowLe : l ^ 20 ≤ J)
    (hLogJLe4 : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have hLNonneg6 : 0 < l := by linarith
  have hOneLeJ : 1 ≤ J := (one_le_pow₀ (by linarith)).trans hLamPowLe
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have hLogBound28 : Real.log J ≤ l := hLogJLe4.trans hTLeL
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right hLogBound28 (pow_nonneg hLNonneg6.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := hLamPowLe
    _ ≤ J ^ 9 := le_self_pow₀ hOneLeJ (by norm_num)
    _ ≤ N := hN

private theorem combined_exception_rate_le {l k : ℝ} (hSixLeLam : 10 ^ 6 ≤ l) (hK6 : 0 ≤ k) (hk : k ≤ 2 * l) :
    l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 ≤ 2 * l⁻¹ ^ 3 := by
  have hLNonneg6 : 0 < l := by linarith
  have x0 : 0 < l⁻¹ := inv_pos.2 hLNonneg6
  have x1 : l⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ hLNonneg6 (by norm_num)]; linarith
  have hkInvLeTwo : k * l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hLNonneg6]; linarith
  have hkInvNonneg : 0 ≤ k * l⁻¹ := by positivity
  have hx2 : l⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : l⁻¹ ^ 5 ≤ l⁻¹ ^ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹ ^ 5 = l⁻¹ ^ 3 * l⁻¹ ^ 2 by ring]
    linarith
  have a2 : l⁻¹ ^ 6 ≤ l⁻¹ ^ 5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 =
        l⁻¹ ^ 5 + (k * l⁻¹) ^ 2 * l⁻¹ ^ 5 + (k * l⁻¹) * l⁻¹ ^ 6 := by ring
    _ ≤ l⁻¹ ^ 5 + 2 ^ 2 * l⁻¹ ^ 5 + 2 * l⁻¹ ^ 6 := by gcongr
    _ ≤ 2 * l⁻¹ ^ 3 := by linarith [pow_pos x0 3]

private theorem norm_sq_le_sub_energy_add_error {nu r Y normSq3 Ψ l t k : ℝ} (hNuNonneg : 0 ≤ nu) (hLowerPos : 0 ≤ r) (hr : r ≤ nu + 2)
    (hu : nu ≤ 3 / 2 * l * t) (hk : l ≤ k) (hSixLeLam : 10 ^ 6 ≤ l) (hFourLeT : 4 ≤ t)
    (hPsiBound12 : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : normSq3 ≤ Y) : normSq3 ≤ nu ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have hLNonneg6 : 0 < l := by linarith
  have r2 : r ≤ 2 * l * t := by nlinarith
  have h1 : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l := div_le_div_of_nonneg_left (by positivity) hLNonneg6 hk
  have h2 : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ hLNonneg6]
    nlinarith [pow_le_pow_left₀ hLowerPos r2 2]
  have h3 : r ^ 2 ≤ nu ^ 2 + 4 * nu + 4 := by nlinarith
  have h4 : 4 * nu + 4 ≤ 7 * l * t ^ 2 := by nlinarith
  linarith

end EnergyStep

theorem energy_step (hFieldBound10 : sampledFiberAverageEstimate) (hPrimeParams : PrimeParameterBounds)
    (hScaleOk2 : ScaleBounds)
    (hBoxAverage : BoxAverageEstimate) : EnergyStep := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, hScaleBound, -⟩ := hScaleOk2 hs
  have hEncodingLower : (10 : ℝ) ^ 6 ≤ tOfScale s := (ArithmeticCore.Scale3.le_T_of_le_million le_rfl).trans ok.1
  have hExponentLower : 57 ≤ ArithmeticCore.Scale3.logT.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have hTLeL : tOfScale s ^ 57 ≤ s.lam := ok.pow_le_lam hExponentLower
  have hLamPowLe : s.lam ^ 530 ≤ s.J := ok.lam_pow_le_J ArithmeticCore.Scale3.logT.be_lower_bound
  have hLogJLe4 : Real.log s.J ≤ tOfScale s := ok.2.2.2
  have hC : 198 * C ≤ tOfScale s :=
    (ArithmeticCore.Scale3.le_T_of_le_mul (by linarith only [(inferInstance : ArithmeticCore.Scale3.Control C).le,
                                                (ArithmeticCore.Scale3.logT.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0 : 0 ≤ C := hA.nonneg
  have t1 : (1 : ℝ) ≤ tOfScale s := le_trans (by norm_num) hEncodingLower
  have hEncodingSixLeLam : tOfScale s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans hTLeL
  have hEncodingLeLam : tOfScale s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans hTLeL
  have hEncodingSqLeLam : tOfScale s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans hEncodingSixLeLam
  have t11 : 11 * tOfScale s ≤ s.lam := by nlinarith only [hEncodingSqLeLam, hEncodingLower, t1]
  have hSixLeLam : (10 : ℝ) ^ 6 ≤ s.lam := hEncodingLower.trans hEncodingLeLam
  have hLNonneg6 : 0 < s.lam := by linarith only [hSixLeLam]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [hSixLeLam]
  have hLamTwentyLeJ : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans hLamPowLe
  have hOneLeJ : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans hLamTwentyLeJ
  have hLamLeJ : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans hLamTwentyLeJ
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 20 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [hSixLeLam]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans hLamTwentyLeJ
  have hJLePowTen : s.J ≤ s.J ^ 10 := le_self_pow₀ hOneLeJ (by norm_num)
  have hNonnegR : 0 ≤ R := ForwardStep.IsRat.radius_nonneg3 st.rat
  obtain ⟨w, hCubeSignFinite, hwRat, hChartRowWeight, hwBound, hwApprox⟩ :=
      st.rat.discretize hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have hwIntegerStep : LocalModels.IsIntegerStep w R₀ := hR₀ ▸ EnergyStep.integer_step_of_discrete_bounded (by linarith only [hNonnegR]) hwRat
  have hFloorRadiusLe : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [hNonnegR])
  set g := (c.box i).g
  have hSmulIntegerStep : ∀ t, LocalModels.IsIntegerStep (g t • w) R₀ := fun t =>
    grid_bounded_one_iff_integer_step.1 ((action_preserves_bounds_and_grid (g t) (δ := 1)).2 (grid_bounded_one_iff_integer_step.2 hwIntegerStep))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have hLamLeK : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one hLNonneg6.le).le.trans (by linarith only [l1])
  have hK6 : 0 < k := by exact_mod_cast hLNonneg6.trans_le hLamLeK
  have hKmLower : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have hKmUpper : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans hJLePowTen)
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at hKmLower
      push_cast at hKmLower
      linarith only [hKmLower, pow_pos (by linarith only [hOneLeJ] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, hWitness, hE2, hPairAux, hBounds, hPsiBound12⟩ :=
      hFieldBound10 (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := norm2 w) hK6 m0 hSmulIntegerStep (fun t => EnergyStep.norm_from_zero_renaming_smul _ _)
  have hvInjective : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.pairwise_first_rows_independent hab (by simp [hE2, intMatrixCast, h])
  have hOneLeKm : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hK6.ne' m0.ne')
  set Z := EnergyStep.translationIntegralSupportData E v (k * m') hE2 (fun a => by rw [hPairAux]; exact hCubeSignFinite.actOn _)
      (fun a => (hWitness a).2) hOneLeKm with hZDef
  have incidentLineFiber : Z.IsAdapted (intPairToRat (0, 1)) := ⟨by simp [intPairToRat], fun a => by
    have := (hWitness a).1
    simp [Z, EnergyStep.translationIntegralSupportData, LocalModels.Data2.formValue, hE2, intMatrixCast, intPairToRat]
    omega⟩
  have hLamEncodingSqLower : 2 ≤ s.lam * tOfScale s ^ 2 :=
    le_trans (by linarith only [hSixLeLam]) (le_mul_of_one_le_right hLNonneg6.le (one_le_pow₀ t1))
  have hRadiusUpper : (R₀ : ℝ) ≤ 3 * s.lam * tOfScale s ^ 2 := by linarith only [hFloorRadiusLe, hR, hLamEncodingSqLower]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact hKmUpper
  have hX := EnergyStep.height_product_le_pow_eleven t1 hEncodingSixLeLam hSixLeLam hLamTwentyLeJ hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) hRadiusUpper
  have hEnergyAux := EnergyStep.log_le_eleven_mul (by positivity) hX hOneLeJ hLogJLe4
  have hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * s.lam ^ 4 :=
    EnergyStep.degree_cost_le_mul_fourth_pow C0 hC t1 hEncodingSixLeLam (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) hRadiusUpper hEnergyAux
  have hTotalRadiusEq : (Z.totalRadius : ℝ) = k * R₀ := by simp [LocalModels.Data2.totalRadius, Z, EnergyStep.translationIntegralSupportData, hBounds]
  obtain ⟨meanWitness, mean'⟩ := EnergyStep.centered_fiber_rat_and_first_moment hA hK6 Z incidentLineFiber (fun a => hBounds a) (B := B) (L := s.lam ^ 4)
      (μ := w.firstMoment)
    (fun a => by show d.D (E.z a) ≤ B; rw [hPairAux]; exact (d.D_actOn _ hCubeSignFinite).trans_le hChartRowWeight)
    (fun a => by show (E.z a).firstMoment = w.firstMoment; rw [hPairAux]; exact (smul_preserves_law_moment _ _).2)
        (by linarith only [hwApprox]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.eval2 (intPairToRat (0, 1)) with hy
  have hTotalRadiusLe : (Z.totalRadius : ℝ) ≤ s.lam ^ 5 := by
    rw [hTotalRadiusEq]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * tOfScale s ^ 2) :=
          mul_le_mul hku hRadiusUpper (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * tOfScale s ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 * s.lam := by
          gcongr
          linarith only [hSixLeLam]
      _ = s.lam ^ 4 := by ring
      _ ≤ s.lam ^ 5 := pow_le_pow_right₀ l1 (by norm_num)
  have hLogRadiusLe : Real.log (2 * Z.H * Z.totalRadius) ≤ s.lam ^ 5 := by
    rw [hTotalRadiusEq]
    exact hEnergyAux.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have hSumDLe : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [hPairAux]; exact (d.D_actOn _ hCubeSignFinite).trans_le hChartRowWeight
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ hOneLeJ (by norm_num)
  have hScaleApprox := ArithmeticCore.Scale3.eventually_scale_iff.1 (ArithmeticCore.Scale3.reduction_genericFiber_close (C₀ := 10) hA le_rfl 5
    (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))) s ok Z hTotalRadiusLe hLogRadiusLe hSumDLe
  have hScaleAux := ArithmeticCore.Scale3.eventually_scale_iff.1 (ArithmeticCore.Scale3.eventually_J_pow_nine_le_primeCount (C₀ := 10) le_rfl) s ok
  have hvUpper : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (hWitness a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans hKmUpper
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, hSixLeLam]
      _ = s.J ^ 11 := by ring
  have hLogPowLe : 2 * Real.log (s.J ^ 11) ≤ s.invLambdaPow 7 * goodPrimeCount 10 s.J :=
    EnergyStep.log_height_le_exception_budget hEncodingLeLam hSixLeLam hLamTwentyLeJ hLogJLe4 hScaleAux
  have hPrimeCountAux := EnergyStep.most_primes_separate_nodes (C₀ := 10) (J := s.J) hvInjective (fun a => (hWitness a).1) hvUpper hLogPowLe
    (by unfold Sc.invLambdaPow; exact pow_nonneg (inv_nonneg.2 hLNonneg6.le) _)
  have good := (st.good.conj2 hScaleApprox).conj2 hPrimeCountAux
  have hε : ς + s.invLambdaPow 5 + (k * k + k) * s.invLambdaPow 7 ≤ ς + 2 * s.invLambdaPow 3 := by
    have := EnergyStep.combined_exception_rate_le hSixLeLam (Nat.cast_nonneg k) hku
    unfold Sc.invLambdaPow
    linarith only [this]
  set Q : PrimeInDyadicInterval 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ RationalPairAbove (T.low p) c I δ (uo p) with hQ
  set fibreAverage : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • fiberInterpInt (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with hQCase

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.supportFiltration.eval2 ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 :=
          ⟨_, rfl⟩
  have hPsiUpper : Ψ ≤ norm2 w ^ 2 - norm2 ((k : ℝ≥0)⁻¹ • E.supportFiltration.eval2 (0, 1)) ^ 2 + 4 * norm2 w ^ 2 / k := by
    rw [hΨ]; exact hPsiBound12
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have hInvLamPowLeHalf : s.invLambdaPow 5 ≤ 1 / 2 := by
    unfold Sc.invLambdaPow
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), hSixLeLam]
  have hInvLamPowNonneg : 0 ≤ s.invLambdaPow 5 := by unfold Sc.invLambdaPow; exact pow_nonneg (inv_nonneg.2 hLNonneg6.le) _
  have hInvKLeOne : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hK6)
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hK6
  have hPrimeDistCondition : ∀ p : PrimeInDyadicInterval 10 s.J, ((dist (A.reduceFiltration p.1 u) ((𝒮 p).pushforward (uo p)) ≤ e ∧
      RationalPairAbove (T.low p) c I δ (uo p)) ∧
      (∀ E' : LocalModels.Data2 (A.res p.1).M k, Z.IsReduction p.1 E' → ∀ x : ℤ × ℤ, E'.IsAdapted (x.1, x.2) →
        dist (A.reduceFiltration p.1 (Z.eval2 (intPairToRat x))) (E'.eval2 (x.1, x.2)) ≤ s.invLambdaPow 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.reduceFiltration p.1 y.centerByFirstMoment) ((𝒮 p).pushforward (fibreAverage p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      EnergyStep.cast_injective_of_not_dvd_sub (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := EnergyStep.translationData (M := (A.res P).M) v hc (fun a => A.reduceFiltration P (E.z a)) E.R
      (fun a => ArithmeticModel.bounded_by_reduce _ (E.int a)) with hRenamed
    have hCompatible : Z.IsReduction P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have hDistLeTwoAddE : dist (A.reduceFiltration P w) ((𝒮 p).pushforward (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.reduceFiltration P u) _).trans
          (add_le_add ((lipschitz_reduce P w u).trans (by linarith only [hwBound])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.reduceFiltration P y.centerByFirstMoment) (A.reduceFiltration P y) ≤ 2 := by
        refine (lipschitz_reduce P _ _).trans ?_
        rw [show y.centerByFirstMoment = y.translate2 (-y.firstMoment) from rfl, Filtration2.dist_translate_self (mass_sub_eq_one A),
            abs_neg, mean']
        linarith only [hwApprox]
      have hEAtZero : E'.IsAdapted (((0 : ℤ) : AlgebraicClosure (ZMod P)),
          ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        EnergyStep.translation_data_adapted _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' hCompatible (0, 1) hEAtZero
      have f2 := EnergyStep.fiber_zero_dist_le_sum (𝒮 p) hc (fun a => A.reduceFiltration P (E.z a)) E.R
        (fun a => ArithmeticModel.bounded_by_reduce _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have hSumDistLe : ∑ a, dist (A.reduceFiltration P (E.z a)) ((𝒮 p).pushforward (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.reduceFiltration P (E.z a)) ((𝒮 p).pushforward (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [hPairAux, reduce_smul_action, TowerTransport.pushforward_group_smul, _root_.dist_smul]
          exact hDistLeTwoAddE
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.reduceFiltration P y) ((𝒮 p).pushforward (fibreAverage p)) ≤ s.invLambdaPow 5 + (2 + e) := by
        simp only [hQCase, hq, ↓reduceIte]
        rw [TowerTransport.pushforward_smul, hy, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans hSumDistLe))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [hOneLeK])]
        linarith only [this, mul_nonneg (sub_nonneg.2 hOneLeK) hInvLamPowNonneg]
      linarith only [dist_triangle (A.reduceFiltration P y.centerByFirstMoment) (A.reduceFiltration P y) ((𝒮 p).pushforward (fibreAverage p)), e1, e2, hInvLamPowLeHalf]
    · have hEightKLeP : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, hSixLeLam]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ hOneLeJ (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, hKmLower]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : algClosureZMod P) ≠ ((v a : ℕ) : algClosureZMod P)) →
          dist (A.reduceFiltration P ((k : ℝ≥0)⁻¹ • E.supportFiltration.eval2 ((x : ℚ), 1)))
              ((k : ℝ≥0)⁻¹ • E'.supportFiltration.eval2 ((x : algClosureZMod P), 1)) ≤
            s.invLambdaPow 5 := fun x hx => by
        have hAdaptedX : E.IsAdapted ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [LocalModels.Data2.formValue, hE2] at h
          simp [intMatrixCast] at h
          have : x = v a := by exact_mod_cast
                                 (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have hEAtX : E'.IsAdapted ((((x : ℤ)) : AlgebraicClosure (ZMod P)),
            ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          EnergyStep.translation_data_adapted _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' hCompatible ((x : ℤ), 1) hEAtX
        have hAdaptedCast := hEAtX
        rw [Int.cast_natCast, Int.cast_one] at hAdaptedCast
        simp only [intPairToRat, Int.cast_natCast, Int.cast_one] at f
        rw [E.supportFiltration_eval_of_adapted hAdaptedX, E'.supportFiltration_eval_of_adapted hAdaptedCast, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul]
        exact (mul_le_of_le_one_left dist_nonneg hInvKLeOne).trans f
      have mv := ForwardStep.prime_orbit_displacement_le P (m := k * m' - 1) hEightKLeP h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.supportFiltration.eval2 (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.supportFiltration.eval2 (x, 1))
        (fun a => ((v a : ℕ) : algClosureZMod P)) hξ
      have hTelescope := EnergyStep.expect_fin_congr_card hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.supportFiltration.eval2 (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have hMoveBound : dist (g P • A.reduceFiltration P w) (A.reduceFiltration P w) ≤ 3 * √Ψ + 2 * s.invLambdaPow 5 := by
        rw [hΨ, ← hTelescope]
        exact mv
      rw [← TowerTransport.dist_pushforward (𝒮 p), TowerTransport.pushforward_group_smul]
      have t1 : dist (g P • (𝒮 p).pushforward (uo p)) (g P • A.reduceFiltration P w) ≤ 2 + e := by
        rw [_root_.dist_smul, dist_comm]
        exact hDistLeTwoAddE
      linarith only [dist_triangle4 (g P • (𝒮 p).pushforward (uo p)) (g P • A.reduceFiltration P w) (A.reduceFiltration P w)
          ((𝒮 p).pushforward (uo p)),
        dist_comm (A.reduceFiltration P w) ((𝒮 p).pushforward (uo p)), t1, hMoveBound, hDistLeTwoAddE, hInvLamPowLeHalf]
  set I' := insert (c.name n) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.budget]⟩
  have hSizeDecay : ∀ j < n, ((size n s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (size n s j : ℕ) := fun j hj => by
    have e : 3 * n + 51 - j = (3 * n + 51 - (j + 1)) + 1 := by omega
    simp only [size]
    rw [e]
    have := hScaleBound (3 * n + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.budget n 10 (3 * n + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have hSizeGeTwo : ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.budget]
  have hmem : ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [hLamLeK, hSixLeLam])
  have hlk : (s.lambdaNNReal : ℝ) ≤ k := by rw [Sc.lambdaNNReal, Real.coe_toNNReal _ hLNonneg6.le]; exact hLamLeK
  have hVLePow : ∀ a, (v a : ℝ) ≤ s.J ^ 40 :=
      fun a => (hvUpper a).trans (pow_le_pow_right₀ hOneLeJ (by norm_num))
  have hWitnessSpec : ∀ p, Q p → Invariant2 (restrictTo I') (fibreAverage p) ∧ RationalPairAbove (T.low p) c I' (δ + 2) (fibreAverage p) := fun p hq => by
    simp only [hQCase, hq, ↓reduceIte]
    have num := hPrimeParams hs p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      EnergyStep.cast_injective_of_not_dvd_sub (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact hBoxAverage (T.low p) c i v num.1 num.2.1 hSizeDecay hSizeGeTwo le_rfl hmem
      ((st.fix p).mono (SupportedStabilizerProjections.restrict_determinedBy_of_subset sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (SupportedStabilizerProjections.restrict_determinedBy_of_subset sub))) h3 hlk
          hVLePow hinj
  have hnorm : norm2 y.centerByFirstMoment ^ 2 ≤ norm2 u ^ 2 - Ψ + 23 * s.lam * tOfScale s ^ 2 := by
    have hy0 : norm2 y.centerByFirstMoment ^ 2 ≤ norm2 y ^ 2 := by
      rw [Filtration2.normOf_centerByFirstMoment_sq (mass_sub_eq_one A)]
      linarith only [sq_nonneg y.firstMoment]
    have hDiscrZeroOne : intPairToRat (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [intPairToRat]
    have hYEq : y = (k : ℝ≥0)⁻¹ • E.supportFiltration.eval2 (0, 1) := by
      rw [hy, hDiscrZeroOne, E.supportFiltration_eval_of_adapted (hDiscrZeroOne ▸ incidentLineFiber)]
      rfl
    have hr : norm2 w ≤ norm2 u + 2 := by
      unfold norm2
      linarith only [dist_triangle w u 0, hwBound]
    rw [← hYEq] at hPsiUpper
    exact EnergyStep.norm_sq_le_sub_energy_add_error (normOf_nonneg u) (normOf_nonneg w) hr hu hLamLeK hSixLeLam
        (by linarith only [hEncodingLower]) hPsiUpper hy0
  refine ⟨Ψ, y.centerByFirstMoment, fibreAverage, ⟨meanWitness.mono (by linarith only [hFloorRadiusLe]) le_rfl, fun j hj =>
      Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(hPrimeDistCondition p hp).2.1, (hWitnessSpec p (hPrimeDistCondition p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (hPrimeDistCondition p hp).2.2⟩
  by_cases hq : Q p
  · exact (hWitnessSpec p hq).1
  · simp only [hQCase, hq, ↓reduceIte]
    exact fun h _ => action_zero h

end ArithmeticCore.E.Admissible9
