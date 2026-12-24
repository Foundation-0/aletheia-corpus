/- Reading edition
Establishes fiber-sum regularity, Vandermonde polynomial interpolation, and Laurent-series
pole identities to prove that weight-zero holomorphic functions on one-dimensional covers
are spanned by an explicit differential basis with an L² Gram matrix.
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


namespace weight_zero_basis_gram_exists

variable {Y : Type} [TopologicalSpace Y]

def up (Q : MvPolynomial (Fin 1) ℂ) : ℂ[X] := MvPolynomial.aeval (fun _ => (X : ℂ[X])) Q


lemma eval_eq_up_eval (Q : MvPolynomial (Fin 1) ℂ) (ξ : ComplexVec 1) :
    MvPolynomial.eval ξ Q = (up Q).eval (ξ 0) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [up]
  | add p q hp hq => rw [map_add, hp, hq]; simp [up]
  | mul_X p i hp =>
    simp only [up, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      MvPolynomial.eval_X] at *
    rw [hp, Subsingleton.elim i 0]


lemma up_ne_zero {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) : up Q ≠ 0 := by
  intro h0
  apply hQ
  apply MvPolynomial.funext
  intro ξ
  rw [eval_eq_up_eval, h0]
  simp


lemma eventually_cofinite_eval_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : ∀ᶠ T in cofinite, P.eval T ≠ 0 := by
  rw [Filter.eventually_cofinite]
  simpa using Polynomial.finite_setOfPred_isRoot hP


lemma ae_eval_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : ∀ᵐ T : ℂ, P.eval T ≠ 0 := by
  rw [ae_iff]
  have h1 := (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume
  simpa [Polynomial.IsRoot] using h1


lemma eventually_cofinite_mvEval_ne_zero {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ T in cofinite, MvPolynomial.eval (fun _ => T) Q ≠ 0 := by
  filter_upwards [eventually_cofinite_eval_ne_zero (up_ne_zero hQ)] with T hT
  rwa [eval_eq_up_eval]


omit [TopologicalSpace Y] in
lemma mass_eq_lintegral_fiber_sum (F : BranchedDomain Y 1) (G : Y → ℝ≥0∞) :
    F.mass2 G = ∫⁻ T : ℂ, ∑' y : F.stableLead (fun _ => T), G y := by
  have hp := (volume_preserving_funUnique (Fin 1) ℂ).symm
  have h1 := lintegral_map_equiv (μ := (volume : Measure ℂ))
    (fun ξ : Fin 1 → ℂ => ∑' y : F.stableLead ξ, G y) (MeasurableEquiv.funUnique (Fin 1) ℂ).symm
  rw [hp.map_eq] at h1
  unfold BranchedDomain.mass2
  exact h1


lemma differential_mass_eq_mass_norm_sq (F : BranchedDomain Y 1) (hF : F.IsFiniteCover) {A : Subalgebra ℂ ℂ⸨X⸩} (φ b : A)
    (x : Y → A →ₐ[ℂ] ℂ) (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.stableLead T) (algHomFiber φ (T 0)))
    (P : ℂ[X]) (hP : P ≠ 0) (G : Y → ℂ)
    (hG : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → G y = x y b / P.eval (F.p y 0)) :
    differentialNormSq φ b P = F.mass2 fun y => ‖G y‖ₑ ^ 2 := by
  have hΔ : ∀ᵐ T : ℂ, MvPolynomial.eval (fun _ => T) F.Δ ≠ 0 := by
    filter_upwards [ae_eval_ne_zero (up_ne_zero hF.1)] with T hT
    rwa [eval_eq_up_eval]
  rw [mass_eq_lintegral_fiber_sum]
  unfold differentialNormSq
  refine lintegral_congr_ae ?_
  filter_upwards [hΔ, ae_eval_ne_zero hP] with T hT hPLe
  have hb := hx _ hT
  refine ((hb.equiv x).tsum_eq (fun w : algHomFiber φ T => ‖w.1 b / P.eval T‖ₑ ^ 2)).symm.trans
    (tsum_congr fun y => ?_)
  have hy := y.2
  have hpy : F.p y 0 = T := congrFun (hy.2 : F.p y.1 = fun _ => T) 0
  rw [hG y.1 hy.1 (by rw [hpy]; exact hPLe), hpy]
  rfl


lemma deriv_ne_zero_of_isMonicPole {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : IsMonicPole k y) : laurentDerivative y ≠ 0 := by
  intro h0
  have h1 := LaurentSeries.derivative_iterate_coeff (R := ℂ) 1 y (-(k : ℤ) - 1)
  simp only [Function.iterate_one] at h1
  have h2 : laurentDerivative y = LaurentSeries.derivative ℂ y := rfl
  rw [← h2, h0] at h1
  have h4 : -(k : ℤ) - 1 + ((1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
  rw [h4, hy.1] at h1
  simp only [descPochhammer_one, Polynomial.smeval_X, HahnSeries.coeff_zero] at h1
  have hk' : (-(k : ℤ)) ≠ 0 := by omega
  have h3 : ((-(k : ℤ)) • (1 : ℂ)) ≠ 0 := by
    rw [zsmul_eq_mul, mul_one]; exact_mod_cast hk'
  apply h3
  convert h1.symm using 2
  simp


lemma order_neg_of_isMonicPole {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : IsMonicPole k y) : y.order < 0 := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have h2 := HahnSeries.order_le_of_coeff_ne_zero h1
  omega

lemma algHom_aeval_eq_eval2 {A : Subalgebra ℂ ℂ⸨X⸩} (w : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) :
    w (aeval φ q) = q.eval (w φ) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

lemma normSq_nonneg6 {n : ℕ} (ξ : ComplexVec n) : 0 ≤ normSq2 ξ := by
  unfold normSq2
  positivity

lemma exists_norm_eval_bound_total_degree {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ξ : ComplexVec n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + normSq2 ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h0 := normSq_nonneg6 ξ
  have h1 : 1 ≤ 1 + normSq2 ξ := le_add_of_nonneg_right h0
  have hi : ∀ i, ‖ξ i‖ ≤ 1 + normSq2 ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ normSq2 ξ := by
      unfold normSq2
      exact Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ = ∏ i ∈ d.support, ‖ξ i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, (1 + normSq2 ξ) ^ d i := by
        gcongr with i
        exact hi i
    _ = (1 + normSq2 ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + normSq2 ξ) ^ Q.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

lemma polyGrowth_of_weighted_bound {n : ℕ} (U : BranchedDomain Y n) (f : Y → ℂ) (E c : ℕ) (hf : U.IsRegularAlong f)
    (hb : (fun y => MvPolynomial.eval (U.p y) U.Δ ^ E * f y) ∈ U.boundedStepPoints ((c : ℝ) • U.α)) :
    U.IsRegularFunction f := by
  obtain ⟨-, -, C0, hC0Spec⟩ := hb
  obtain ⟨K, hK0, hK⟩ := exists_norm_eval_bound_total_degree U.Δ
  refine ⟨hf, E + c, K ^ c * (1 + max C0 0), fun y hy => ?_⟩
  have hNormSqNonneg := normSq_nonneg6 (U.p y)
  have hX1 : 1 ≤ 1 + normSq2 (U.p y) := le_add_of_nonneg_right hNormSqNonneg
  have hExpEq : Real.exp (((c : ℝ) • U.α) y) = (1 + normSq2 (U.p y)) ^ c := by
    simp only [Pi.smul_apply, smul_eq_mul, BranchedDomain.α]
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h1 := hC0Spec y hy
  rw [hExpEq] at h1
  have hOneLePow : 1 ≤ (1 + normSq2 (U.p y)) ^ c := one_le_pow₀ hX1
  have hCMax := le_max_right C0 0
  have hM1 := le_max_left C0 0
  have ht : ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ ≤ (1 + max C0 0) * (1 + normSq2 (U.p y)) ^ c := by
    set t := ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖
    have htNonneg : 0 ≤ t := norm_nonneg _
    by_cases h : t ≤ 1
    · nlinarith
    · have h' := not_le.mp h
      nlinarith
  have hD : ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c ≤
      K ^ c * (1 + normSq2 (U.p y)) ^ (U.Δ.totalDegree * c) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK _) c
  have hDegBound : U.Δ.totalDegree * c + c ≤ (E + c) * (U.Δ.totalDegree + 1) := by
    nlinarith [Nat.zero_le (E * U.Δ.totalDegree), Nat.zero_le E]
  calc ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ (E + c) * ‖f y‖
        = ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c * ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ := by
          rw [norm_mul, norm_pow]; ring
    _ ≤ (K ^ c * (1 + normSq2 (U.p y)) ^ (U.Δ.totalDegree * c)) *
          ((1 + max C0 0) * (1 + normSq2 (U.p y)) ^ c) :=
        mul_le_mul hD ht (norm_nonneg _) (by positivity)
    _ = K ^ c * (1 + max C0 0) * (1 + normSq2 (U.p y)) ^ (U.Δ.totalDegree * c + c) := by ring
    _ ≤ K ^ c * (1 + max C0 0) * (1 + normSq2 (U.p y)) ^ ((E + c) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hDegBound) (by positivity)

lemma regular_pow (hl : BoxEstimates) {n : ℕ} (U : BranchedDomain Y n) (hU : U.IsFiniteCover) (f : Y → ℂ)
    (hf : U.IsRegularFunction f) (j : ℕ) : U.IsRegularFunction fun y => f y ^ j := by
  have hm := hl.hData27 n Y U hU
  induction j with
  | zero => exact hm.2.2.1 _ _ (hm.1 1) (fun y _ => by simp)
  | succ j ih => exact hm.2.2.1 _ _ (hm.2.1 _ _ ih hf).2 (fun y _ => by simp [pow_succ])

lemma isHolomorphic_sum_mul {n : ℕ} (U : BranchedDomain Y n) {ι : Type} [Fintype ι] (h : ι → Y → ℂ) (c : ι → ℂ)
    (hh : ∀ i, U.IsRegularAlong (h i)) : U.IsRegularAlong fun y => ∑ i, c i * h i y := by
  intro O σ hs
  have e : (fun y => ∑ i, c i * h i y) ∘ σ = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  exact DifferentiableOn.fun_sum (fun i _ => ((hh i) O σ hs).const_mul (c i))

lemma isHolomorphic_fiber_finsum (hl : BoxEstimates) {n : ℕ} (U : BranchedDomain Y n) (hU : U.IsFiniteCover) (h : Y → ℂ)
    (hh : U.IsRegularAlong h) : U.IsRegularAlong fun y => ∑ᶠ y' ∈ U.stableLead (U.p y), h y' := by
  have hs := hl.hAddition3 n Y U hU
  intro O σ hσ
  obtain ⟨hO, -, hInter⟩ := hσ
  intro hXi hXiNeZero
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO hXi hXiNeZero
  have hΔ : ∀ ξ ∈ ball hXi r, MvPolynomial.eval ξ U.Δ ≠ 0 := fun ξ hξ => by
    have h1 := hU.2.1 _ (hInter ξ (hball hξ)).1
    rwa [(hInter ξ (hball hξ)).2] at h1
  obtain ⟨τ, hτ, hbij⟩ := hs.2.2.1 (ball hXi r) isOpen_ball (convex_ball hXi r) hΔ
  have heq : EqOn (fun ξ => ∑ i, h (τ i ξ))
      ((fun y => ∑ᶠ y' ∈ U.stableLead (U.p y), h y') ∘ σ) (ball hXi r) := by
    intro ξ hξ
    simp only [Function.comp, (hInter ξ (hball hξ)).2]
    rw [← finsum_mem_eq_of_bijOn (fun i => τ i ξ) (hbij ξ hξ) (fun i _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hd : DifferentiableOn ℂ (fun ξ => ∑ i, h (τ i ξ)) (ball hXi r) :=
    DifferentiableOn.fun_sum fun i _ => hh _ _ (hτ i)
  exact ((hd.congr fun ξ hξ => (heq hξ).symm).differentiableAt
    (ball_mem_nhds hXi hr)).differentiableWithinAt

lemma polyGrowth_fiber_finsum (hl : BoxEstimates) {n : ℕ} (U : BranchedDomain Y n) (hU : U.IsFiniteCover) (h : Y → ℂ)
    (hh : U.IsRegularFunction h) : U.IsRegularFunction fun y => ∑ᶠ y' ∈ U.stableLead (U.p y), h y' := by
  have hs := hl.hAddition3 n Y U hU
  obtain ⟨hHolo, a, C, hb⟩ := hh
  refine ⟨isHolomorphic_fiber_finsum hl U hU h hHolo, a, U.indexWeight * max C 0, fun x hx => ?_⟩
  have hfin := hU.2.2.2 (U.p x)
  have hcard : hfin.toFinset.card = U.indexWeight := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hs.2.1 _ (hU.2.1 x hx)
  set B := (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1))
  have hn : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := pow_nonneg (by linarith) _
  show _ * ‖∑ᶠ y' ∈ U.stableLead (U.p x), h y'‖ ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖∑ y' ∈ hfin.toFinset, h y'‖
      ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ∑ y' ∈ hfin.toFinset, ‖h y'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ y' ∈ hfin.toFinset, ‖MvPolynomial.eval (U.p y') U.Δ‖ ^ a * ‖h y'‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' hy' => ?_
        rw [(hfin.mem_toFinset.1 hy').2]
    _ ≤ ∑ y' ∈ hfin.toFinset, max C 0 * B := by
        refine Finset.sum_le_sum fun y' hy' => ?_
        have hyMem := hfin.mem_toFinset.1 hy'
        have h1 := hb y' hyMem.1
        rw [hyMem.2] at h1 ⊢
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    _ = U.indexWeight * max C 0 * B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

lemma eq_on_domain_of_eq_off_roots (hl : BoxEstimates) (F : BranchedDomain Y 1) (hF : F.IsFiniteCover) (f g : Y → ℂ)
    (hf : F.IsRegularAlong f) (hg : F.IsRegularAlong g) (P : ℂ[X]) (hP : P ≠ 0)
    (h : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → f y = g y) : ∀ y ∈ F.Ω, f y = g y := by
  have hs := hl.hAddition3 1 Y F hF
  intro y hy
  have hopen : IsOpen {ξ : ComplexVec 1 | MvPolynomial.eval ξ F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (F.p y) (hF.2.1 y hy)
  obtain ⟨τ, hτ, hbij⟩ :=
    hs.2.2.1 (ball (F.p y) r) isOpen_ball (convex_ball _ r) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij (F.p y) (mem_ball_self hr)).surjOn
    (show y ∈ F.stableLead (F.p y) from ⟨hy, rfl⟩)
  have hcf : ContinuousOn (f ∘ τ i) (ball (F.p y) r) := (hf _ _ (hτ i)).continuousOn
  have hcg : ContinuousOn (g ∘ τ i) (ball (F.p y) r) := (hg _ _ (hτ i)).continuousOn
  let Z : Set (ComplexVec 1) := (fun ζ : ComplexVec 1 => ζ 0) ⁻¹' {T | P.IsRoot T}
  have hZFinite : Z.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hP).preimage fun a _ b _ hab => ?_
    funext j
    rw [Subsingleton.elim j 0]
    exact hab
  have hEqOn : EqOn (f ∘ τ i) (g ∘ τ i) (ball (F.p y) r ∩ Zᶜ) := fun ζ hζ => by
    have h1 := (hτ i).2.2 ζ hζ.1
    simp only [Function.comp]
    refine h _ h1.1 ?_
    rw [h1.2]
    exact hζ.2
  have hsub : ball (F.p y) r ⊆ closure (ball (F.p y) r ∩ Zᶜ) :=
    (hZFinite.countable.dense_compl ℂ).open_subset_closure_inter isOpen_ball
  have h2 := hEqOn.of_subset_closure hcf hcg inter_subset_left hsub (mem_ball_self hr)
  simpa [Function.comp, hi] using h2

lemma exists_polynomial_after_clearing_delta (hl : BoxEstimates) {n : ℕ} (U : BranchedDomain Y n) (hU : U.IsFiniteCover) (hIndexPos4 : 0 < U.indexWeight)
    (t : ComplexVec n → ℂ) (ht : U.IsRegularFunction fun y => t (U.p y)) :
    ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      MvPolynomial.eval ξ U.Δ ^ a * t ξ = MvPolynomial.eval ξ R := by
  obtain ⟨a, P, hP⟩ := (hl.hData27 n Y U hU).2.2.2.1 _ ht
  have hcard := (hl.hAddition3 n Y U hU).2.1
  refine ⟨a, MvPolynomial.C (-((U.indexWeight : ℂ)⁻¹)) * P.coeff (U.indexWeight - 1), fun ξ hξ => ?_⟩
  set w := MvPolynomial.eval ξ U.Δ ^ a * t ξ
  have hEvalPow : ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = (s - w) ^ U.indexWeight := by
    intro s
    rw [hP ξ hξ s, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    have h1 : ∀ y ∈ (hU.2.2.2 ξ).toFinset,
        s - MvPolynomial.eval ξ U.Δ ^ a * t (U.p y) = s - w := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      rw [hy.2]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, ← hcard ξ hξ,
      Set.ncard_eq_toFinset_card _ (hU.2.2.2 ξ)]
  have hMapEq : P.map (MvPolynomial.eval ξ) = (X + C (-w)) ^ U.indexWeight := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_map, hEvalPow, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_add_neg]
  have hCoeff := congrArg (fun q : ℂ[X] => q.coeff (U.indexWeight - 1)) hMapEq
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_add_C_pow] at hCoeff
  have hm : U.indexWeight - (U.indexWeight - 1) = 1 := by omega
  rw [hm, pow_one, Nat.choose_symm_of_eq_add (show U.indexWeight = (U.indexWeight - 1) + 1 by omega),
    Nat.choose_one_right] at hCoeff
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, hCoeff]
  have hd : (U.indexWeight : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hIndexPos4.ne'
  field_simp

lemma exists_common_disc_power {n : ℕ} {ι : Type} [Finite ι] (Δ : MvPolynomial (Fin n) ℂ) (t : ι → ComplexVec n → ℂ)
    (h : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ R) :
    ∃ (a : ℕ) (R : ι → MvPolynomial (Fin n) ℂ), ∀ i ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ (R i) := by
  choose a R hR using h
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup a, fun i => Δ ^ (Finset.univ.sup a - a i) * R i, fun i ξ hξ => ?_⟩
  have hle : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, ← hR i ξ hξ, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

lemma vandermonde_adjugate_mulVec {m : ℕ} (v w : Fin m → ℂ) (c : ℂ) :
    (Matrix.vandermonde v).mulVec
      ((c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).adjugate.mulVec
        (c • (Matrix.vandermonde v).transpose.mulVec w)) =
      (c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).det • w := by
  set V := Matrix.vandermonde v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  have key : V * (c • (V.transpose * V)).adjugate * (c • V.transpose) =
      (c • (V.transpose * V)).det • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.adjugate_smul, Matrix.adjugate_mul_distrib, Matrix.det_smul, Matrix.det_mul,
      Fintype.card_fin]
    have hc : c ^ (m - 1) * c = c ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    calc V * (c ^ (m - 1) • (V.adjugate * V.transpose.adjugate)) * (c • V.transpose)
        = (c ^ (m - 1) * c) • ((V * V.adjugate) * (V.transpose.adjugate * V.transpose)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          rw [mul_comm c]
      _ = _ := by
          rw [Matrix.mul_adjugate, Matrix.adjugate_mul, hc, smul_mul_smul_comm, Matrix.one_mul,
            smul_smul, Matrix.det_transpose]
  rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key, Matrix.smul_mulVec,
    Matrix.one_mulVec]

lemma exists_fiberwise_rational_interpolation (hl : BoxEstimates) (F : BranchedDomain Y 1) (hF : F.IsFiniteCover) (hIndexPos4 : 0 < F.indexWeight) (u f : Y → ℂ)
    (hu : F.IsRegularFunction u) (hf : F.IsRegularFunction f) :
    ∃ (P : MvPolynomial (Fin 1) ℂ) (N : ℕ → MvPolynomial (Fin 1) ℂ),
      (∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → InjOn u (F.stableLead ξ) → MvPolynomial.eval ξ P ≠ 0) ∧
      ∀ y ∈ F.Ω, f y * MvPolynomial.eval (F.p y) P =
        ∑ j ∈ Finset.range F.indexWeight, MvPolynomial.eval (F.p y) (N j) * u y ^ j := by
  have hML := hl.hData27 1 Y F hF
  have hChangeVars2 := hl.hAddition3 1 Y F hF
  let t : (Fin F.indexWeight × Fin F.indexWeight) ⊕ Fin F.indexWeight → ComplexVec 1 → ℂ := Sum.elim
    (fun indexPair6 ξ => ∑ᶠ y ∈ F.stableLead ξ, u y ^ ((indexPair6.1 : ℕ) + indexPair6.2))
    (fun j ξ => ∑ᶠ y ∈ F.stableLead ξ, f y * u y ^ (j : ℕ))
  have ht : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin 1) ℂ), ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 →
      MvPolynomial.eval ξ F.Δ ^ a * t i ξ = MvPolynomial.eval ξ R := by
    intro i
    apply exists_polynomial_after_clearing_delta hl F hF hIndexPos4
    rcases i with indexPair6 | j
    · exact polyGrowth_fiber_finsum hl F hF _ (regular_pow hl F hF u hu _)
    · exact polyGrowth_fiber_finsum hl F hF _ ((hML.2.1 f _ hf (regular_pow hl F hF u hu _)).2)
  obtain ⟨a, R, hR⟩ := exists_common_disc_power F.Δ t ht
  let matrix : Matrix (Fin F.indexWeight) (Fin F.indexWeight) (MvPolynomial (Fin 1) ℂ) :=
    Matrix.of fun i j => R (Sum.inl (i, j))
  let rhsVec : Fin F.indexWeight → MvPolynomial (Fin 1) ℂ := fun j => R (Sum.inr j)
  have enum : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∃ e : Fin F.indexWeight → Y, BijOn e univ (F.stableLead ξ) := by
    intro ξ hξ
    have hopen : IsOpen {ζ : ComplexVec 1 | MvPolynomial.eval ζ F.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
    obtain ⟨σ, -, hσ⟩ := hChangeVars2.2.2.1 (Metric.ball ξ r) Metric.isOpen_ball (convex_ball ξ r)
      (fun ζ hζ => hball hζ)
    exact ⟨fun i => σ i ξ, hσ ξ (Metric.mem_ball_self hr)⟩
  have hsum : ∀ ξ (e : Fin F.indexWeight → Y), BijOn e univ (F.stableLead ξ) → ∀ g : Y → ℂ,
      ∑ᶠ y ∈ F.stableLead ξ, g y = ∑ l, g (e l) := by
    intro ξ e he g
    rw [← finsum_mem_eq_of_bijOn e he (fun _ _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hBij : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∀ e : Fin F.indexWeight → Y, BijOn e univ (F.stableLead ξ) →
      matrix.map (MvPolynomial.eval ξ) = (MvPolynomial.eval ξ F.Δ ^ a) •
        ((Matrix.vandermonde fun l => u (e l)).transpose * Matrix.vandermonde fun l => u (e l)) ∧
      (fun j => MvPolynomial.eval ξ (rhsVec j)) = (MvPolynomial.eval ξ F.Δ ^ a) •
        (Matrix.vandermonde fun l => u (e l)).transpose.mulVec fun l => f (e l) := by
    intro ξ hξ e he
    constructor
    · ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, matrix, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inl, hsum ξ e he, pow_add]
    · ext j
      simp only [rhsVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inr, hsum ξ e he]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨matrix.det, fun j => if hj : j < F.indexWeight then (matrix.adjugate.mulVec rhsVec) ⟨j, hj⟩ else 0, ?_, ?_⟩
  · intro ξ hξ hinj
    obtain ⟨e, he⟩ := enum ξ hξ
    rw [RingHom.map_det, RingHom.mapMatrix_apply, (hBij ξ hξ e he).1, Matrix.det_smul,
      Matrix.det_mul, Matrix.det_transpose]
    have hInj : Function.Injective fun l => u (e l) := fun l1 otherIdx h12 =>
      he.injOn (mem_univ _) (mem_univ _)
        (hinj (he.mapsTo (mem_univ _)) (he.mapsTo (mem_univ _)) h12)
    have hV := (Matrix.det_vandermonde_ne_zero_iff).2 hInj
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hξ)) (mul_ne_zero hV hV)
  · intro y hy
    have hξ := hF.2.1 y hy
    obtain ⟨e, he⟩ := enum _ hξ
    obtain ⟨l, -, hl⟩ := he.surjOn (show y ∈ F.stableLead (F.p y) from ⟨hy, rfl⟩)
    obtain ⟨h1, h2⟩ := hBij _ hξ e he
    have hs := congrFun (vandermonde_adjugate_mulVec (fun l => u (e l)) (fun l => f (e l))
      (MvPolynomial.eval (F.p y) F.Δ ^ a)) l
    rw [← h1, ← h2] at hs
    have hN : ∀ j, MvPolynomial.eval (F.p y) ((matrix.adjugate.mulVec rhsVec) j) =
        ((matrix.map (MvPolynomial.eval (F.p y))).adjugate.mulVec
          fun j => MvPolynomial.eval (F.p y) (rhsVec j)) j := by
      intro j
      rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply (MvPolynomial.eval (F.p y)) matrix.adjugate,
        RingHom.map_adjugate]
      rfl
    rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true, Fin.eta, hN]
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.smul_apply,
      smul_eq_mul, hl] at hs
    rw [mul_comm, ← hs]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma algebraMap_complex_laurent_eq_C (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by
  show (HahnSeries.ofPowerSeries ℤ ℂ) (algebraMap ℂ (PowerSeries ℂ) c) = _
  simp [HahnSeries.ofPowerSeries_C]

lemma linearComb_mul_deriv_eq {g : ℕ} (C : SaturatedFiltration ℂ g) (φ : C.ring) (a : Fin g → C.ring) (D : ℂ[X])
    (ha : ∀ i, RepresentsDifferential φ (a i) D (gapDifferential C i)) (c : Fin g → ℂ) :
    ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * laurentDerivative φ.1 = (aeval φ D).1 * ∑ i, c i • gapDifferential C i := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, algebraMap_complex_laurent_eq_C]
  ring

lemma importedComplete (hl : BoxEstimates) (he : FieldArithmeticInputs) (hfl : FormRepresentationInput) (hfe : FiniteNormIffRegularForm) {g k : ℕ}
    (C : SaturatedFiltration ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) (F : BranchedDomain Y 1)
    (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ) (hV : C.IsStandard) (hIntClosed2 : IsIntegrallyClosed C.ring)
    (hk : 0 < k) (hφ : IsMonicPole k φ.1) (hf : IsMonicPole (k + 1) f.1)
    (ha : ∀ i, RepresentsDifferential φ (a i) D (gapDifferential C i)) (hF : F.IsFiniteCover)
    (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.stableLead T) (algHomFiber φ (T 0)))
    (hRegular57 : F.IsRegularFunction fun y => x y f)
    (hh : ∀ i, F.IsRegularAlong (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0))
    (u : Y → ℂ) (hu : u ∈ F.bergmanSpaceWithPotential 0) : ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, u y = ∑ i, c i * h i y := by
  rcases F.Ω.eq_empty_or_nonempty with hEmpty | ⟨yZero2, hy0⟩
  · exact ⟨0, fun y hy => by simp [hEmpty] at hy⟩
  have hChangeVars2 := hl.hAddition3 1 Y F hF
  have hxφ : ∀ y ∈ F.Ω, x y φ = F.p y 0 := fun y hy =>
    (hx _ (hF.2.1 y hy)).mapsTo (show y ∈ F.stableLead (F.p y) from ⟨hy, rfl⟩)
  have hcard : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → (F.stableLead T).ncard = F.indexWeight := hChangeVars2.2.1
  have hIndexPos4 : 0 < F.indexWeight := by
    rw [← hcard _ (hF.2.1 yZero2 hy0)]
    exact (Set.ncard_pos (hF.2.2.2 _)).2 ⟨yZero2, hy0, rfl⟩
  obtain ⟨E, c0, hPointwise⟩ := hl.pointwise 1 Y F (Fin 0) Fin.elim0 hF (fun i => Fin.elim0 i)
  have hb := hPointwise 0 (Submodule.zero_mem _) u hu
  rw [zero_add] at hb
  have hGoodU : F.IsRegularFunction u := polyGrowth_of_weighted_bound F u E c0 hu.1 hb
  obtain ⟨P, N, hPSpec, hPN⟩ := exists_fiberwise_rational_interpolation hl F hF hIndexPos4 (fun y => x y f) u hRegular57 hGoodU
  have hSeparable : HasGapCount C.ring g := he.coordinates3.1 g C hV
  obtain ⟨-, ⟨cc, hcc, -⟩, -, hsep⟩ := he.equationData C.ring g k φ f hSeparable hk hφ hf
  have hEventually := (hsep 0 (cc, Fin.elim0) hcc).1
  obtain ⟨tVal, hTBound, hSpecRest⟩ := (hEventually.and (eventually_cofinite_mvEval_ne_zero hF.1)).exists
  have hinj : InjOn (fun y => x y f) (F.stableLead (fun _ => tVal)) := by
    intro basePointY hy1 y2 hy2 h12
    have hBZero5 := hx _ hSpecRest
    exact hBZero5.injOn hy1 hy2 (((hsep 0 (cc, Fin.elim0) hcc).2 tVal).2.2 hTBound |>.injOn
      (hBZero5.mapsTo hy1) (hBZero5.mapsTo hy2) h12)
  have hEvalNeZero : MvPolynomial.eval (fun _ => tVal) P ≠ 0 := hPSpec _ hSpecRest hinj
  have hUpEvalNeZero : (up P).eval tVal ≠ 0 := by rwa [eval_eq_up_eval] at hEvalNeZero
  have hUpNeZero : up P ≠ 0 := fun h0 => hUpEvalNeZero (by simp [h0])
  let b : C.ring := ∑ j ∈ Finset.range F.indexWeight, aeval φ (up (N j)) * f ^ j
  have hxb : ∀ y ∈ F.Ω, x y b = u y * (up P).eval (F.p y 0) := by
    intro y hy
    simp only [b, map_sum, map_mul, map_pow, algHom_aeval_eq_eval2, hxφ y hy, ← eval_eq_up_eval]
    exact (hPN y hy).symm
  obtain ⟨basePointY, hy1⟩ : (F.stableLead (fun _ => tVal)).Nonempty := by
    rw [← Set.ncard_pos (hF.2.2.2 _), hcard _ hSpecRest]; exact hIndexPos4
  have hxP : x basePointY (aeval φ (up P)) = (up P).eval tVal := by
    rw [algHom_aeval_eq_eval2, hxφ basePointY hy1.1, hy1.2]
  have hAevalNeZero : (aeval φ (up P)).1 ≠ 0 := by
    intro h0
    have h1 : aeval φ (up P) = 0 := Subtype.ext h0
    rw [h1, map_zero] at hxP
    exact hUpEvalNeZero hxP.symm
  obtain ⟨ω, hOmega⟩ : ∃ ω : ℂ⸨X⸩, ω = b.1 * laurentDerivative φ.1 / (aeval φ (up P)).1 := ⟨_, rfl⟩
  have hrep : RepresentsDifferential φ b (up P) ω := ⟨hUpNeZero, by rw [hOmega]; field_simp⟩
  have hOrderLtTop : differentialNormSq φ b (up P) < ⊤ := by
    rw [differential_mass_eq_mass_norm_sq F hF φ b x hx (up P) hUpNeZero u (fun y hy hp => by
      rw [hxb y hy, mul_div_cancel_right₀ _ hp])]
    have h2 := hu.2.2
    simpa using h2
  have hω : ω ∈ forms2 C.ring := (hfe C.ring g k φ f b (up P) ω hSeparable hk hφ hf hIntClosed2 hrep).1 hOrderLtTop
  have hCoeffSpec7 := ((hfl g C hV).2.1 ω).1 hω
  let c : Fin g → ℂ := fun i => ω.coeff (nthGap C i - 1 : ℤ)
  have hDerivEq6 : b.1 * laurentDerivative φ.1 = (aeval φ (up P)).1 * ∑ i, c i • gapDifferential C i := by
    rw [hrep.2, ← hCoeffSpec7]
  have hd := deriv_ne_zero_of_isMonicPole hk φ.1 hφ
  refine ⟨c, ?_⟩
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    have hBZero5 : b = 0 := by
      apply Subtype.ext
      have h3 : b.1 * laurentDerivative φ.1 = 0 := by rw [hDerivEq6]; simp
      exact (mul_eq_zero.1 h3).resolve_right hd
    refine eq_on_domain_of_eq_off_roots hl F hF u _ hu.1 (isHolomorphic_sum_mul F h c fun i => (hh i).1) (up P) hUpNeZero ?_
    intro y hy hp
    have h4 := hxb y hy
    rw [hBZero5, map_zero] at h4
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (mul_eq_zero.1 h4.symm).resolve_right hp
  have hDMulEq : aeval φ D * b = aeval φ (up P) * ∑ i, c i • a i := by
    apply Subtype.ext
    apply mul_right_cancel₀ hd
    have e2 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * laurentDerivative φ.1 =
        (aeval φ D).1 * ∑ i, c i • gapDifferential C i := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
        ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, algebraMap_complex_laurent_eq_C]
      ring
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, mul_assoc, hDerivEq6, mul_assoc (aeval φ (up P)).1, e2]
    ring
  refine eq_on_domain_of_eq_off_roots hl F hF u _ hu.1 (isHolomorphic_sum_mul F h c fun i => (hh i).1) (up P * D)
    (mul_ne_zero hUpNeZero hD) ?_
  intro y hy hp
  rw [Polynomial.eval_mul] at hp
  have hp1 := left_ne_zero_of_mul hp
  have hp2 := right_ne_zero_of_mul hp
  have h5 := congrArg (x y) hDMulEq
  simp only [map_mul, map_sum, map_smul, smul_eq_mul, hxb y hy, algHom_aeval_eq_eval2, hxφ y hy] at h5
  simp only [(hh _).2 y hy, mul_div_assoc']
  rw [← Finset.sum_div, eq_div_iff hp2]
  apply mul_left_cancel₀ hp1
  linear_combination h5

end weight_zero_basis_gram_exists

theorem weight_zero_basis_gram_exists : FiberBasisOfFiniteNormCriterion := by
  intro hl he hfl hfe g k C φ f a D H Y _ F x h hV hIntClosed2 hk hφ hf ha hH hF hx hRegular57 hh
  refine ⟨hH.1, fun i => (hh i).1, weight_zero_basis_gram_exists.importedComplete hl he hfl hfe C φ f a D F x h hV hIntClosed2
    hk hφ hf ha hF hx hRegular57 hh, ?_⟩
  intro c
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    simp [BranchedDomain.mass2]
  have hrep : RepresentsDifferential φ (∑ i, c i • a i) D (∑ i, c i • gapDifferential C i) :=
    ⟨hD, weight_zero_basis_gram_exists.linearComb_mul_deriv_eq C φ a D ha c⟩
  rw [← hH.2 c φ (∑ i, c i • a i) D (weight_zero_basis_gram_exists.order_neg_of_isMonicPole hk _ hφ) hrep]
  symm
  refine weight_zero_basis_gram_exists.differential_mass_eq_mass_norm_sq F hF φ _ x hx D hrep.1 _ fun y hy _ => ?_
  simp only [map_sum, map_smul, smul_eq_mul, (hh _).2 y hy, Finset.sum_div, mul_div_assoc]

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
