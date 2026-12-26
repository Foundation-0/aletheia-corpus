/- Reading edition
Shows theta constants are analytic in exponential coordinates and combines this with germ
counting and cone decompositions to prove counting implies analytic arcs for theta-defined
subvarieties.
-/

import P.Siegel.S.SiegelThetaAndLieDomainFoundations
import P.Siegel.S.SiegelGermCountingReduction
import P.Siegel.G.GaussianThetaSeriesAnalyticity

set_option autoImplicit false

noncomputable section
namespace Siegel2.Count2
open Matrix Complex flagWeightsSatisfy

variable {g : ℕ}

theorem projector_mul_eq_zero_iff {n : Type} (τ : CoordinateFamily g) (Z : Matrix (SymplecticIndex g) n ℂ) : periodGraphQuotient τ * Z = 0 ↔ periodMatrix3 τ * Z = 0 := by
  have e1 : periodMatrix3 τ = fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) * periodGraphQuotient τ := by
    simp [periodMatrix3, periodGraphQuotient, fromRows_mul_fromCols]
  have e2 : periodGraphQuotient τ = fromCols (1 : CoordinateFamily g) (0 : CoordinateFamily g) * periodMatrix3 τ := by
    simp [periodMatrix3, periodGraphQuotient, fromCols_mul_fromBlocks]
  exact ⟨fun h => by rw [e1, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h => by rw [e2, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem mul_complement_eq_zero_iff {n : Type} (τ : CoordinateFamily g) (Z : Matrix n (SymplecticIndex g) ℂ) :
    Z * periodGraphInclusion τ = 0 ↔ Z * (1 - periodMatrix3 τ) = 0 := by
  have e0 : 1 - periodMatrix3 τ = fromBlocks 0 τ 0 1 := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one, periodMatrix3, fromBlocks_add]
    simp
  have e1 : 1 - periodMatrix3 τ = periodGraphInclusion τ * fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g) := by
    rw [e0, periodGraphInclusion, fromRows_mul_fromCols]
    simp
  have e2 : periodGraphInclusion τ = (1 - periodMatrix3 τ) * fromRows (0 : CoordinateFamily g) (1 : CoordinateFamily g) := by
    rw [e0, periodGraphInclusion, fromBlocks_mul_fromRows]
    simp
  exact ⟨fun h => by rw [e1, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h => by rw [e2, ← Matrix.mul_assoc, h, Matrix.zero_mul]⟩

theorem preservesPeriodFlag_iff (v : TensorMatrix g ℂ) (τ : CoordinateFamily g) : PreservesPeriodFlag v τ ↔ PrimeFieldClosure2 (tensorApply2 fun e => v e.1 e.2) (periodMatrix3 τ) := by
  have h : ∀ Y : MatrixFamily g ℂ, periodGraphQuotient τ * Y * periodGraphInclusion τ = 0 ↔ periodMatrix3 τ * Y * (1 - periodMatrix3 τ) = 0 := fun Y => by
    rw [mul_complement_eq_zero_iff, Matrix.mul_assoc, projector_mul_eq_zero_iff, Matrix.mul_assoc]
  refine forall_congr' fun Y => ?_
  rw [h, h, projector_mul_eq_zero_iff, projector_mul_eq_zero_iff, mul_complement_eq_zero_iff, mul_complement_eq_zero_iff]
  rfl

theorem theta_constant_analytic_in_chart (ha : WronskianJacobianBound) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (i : LayeredIndex g M) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (expMap ζ) = thetaConstantAtLevel M (tau2 w ζ) i) ∧
      ∀ q ∈ closure (expMap '' {ζ | ActiveKeysBounded c (tau2 w ζ)}), AnalyticAt ℂ F q := by
  let a : Fin g → ℚ := fun j => -(((i (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((i (.inl j) : ℕ) : ℚ) / M
  obtain ⟨F, h1, h2⟩ := Siegel5.exists_analytic_theta_extension ha M hM w hw (fun j => ((i (.inr j) : ℕ) : ℤ))
    (fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ)) (fun n => by
      generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
      rw [ex, Complex.norm_exp]
      simp) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans (tsum_congr fun n => ?_), h2⟩
  simp only [ex, ← Complex.exp_add]
  congr 1
  simp only [a, b, dotProduct, sub_eq_add_neg]
  push_cast
  ring

theorem growth_function_of_reduced {c : ℝ} (hc : 0 < c) {τ : CoordinateFamily g} (h : IsReduced3 c τ) : Good c c⁻¹ (c * c) τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.1, fun a b => (h5 a b).trans (by norm_num), fun m => le_trans ?_ (h4 m),
    fun a => (τ a a).im, fun a => hc.trans_le (h2 a), fun a b => ?_, fun m => (h4 m).trans_eq ?_⟩
  · rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (h2 a) (sq_nonneg _)) hc.le
  · rw [le_inv_mul_iff₀ hc]
    exact h3 a b
  · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]

theorem preservesPeriodFlag_of_iff (d : TensorIndex2 g → ℂ) (τ : CoordinateFamily g) :
    PreservesPeriodFlag (Matrix.of fun x y => d (x, y)) τ ↔ PrimeFieldClosure2 (tensorApply2 d) (periodMatrix3 τ) := preservesPeriodFlag_iff _ _

theorem cancelsOnSteps_intCast_iff (v : TensorMatrix g ℤ) (τ : CoordinateFamily g) :
    PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) τ ↔ PrimeFieldClosure2 (tensorApply2 fun e => ((v e.1 e.2 : ℤ) : ℂ)) (periodMatrix3 τ) :=
  preservesPeriodFlag_iff _ _

theorem local_model_of_matrix_germ (Q : CoordinateFamily g → Prop) (v : TensorMatrix g ℤ) (p : CoordinateFamily g)
    (h : IsUniformizerLike (fun d τ => Q τ ∧ PrimeFieldClosure2 (tensorApply2 d) (periodMatrix3 τ)) (fun e => v e.1 e.2) p) :
    ∃ (τ : ℂ → CoordinateFamily g) (w : ℂ → TensorMatrix g ℂ),
      LocalModelGrowth τ ∧ IsHolomorphicAtIdentity (partitionEntropy w) ∧ τ 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t ∈ siegelProof g ∧ Q (τ t)) ∧ PreservesPeriodFlag (w t) (τ t) := by
  obtain ⟨τ, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have he : partitionEntropy (fun t => Matrix.of fun x y => d t (x, y)) = d := rfl
  refine ⟨τ, fun t => Matrix.of fun x y => d t (x, y),
    ⟨fun q => h1 q.1 q.2, fun t ht => ⟨(h7 t ht).1, (h7 t ht).2.1⟩, h5⟩, ?_, h3, ?_, ?_,
    fun t ht => ⟨⟨⟨(h7 t ht).1, (h7 t ht).2.1⟩, (h7 t ht).2.2.1⟩,
      (preservesPeriodFlag_of_iff (d t) (τ t)).2 (h7 t ht).2.2.2⟩⟩
  · rw [he]
    exact h2
  · ext x y
    exact congrFun h4 (x, y)
  · rw [he]
    intro j
    obtain ⟨H, hH, hz⟩ := h6 (j 0) (j 1)
    refine ⟨H, hH, fun t ht => ?_⟩
    have : (fun i => d t (j i)) = ![d t (j 0), d t (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact hz t ht

theorem theta_polynomial_analytic_in_chart (ha : WronskianJacobianBound) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (P : MvPolynomial (LayeredIndex g M) ℂ) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (expMap ζ) = MvPolynomial.eval (thetaConstantAtLevel M (tau2 w ζ)) P) ∧
      ∀ q ∈ closure (expMap '' {ζ | ActiveKeysBounded c (tau2 w ζ)}), AnalyticAt ℂ F q := by
  choose F h1 h2 using theta_constant_analytic_in_chart ha M hM w hw hc
  refine ⟨fun x => MvPolynomial.eval (fun j => F j x) P, fun ζ => ?_,
    fun q hq => analyticAt_eval_polynomial F q (fun j => h2 j q hq) _⟩
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun j => h1 j ζ)

theorem counting_theta_germs (h0 : GermCountingHypothesis) (hch : heightBound24) (ha : WronskianJacobianBound) (M : ℕ) (hM : 0 < M) {α : Type} [Fintype α]
    (β : Type) [Fintype β] (P : α → MvPolynomial (LayeredIndex g M) ℂ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (a : β → α → ℂ) (V : Set (CoordinateFamily g)),
      V = {τ ∈ siegelProof g | ∀ k, ∑ i, a k i * MvPolynomial.eval (thetaConstantAtLevel M τ) (P i) = 0} →
      ∀ (T : ℝ) (S : Finset (CoordinateFamily g)) (v : CoordinateFamily g → TensorMatrix g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ V ∧ IsReduced3 c p ∧ PreservesPeriodFlag ((v p).map (Int.cast : ℤ → ℂ)) p ∧
        ∀ a b, |(v p a b : ℝ)| ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → CoordinateFamily g) (w : ℂ → TensorMatrix g ℂ),
        LocalModelGrowth τ ∧ IsHolomorphicAtIdentity (partitionEntropy w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ PreservesPeriodFlag (w t) (τ t) := by
  obtain ⟨C, hC⟩ := germ_counting_on_growth_region h0 hch β (fun i τ => MvPolynomial.eval (thetaConstantAtLevel M τ) (P i)) hε (2 * M)
    (by omega) c⁻¹ hc (mul_pos hc hc)
    (fun K w hw i => theta_polynomial_analytic_in_chart ha M hM w hw (mul_pos hc hc) (P i))
  refine ⟨C, fun a V hV T S v hT hS hcard => ?_⟩
  have hV' : ∀ τ, τ ∈ V ↔ τ ∈ siegelProof g ∧ ∀ k, ∑ i, a k i * MvPolynomial.eval (thetaConstantAtLevel M τ) (P i) = 0 :=
    fun τ => by rw [hV]; rfl
  obtain ⟨p, hp, p', hp', hD⟩ := hC a T S (fun p e => v p e.1 e.2) hT
    (fun p hp => ⟨growth_function_of_reduced hc (hS p hp).2.1, ((hV' p).1 (hS p hp).1).2,
      (cancelsOnSteps_intCast_iff (v p) p).1 (hS p hp).2.2.1, fun e => (hS p hp).2.2.2 e.1 e.2⟩) hcard
  obtain ⟨τ, w, h1, h2, h3, h4, h5, h6⟩ := local_model_of_matrix_germ
    (fun τ => ∀ k, ∑ i, a k i * MvPolynomial.eval (thetaConstantAtLevel M τ) (P i) = 0) (v p') p hD
  exact ⟨p, hp, p', hp', τ, w, h1, h2, h3, h4, h5, fun t ht => ⟨(hV' _).2 (h6 t ht).1, (h6 t ht).2⟩⟩

theorem countingImpliesAnalyticArc_of (h0 : GermCountingHypothesis) (hch : heightBound24) (ha : WronskianJacobianBound) : Siegel2.CountingImpliesAnalyticArc := by
  intro g
  refine ⟨1, one_pos, fun M hM _ V c ε ⟨𝒯, hFamily, hV⟩ hc hε => ?_⟩
  obtain ⟨n, P, hP⟩ := exists_finite_defining_polynomials {Q : MvPolynomial (LayeredIndex g M) ℂ |
    (fun τ => MvPolynomial.eval (thetaConstantAtLevel M τ) Q) ∈ 𝒯}
  obtain ⟨C, hC⟩ := counting_theta_germs h0 hch ha M hM (Fin n) P hc hε
  refine ⟨C, hC (fun k i => if k = i then 1 else 0) V ?_⟩
  rw [hV]
  ext τ
  refine and_congr_right fun _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hP]
  refine ⟨fun h Q hQ => h _ hQ, fun h f hf => ?_⟩
  obtain ⟨k, Q, -, -, rfl⟩ := hFamily hf
  exact h Q hf

end Siegel2.Count2
