/- Reading edition
Iterates the section improvement step using adapted valuations and chart Wronskians.
If c bounds the quotient denominators, the new bound at s is s · c(s) · (2s + 1).
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.D.DerivationsOnValuationRings
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.EffectiveSectionComparisons.W
open MvPolynomial Set
open UniformBounds2 (HasLogJacobianValuationBound TaggedIndex inWidth ht)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open Fintype (card)
open UniformPoints2.W (Control E)
theorem scaled_parameter_le_ack {q s a : ℕ} (h : a ≤ E q s) : Control 7 (q + 1 + 1 + 1 + 1) s (s * a * (2 * s + 1)) :=
  Control.mul (Control.mul Control.pairSub (Control.mono h (by omega))) (Control.succ_of_scale_by_q (Control.mul Control.discriminant_estimates_le_bound Control.pairSub))
theorem iterated_improvement_of_valuation_estimates (hQuotientDenominators : UniformPoints2.W.UniformQuotientDenominatorBound) (hAdaptedValuations : UniformPoints2.W.AdaptedValuationEstimates) (hWronskian3 : UniformPoints2.chartWronskianProperties) (hImprove : UniformPoints2.sectionImprovementStep) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (dichotomy3 : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) (coordBounds : UniformBounds2.localJacobianBoundProperties) : UniformPoints2.W.iteratedSectionImprovement := by
  obtain ⟨c, cc, hc⟩ := hQuotientDenominators
  refine ⟨fun s => s * c s * (2 * s + 1), fun s => Control.mono (scaled_parameter_le_ack (cc s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D hDCondition _ _ _ M hModelData x l u x1 top _ rel hRelTransfer hExistsG m m0 hMCondition O b J π ⟨pd, go⟩ un
  replace hc := hc s k K fg σ z D hDCondition
  beta_reduce
  generalize c s = a at hc ⊢
  have hTaggedMul : ∀ {m m' w w' g g'}, TaggedIndex D m w g → TaggedIndex D m' w' g' → TaggedIndex D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((coordBounds k K fg σ z D hDCondition O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, TaggedIndex D m w g → ∀ n, TaggedIndex D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using hTaggedMul ih p
  obtain ⟨g, hgRegular, hgProfile⟩ := hExistsG m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hMCondition.le
  obtain ⟨g', hGPrimeProperty, hGPrimeCondition⟩ := hExistsG m' (by omega)
  have ⟨hbNeZero7, hInteger, v, i, hAdmissible81, _⟩ := pd
  have hPlaceProperty := (hAdaptedBasisProps k K fg σ O v i hAdmissible81).1
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have hValuationMulPowBound : ∀ {w}, (∀ m g γ, HasLogJacobianValuationBound D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → ∀ (q : K) n (u : σ → K), (∀ j, u j ∈ O) → O.valuation (q * map_log_jacobian_det D u ^ n) ≤ O.valuation (q * w ^ n) :=
    fun iff q n u hu => by
      have := (iff 1 (map_log_jacobian_det D u) 1).1 ⟨u, hu, by simp⟩
      rw [one_mul, pow_one] at this
      rw [map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' this n) _
  have key : ∀ w ≠ (0 : K), (∀ m g γ, HasLogJacobianValuationBound D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → (∀ i, x (J i) / x b ∈ O) → AlgebraicIndependent k (fun i => x (J i) / x b) →
      (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval (fun i => x (J i) / x b) p)) →
      ConductorBoundAtPowers D ((m + m') * (2 * s + 1)) O π ∨ O.valuation (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) ≤ O.valuation g := fun w hJacNeZero2 iff hWCondition hAlgIndep low => by
    refine (lt_or_ge (O.valuation g) _).imp_left fun lt j t' ht' => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hInvJNonneg
    · rw [pow_zero]
      exact UniformBounds2.mem_weightedDerivationSpace_iff.1 ht' O hPlaceProperty
    have le : ∀ l, O.valuation (x l) ≤ O.valuation (x b) := fun l => by
      rw [← div_le_one₀ (pos hbNeZero7), ← map_div₀]
      exact (O.valuation_le_one_iff _).2 (hInteger l)
    have hb : ht x O = O.valuation (x b) := le_antisymm (max_le (by obtain ⟨l, e⟩ := x1; simpa [e] using le l) (Finset.sup_le fun l _ => le l))
      ((Finset.le_sup (f := fun l => O.valuation (x l)) (Finset.mem_univ b)).trans (le_max_right _ _))
    have tm : (g * g' * u ^ (2 * s)) ^ j ∈ inWidth D ((m + m') * ((2 * s + 1) * j)) := UniformBounds2.mem_weightedDerivationSpace_iff.2 fun U d => by
      have h : ht x U ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
      have := gp (hTaggedMul (hTaggedMul hgProfile hGPrimeCondition) (gp hRelTransfer.2.2.1 (2 * s))) j U d
      beta_reduce at this
      rwa [← pow_add, ← two_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_pow, show (m + m' + (m + m') * (2 * s)) * j = (m + m') * ((2 * s + 1) * j) by ring] at this
    rw [mul_assoc] at ht' ⊢
    obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => hAlgIndep.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le hModelData))
      _ x _ u b J hRelTransfer hAlgIndep _ (by positivity) t' ht' _ tm
    replace hp := hp O hPlaceProperty.2
    rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (hWCondition i)), one_pow, ← mul_div_assoc,
      map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hgRegular hGPrimeProperty) (pow_ne_zero _ hRelTransfer.2.1)))), map_mul] at hp
    have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le (Nat.mul_le_mul_left s dp)).trans (low p p0))
    have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (s * a * (2 * s + 1)) un.1) (pow_ne_zero s hbNeZero7)) (pow_ne_zero m hJacNeZero2)
    have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
    rw [map_div₀, div_le_iff₀ (pos n)] at a2
    have a3 := (iff _ _ _).1 (hGPrimeCondition O hPlaceProperty)
    have hValLe := (iff _ _ _).1 (hRelTransfer.2.2.1 O hPlaceProperty)
    refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
    simp only [map_mul, map_pow, hb] at a2 a3 hValLe ⊢
    refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' hValLe _)) j).trans_eq ?_
    simp only [← map_inv₀, ← map_pow, ← map_mul]
    refine congrArg O.valuation ?_
    rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
      π * π ^ (s * a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ hbNeZero7)]
    ring
  generalize s * a * (2 * s + 1) = e at key ⊢
  by_cases hEmpty11 : isIntegralChart k O fun a => x (J a) / x b
  · obtain ⟨hJacNeZero2, iff, low⟩ := hWronskian3 k K fg σ z D hDCondition O _ hPlaceProperty.2 hEmpty11
    have st : ∀ e m c g, TaggedIndex D m (fun O => ht x O ^ c) g → O.valuation (π ^ e * x b ^ c * (map_log_jacobian_det D fun a => x (J a) / x b) ^ m) ≤ O.valuation g →
        ∃ g', TaggedIndex D (m + 2 * e) (fun O => ht x O ^ (c + 4 * card σ * e)) g' ∧
          O.valuation (x b ^ (c + 4 * card σ * e) * (map_log_jacobian_det D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g' := fun e => by
      induction e with
      | zero => exact fun m c g p q => ⟨g, p, by simpa using q⟩
      | succ e ih =>
        intro m c g p q
        obtain ⟨g', p', q'⟩ := hImprove k K fg σ z D hDCondition _ x O b J π m c e g x1 pd hEmpty11 un p q
        rw [show m + 2 * (e + 1) = m + 2 + 2 * e by ring, show c + 4 * card σ * (e + 1) = c + 4 * card σ + 4 * card σ * e by ring]
        exact ih _ _ g' p' q'
    refine (key _ hJacNeZero2 iff hEmpty11.1 (let ⟨_, f, _⟩ := hEmpty11.2; f.tb.1) fun p p0 =>
      (pow_le_pow_right_of_le_one' un.2.1.le (Nat.le_mul_of_pos_left _ (b.pos.trans_le hModelData))).trans (low π un p p0)).imp_right fun h => ?_
    obtain ⟨G, p, q⟩ := st e m s g hgProfile h
    exact ⟨0, Nat.zero_le _, fun _ => rfl, G, p, fun u hu => by rw [pow_zero, one_mul]; exact (hValuationMulPowBound iff _ _ u hu).trans q⟩
  obtain ⟨sub, i', hPlaceHyp⟩ := go.resolve_left hEmpty11
  obtain ⟨low, -, up⟩ := (hAdaptedValuations k K fg σ z D hDCondition _ x top s _ i' x1 rel sub).2 O π hPlaceHyp un
  have du := (hAdaptedBasisProps k K fg σ O v i hAdmissible81).2.2.2.1 π un
  have iff := fun m g γ => (coordBounds k K fg σ z D hDCondition O hPlaceProperty).2.1 _ i m g γ du (by rwa [Function.update_self])
  replace up := up _ (hAdaptedBasisProps k K fg σ O _ i du).2.1
  generalize map_log_jacobian_det D (Function.update v i π) = w at iff up
  have hJacNeZero2 : w ≠ 0 := by
    rintro rfl
    simpa using (iff _ _ _).1 (coordBounds k K fg σ z D hDCondition O hPlaceProperty).1
  have hRatioEvalNeZero : (map_log_jacobian_det D fun a => x (J a) / x b) ≠ 0 := (map_ne_zero O.valuation).1 ((pos (mul_ne_zero (pow_ne_zero s un.1) hJacNeZero2)).trans_le up).ne'
  refine (key w hJacNeZero2 iff (hAdaptedBasisProps k K fg σ O _ i' hPlaceHyp).2.1 hPlaceHyp.1.1 low).imp_right fun h => ⟨_, le_rfl, fun q => (hEmpty11 q).elim,
    g * ((x b ^ (2 * card σ) * map_log_jacobian_det D fun a => x (J a) / x b) ^ 2) ^ e, ?_, fun u hu => (hValuationMulPowBound iff _ _ u hu).trans ?_⟩
  · clear h key
    induction e with
    | zero => simpa using hgProfile
    | succ e ih =>
      rw [show m + 2 * (e + 1) = m + 2 * e + 2 by ring, show s + 4 * card σ * (e + 1) = s + 4 * card σ * e + 4 * card σ by ring, pow_succ _ e, ← mul_assoc g]
      exact (ValuationDerivation.jacobian_update_formula hDualDerivations dichotomy3 shiftDerivation coordBounds hDCondition hbNeZero7 (y := fun a => x (J a) / x b) (u := fun a => x (J a) / x b) (i := i) (fun j => ⟨J j, rfl⟩) (fun j _ => ⟨J j, rfl⟩) hRatioEvalNeZero ih).1
  · rw [show π ^ (e * (2 * s + 1)) * x b ^ (s + 4 * card σ * e) * w ^ (m + 2 * e) = π ^ e * x b ^ s * w ^ m * ((x b ^ (2 * card σ) * (π ^ s * w)) ^ 2) ^ e by ring,
      map_mul, map_mul _ g, map_pow _ _ e, map_pow _ _ e, map_pow _ _ 2, map_pow _ _ 2, map_mul _ (x b ^ _), map_mul _ (x b ^ _)]
    exact mul_le_mul' h (pow_le_pow_left' (pow_le_pow_left' (mul_le_mul_right up _) 2) e)
end UniformPoints2.EffectiveSectionComparisons.W
