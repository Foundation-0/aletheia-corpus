/- Reading edition
Combines an effective smooth hypersurface hypothesis, valuation coordinate properties and
independent auxiliary inputs to establish a further uniform points condition.
-/

import P.UniformPoints.U.UniformLevelBoundReduction

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialHeightCriteria
open MvPolynomial Set
open UniformBounds2 (HasLogJacobianValuationBound TaggedIndex inWidth ht)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open Fintype (card)

theorem iterated_improvement_of_computable_denominators (hComputable12 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (hUniformBounds : UniformBounds2.localJacobianBoundProperties) (hChartWronskian : UniformPoints2.chartWronskianProperties) (left_independent_input_proof : UniformPoints2.ComputableQuotientDenominatorBound) (hImprovement : UniformPoints2.sectionImprovementStep) : UniformPoints2.iteratedSectionImprovement := by
  obtain ⟨c, cc, hc⟩ := left_independent_input_proof
  refine ⟨fun s => c s * (2 * s + 1), ((hComputable12 c fun s => 2 * s + 1).2 cc (Computable.succ.comp ((hComputable12 (fun _ => 2) id).2 (.const 2) .id).2.1)).2.1, ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D coordForm _ _ M hBoundedModel x l u x1 _ _ _ hTransfer hBinaryEncode m m0 hShiftLt O b J π pd hBracketImage un
  replace hc := hc s k K fg σ z D coordForm
  beta_reduce
  generalize c s = a at hc ⊢
  have hTaggedMul : ∀ {m m' w w' g g'}, TaggedIndex D m w g → TaggedIndex D m' w' g' → TaggedIndex D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((hUniformBounds k K fg σ z D coordForm O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, TaggedIndex D m w g → ∀ n, TaggedIndex D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using hTaggedMul ih p
  have st : ∀ e m c g, TaggedIndex D m (fun O => ht x O ^ c) g → O.valuation (π ^ e * x b ^ c * (map_log_jacobian_det D fun a => x (J a) / x b) ^ m) ≤ O.valuation g →
      ∃ g', TaggedIndex D (m + 2 * e) (fun O => ht x O ^ (c + 4 * card σ * e)) g' ∧
        O.valuation (x b ^ (c + 4 * card σ * e) * (map_log_jacobian_det D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g' := fun e => by
    induction e with
    | zero => exact fun m c g p q => ⟨g, p, by simpa using q⟩
    | succ e ih =>
      intro m c g p q
      obtain ⟨g', p', q'⟩ := hImprovement k K fg σ z D coordForm _ x O b J π m c e g x1 pd hBracketImage un p q
      rw [show m + 2 * (e + 1) = m + 2 + 2 * e by ring, show c + 4 * card σ * (e + 1) = c + 4 * card σ + 4 * card σ * e by ring]
      exact ih _ _ g' p' q'
  obtain ⟨g, hgRegular, hgProfile⟩ := hBinaryEncode m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hShiftLt.le
  obtain ⟨g', hgNextRegular, hgNextProfile⟩ := hBinaryEncode m' (by omega)
  refine (lt_or_ge (O.valuation g) _).imp (fun lt j t' ht' => ?_) (st _ m s g hgProfile)
  clear st
  obtain ⟨prodB, hPdSecond, v, i, hCoordWeight, -⟩ := pd
  have hDimGain := (dvr_of_transcendence_center k K fg σ O v i hCoordWeight).1
  obtain ⟨hBase, iff, low⟩ := hChartWronskian k K fg σ z D coordForm O _ hDimGain.2 hBracketImage
  rcases Nat.eq_zero_or_pos j with rfl | hInvJNonneg
  · rw [pow_zero]
    exact UniformBounds2.mem_weightedDerivationSpace_iff.1 ht' O hDimGain
  obtain ⟨hBracketFirst, D', hBracketD, -⟩ := hBracketImage
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have le : ∀ l, O.valuation (x l) ≤ O.valuation (x b) := fun l => by
    rw [← div_le_one₀ (pos prodB), ← map_div₀]
    exact (O.valuation_le_one_iff _).2 (hPdSecond l)
  have hb : ht x O = O.valuation (x b) := le_antisymm (max_le (by obtain ⟨l, e⟩ := x1; simpa [e] using le l) (Finset.sup_le fun l _ => le l))
    ((Finset.le_sup (f := fun l => O.valuation (x l)) (Finset.mem_univ b)).trans (le_max_right _ _))
  have tm : (g * g' * u ^ (2 * s)) ^ j ∈ inWidth D ((m + m') * ((2 * s + 1) * j)) := UniformBounds2.mem_weightedDerivationSpace_iff.2 fun U d => by
    have h : ht x U ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have := gp (hTaggedMul (hTaggedMul hgProfile hgNextProfile) (gp hTransfer.2.2.1 (2 * s))) j U d
    beta_reduce at this
    rwa [← pow_add, ← two_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_pow, show (m + m' + (m + m') * (2 * s)) * j = (m + m') * ((2 * s + 1) * j) by ring] at this
  rw [mul_assoc] at ht' ⊢
  obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => hBracketD.tb.1.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le hBoundedModel))
    _ x _ u b J hTransfer hBracketD.tb.1 _ (by positivity) t' ht' _ tm
  replace hp := hp O hDimGain.2
  rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (hBracketFirst i)), one_pow, ← mul_div_assoc,
    map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hgRegular hgNextRegular) (pow_ne_zero _ hTransfer.2.1)))), map_mul] at hp
  have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le dp).trans (low π un p p0))
  have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (a * (2 * s + 1)) un.1) (pow_ne_zero s prodB)) (pow_ne_zero m hBase)
  have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
  rw [map_div₀, div_le_iff₀ (pos n)] at a2
  have a3 := (iff _ _ _).1 (hgNextProfile O hDimGain)
  have hValLe := (iff _ _ _).1 (hTransfer.2.2.1 O hDimGain)
  refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
  simp only [map_mul, map_pow, hb] at a2 a3 hValLe ⊢
  refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' hValLe _)) j).trans_eq ?_
  generalize map_log_jacobian_det D _ = w
  simp only [← map_inv₀, ← map_pow, ← map_mul]
  refine congrArg O.valuation ?_
  rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
    π * π ^ (a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ prodB)]
  ring
end UniformPoints2.PolynomialHeightCriteria
