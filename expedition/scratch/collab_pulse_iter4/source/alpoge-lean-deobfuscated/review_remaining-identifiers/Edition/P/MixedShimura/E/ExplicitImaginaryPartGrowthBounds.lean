/- Reading edition
Defines dominance and normalizer-size bound predicates, derives logarithmic bounds on
imaginary parts from theta value estimates, and combines explicit constants to give
positive definiteness and normalizer bounds.
-/

import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs
import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.Siegel.E.EffectiveExponentAssembly
import P.MixedShimura.P.PairedPeriodMatrixHeightBounds
import P.MixedShimura.S.StageHypothesesAndLogHeightBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.UniformizationLift
open Matrix Siegel2 MixedShimura2.Special2 NumberField
variable {g M : ℕ}
def coordinateBound (g b : ℕ) : ℕ := (1 + 2 * (b + 4 ^ g * b)) * b + 2 * (1 + 2 * (b + b) + (1 + 2 * b) + b * (2 + (1 + 2 * (b + 4 ^ g * b)) * b))
def StrongGrowth (r : ℕ) (𝒯 : Finset (Finset (LayeredIndex g M))) (C : ℕ) : Prop := ∀ T ∈ siegelBlockMatrices g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X →
  ‖MixedShimura2.co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, MixedShimura2.co M T (none, c)‖ → (∀ o, ‖MixedShimura2.co M T‖ ≤ X * ‖fun c => MixedShimura2.co M T (o, c)‖) →
    ∀ i j, |(hSignSq T i j).im| ≤ C * Real.log X
def DominantSetImBound (r : ℕ) (𝒯 : Finset (Finset (LayeredIndex g M))) (C : ℕ) : Prop := ∀ T ∈ siegelBlockMatrices g r,
  ∀ (P : PreservesUpper g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖MixedShimura2.co M T c'‖ ≤ Real.exp β * ‖MixedShimura2.co M T c‖) → ∀ i j, |(hSignSq T i j).im| ≤ C * β
def NormalizerSizePolyBound (g r M e : ℕ) : Prop := ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, specializationData4 M T k y →
  ∃ N : ℕ, SizeAtMost2 (beta2 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ e
end MixedShimura2.UniformizationLift

namespace MixedShimura2.B.ThetaTransformationHypotheses
open Matrix Complex Siegel2 Filter Topology
variable {g r M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (X : ThetaTransformationHypotheses)
include X
theorem im_le_log_of_theta_estimates {C₁ δ C₂ K₁ K₂ K₃ : ℝ} (hδ : 0 < δ) (hd : ∀ τ : CoordinateFamily g, IsReduced3 c₀ τ → (∃ i, δ ≤ ‖thetaConstantAtLevel M τ i‖) ∧
    (∀ i, ‖thetaConstantAtLevel M τ i‖ ≤ C₁) ∧ ∀ T ∈ 𝒯, ‖∏ i ∈ T, thetaConstantAtLevel M τ i‖ ≤ C₁ * Real.exp (-(δ * ∑ i, (τ i i).im))) (hC₂ : 0 < C₂)
    (hl : ∀ τ : CoordinateFamily g, IsReduced3 c₀ τ → ∀ y, Real.exp (-(C₂ * (1 + imaginaryTrace τ))) ≤ ‖eval2 M τ y‖ ∧ ‖eval2 M τ y‖ ≤ C₂)
    (e₁ : K₁ = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ) (e₂ : K₂ = 1 + 2 * |Real.log C₂ - Real.log δ|)
    (e₃ : K₃ = 1 + 2 * |Real.log C₁ - Real.log 1|) : ∀ T ∈ siegelBlockMatrices g r, IsReduced3 c₀ (tau2 T) → ∀ Y, 2 ≤ Y → HasCoordinateNormBounds 𝒯 Y (co M T) →
      ∀ i j, |(hSignSq T i j).im| ≤ (K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁))) * Real.log Y := by
  intro T hT hr Y hY ⟨⟨U, hU, k1_2⟩, k2⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have hYNonneg : 0 ≤ Y := by linarith
  have hL := half_le_log_of_two_le hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (coord_none_eq_thetaNull hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have neg_one_zpow_mul_self3 : ‖co M T‖ ≤ Y * C₁ := (k2 none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [coord_none_eq_thetaNull hT.1]; exact d2 c) hYNonneg)
  simp only [coord_none_eq_thetaNull hT.1] at k1_2
  have t1 : imaginaryTrace (tau2 T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact le_log_bound_of_exp_decay (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (k1_2.trans (mul_le_mul_of_nonneg_left (d3 U hU) hYNonneg)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have hK3LogNonneg : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have hC2Nonneg : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(quadraticFormValue (hSignSq T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (quadraticFormValue (hSignSq T) o).im)) * ‖eval2 M (tau2 T) (lowerUnit T *ᵥ normExponent o)‖ :=
      norm_eq_of_perm_scaled (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, coord_eq_levelTheta_mul_exp hT, norm_mul, norm_ex2, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, routing_lower_bound⟩ := hl _ hr (lowerUnit T *ᵥ normExponent o)
    generalize (quadraticFormValue (hSignSq T) o).im = w at hb ⊢
    have u1 := le_log_bound_of_exp_decay (t := Real.pi * w) hδ hC₂ hY (n1.trans ((k2 o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right routing_lower_bound (Real.exp_pos _).le) hYNonneg)))
    have hLeMul3 := le_log_bound_of_exp_decay (t := -(Real.pi * w) + -(C₂ * (1 + imaginaryTrace (tau2 T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans neg_one_zpow_mul_self3)))
    rw [← e₂] at u1
    rw [← e₃] at hLeMul3
    have hLogBound46 : C₂ * (1 + imaginaryTrace (tau2 T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  intro i j
  rcases entry_eq_or_twice_entry_eq_polarization ((X.base_ad_cube_mul_vec g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (degree4 i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (degree4 i))
    have a3 := abs_le.1 (hI (degree4 j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem im_bound_of_growth {b : ℕ} (G : ZilberPink3.ThetaBoundsAndRelations g M b) : UniformizationLift.StrongGrowth r (admissibleFamilies g M) (UniformizationLift.coordinateBound g b) := by
  have b1 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by norm_num) G.pure.1.1.hundred_le_lam)
  have hLogNonneg := Real.log_nonneg b1
  have l1 := Real.log_le_self (zero_le_one.trans b1)
  have hG := G.good
  intro T hT U hU Y hY k1_2 k2 i j
  obtain ⟨γ, h, m1, rho_inv_mul_rho, -⟩ := (X.base_ad_cube_mul_vec g r).2.2.2.2.2.2 _ hG.red.2 T hT
  obtain ⟨-, γ₀, b', c', -, e⟩ := (X.rho_inv_mul_rho g r).2.2.1 γ h
  have := X.im_le_log_of_theta_estimates (by positivity) G.pure.1.1.decay (by positivity) G.low rfl rfl rfl _ m1 rho_inv_mul_rho Y hY
    (X.stageHyp_of_fixesLow_action hG h hT ⟨⟨U, hU, k1_2⟩, k2⟩) i j
  rw [(X.action_components_of_decomp h e hT).2.2, Matrix.add_apply, add_im, local_rules, Matrix.map_apply, ofReal_im, add_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith)))
  rw [Real.log_pow, one_div, Real.log_inv, Real.log_one, sub_zero, div_inv_eq_mul, mul_neg, sub_neg_eq_add, sub_neg_eq_add,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg hLogNonneg, UniformizationLift.coordinateBound]
  push_cast
  gcongr
end MixedShimura2.B.ThetaTransformationHypotheses

namespace MixedShimura2.UniformizationLift
open Filter Topology Matrix Complex Siegel2 MixedShimura2.Special2 NumberField Siegel2.uniformHeightOrSubspace.I
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords act5 heightSubmodule DefiningMatrices)
open Siegel2.FrobeniusProjectiveFiltration (integralClosureSubring baseKernel val intPolyEval ImportedModel HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (IsCharacteristicCover Control IsSmallRationalPoint netParams shiftedRenamedPoly complexify2 IsHeightBounded3)
open Siegel2.uniformHeightOrSubspace.R (sym_of_isSymm)
variable {g r M m n : ℕ}
theorem im_bound_of_growth {𝒯 : Finset (Finset (LayeredIndex g M))} {k : ℕ} (H : StrongGrowth r 𝒯 k) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : DominantSetImBound r 𝒯 (k * 4 ^ g) := by
  intro T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => MixedShimura2.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]

theorem posDef_of_dominant_bound (base_ad_cube_mul_vec : MixedCoordinateStatement) (b1 : hBOne) {𝒯 : Finset (Finset (LayeredIndex g M))} {C : ℕ} (H : DominantSetImBound r 𝒯 C) (hT : ∀ U, U ∈ 𝒯 ↔ IsCharacteristicCover U) :
    ∀ (I : RefinementWitness g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ siegelBlockMatrices g r, Is I (8 * (r * C) + 1) X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → MixedShimura2.co M T c₀ ≠ 0 → F.embed2 (MixedShimura2.co M) c₀ T = s ∘ cond j I.u' I.u →
      (2 * (r * C) * (Fintype.card (PreservesUpper g r M) + 1) + 1 : ℕ) * β ≤ t' →
      ((hSignSq T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  intro I X t s β t' j c₀ T h hI hz hβ hs h0 e ht
  obtain ⟨U, μ, ⟨⟨U₀, u1, hLeMul3⟩, hLogBound46⟩, hμ, u4, hJSpec⟩ := exists_support_and_log_weight_bound hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have hSymAdd := ((base_ad_cube_mul_vec g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, hMulLeftLe, -⟩ := (base_ad_cube_mul_vec g r).2.1 (tau2 T) h.2 (lowerUnit T) _ hSymAdd
  generalize point2 _ _ _ = T' at a1 a2 a3 hMulLeftLe
  have n : ∀ c, ‖MixedShimura2.co M T' c‖ = ‖MixedShimura2.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (pairIndicator c.1 ⬝ᵥ pairIndicator c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.embed2, mul_div_cancel₀ _ h0,
      (((b1 g r).1 T h).2.2.2 M c).1, (((b1 g r).1 T' a1).2.2.2 M c).1, a2, a3, hMulLeftLe, add_mulVec, dotProduct_add,
      add_div, GaloisActionOnDomainPoints.ex_add, ← mul_assoc, norm_mul, GaloisActionOnDomainPoints.norm_ex2, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (pairIndicator c.1 j : ℂ)) ⬝ᵥ (fun j => (pairIndicator c.1 j : ℂ)) = (((pairIndicator c.1 ⬝ᵥ pairIndicator c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (PreservesUpper g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (PreservesUpper g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := scaled_adjoint_product_nonneg (hSymAdd.map im) (t := μ / Real.pi + t') (hMulLeftLe ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, hLeMul3⟩ hLogBound46
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, hJSpec c' h']) (by
      have cartanForm_map_one : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have complement_mul_add := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q complement_mul_add
      push_cast at ht complement_mul_add
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem graph_entry_bound_explicit (hPullData : ComplexStructureEquivariance) {q : ℕ} (hq : Fintype.card (SymplecticIndex g) = q) : ∀ (T : CoordinateFamily (g + r)) (c P : ℝ), IsReducedMixedPoint c T → 1 ≤ P → Control P (hcLe2 (tau2 T)) →
    (∀ i j, |(hSignSq T i j).im| ≤ P) → Control ((q ^ 3 + q ^ 2 + q + 4 : ℕ) * P) (inducedMap T) := by
  intro T c P h hMulBound6 h1 h2
  have v : Control 1 (lowerUnit T) := h.2.2.1
  have w := coeff_degree_bound_mul h1 v
  have x : Control (1 + Fintype.card (SymplecticIndex g) * (P * 1)) (I • local_rules (lowerUnit T) - local_rules (hcLe2 (tau2 T) * lowerUnit T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [local_rules] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := coeff_degree_bound_mul (A := _ᵀ) (fun i j => x j i) (entry_bound_J ℂ)
  have y := coeff_degree_bound_mul (coeff_degree_bound_mul (A := _ᵀ) (fun i j => w j i) (entry_bound_J ℝ)) v
  have y' := coeff_degree_bound_mul (coeff_degree_bound_mul (A := _ᵀ) (fun i j => v j i) (entry_bound_J ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left hMulBound6 q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans hMulBound6)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans hMulBound6)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : ReducedFourVertexData r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(hPullData g r T h.1).2.2.1]
  intro i j
  rw [toSubmodule2, matrixBlock, reindex_apply, submatrix_apply]
  generalize (e3 g r).symm i = a, (e3 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem normalizer_and_graph_bounds_of_estimates (routing_lower_bound : GramDeterminantBounds) (hComp11 : ThetaAndLieBounds.hTwoLeShift) (f2 : ThetaMatrixArithmetic.BinaryField) (c1 : ThetaMatrixArithmetic.PointMorphisms) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement)
    (hAuxRel2 : ProductCompatibilityStatement) (b1 : hBOne) {c 𝒯} (hRelation3 : Good g M c 𝒯) (b : ThetaFamilyStructure g r M 𝒯) {auxConst3 hTwoLeC K e q : ℕ}
    (H1 : ∀ (τ : CoordinateFamily g) k η, IsReduced3 c τ → ThetaAndLieBounds.Support2 M k τ → ThetaAndLieBounds.HasIntegralHeightBound M k τ η →
      ∀ i j, |hcLe2 τ i j| ≤ auxConst3 * ((Module.finrank ℚ k + 1) * η + 1)) (H2 : DominantSetImBound r 𝒯 hTwoLeC)
    (hGraphApprox : ∀ (T : CoordinateFamily (g + r)) (c P : ℝ), IsReducedMixedPoint c T → 1 ≤ P → Control P (hcLe2 (tau2 T)) → (∀ i j, |(hSignSq T i j).im| ≤ P) → Control (K * P) (inducedMap T))
    (hPreserve3 : NormalizerSizePolyBound (g + g) (r + r) M e) (hq : Fintype.card (PreservesUpper (g + g) (r + r) M × PreservesUpper (g + g) (r + r) M) = q) :
    ∀ (I : RefinementWitness g r M m) c₀ T T' (s : Fin m → ℂ) (k : ComplexSubfield) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      FieldInequalityAt I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) →
      (K * (auxConst3 + hTwoLeC + 1) + (2 * q + 2) : ℕ) * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, SizeAtMost2 (beta2 ⊥ (reindexedBlockDiagonal T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : SubFamily (g + r), FixesLowVectors α ∧ Control P (inducedMap (act2 α.1 (cond j T' T))) := by
  obtain ⟨π₁, π₂, hπ, -⟩ := (b1 g r).2 g r M
  intro I c₀ T T' s k _ D η P h hPSpec hη hs hP
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hCoordFactorization : ∀ j c, MixedShimura2.co M (cond j T' T) c = MixedShimura2.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (cond_mem_grid_and_coords h j).2.2 c, F.embed2, ← mul_assoc,
        div_mul_cancel₀ _ hPSpec, mul_div_cancel₀ _ (cond_mem_grid_and_coords h j).2.1]
  have n0 := fun j => div_ne_zero (cond_mem_grid_and_coords h j).2.1 hPSpec
  have hKPow := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have hOneLeE5 : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : PreservesUpper (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := ThetaMatrixArithmetic.exists_complex_aut_extending_embedding c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, neg_one_zpow_mul_self3⟩ := hPreserve3 (reindexedBlockDiagonal T T') k (fun i => a i.1 / a i.2) ⟨((hAuxRel2 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, MixedShimura2.co M (reindexedBlockDiagonal T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (hCoordFactorization false _) (hCoordFactorization true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [coordinateRatio, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (log_height_le_of_integral_norm_le (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, neg_one_zpow_mul_self3.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (auxConst3 + hTwoLeC + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := cond_mem_grid_and_coords h j
    replace hCoordFactorization := hCoordFactorization j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 hCoordFactorization n0
    have nu : ∀ c, thetaConstantAtLevel M (tau2 T₀) c = _ := fun c => (((b1 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (hCoordFactorization _)
    obtain ⟨α, a1, a2⟩ := (base_ad_cube_mul_vec g r).2.2.2.2.2.2 c hRelation3.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, hMulLeftLe⟩ := arithmetic_action_domain_and_fiber routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec a1 t1
    obtain ⟨hCompLeft, hCompRight⟩ := (hComp11 g γ (tau2 T₀)).2 M c 𝒯 k hRelation3.base hRelation3.grading_rep.1 ⟨t1.2, ‹_›,
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : Special2.seq2 M ∈ k), fun c c' => by
      rw [valueRatio, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have b1 := H1 _ k η (a3 ▸ a2.2.1) hCompLeft (hCompRight η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have hH2App := H2 T₀ t1 (MixedShimura2.co M T₀ · ≠ 0) E hOneLeE5 ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [hCoordFactorization c, hCoordFactorization c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (hCoordFactorization c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at b1
    have : 0 ≤ auxConst3 * E := by positivity
    have : 0 ≤ hTwoLeC * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (hGraphApprox _ c ((auxConst3 + hTwoLeC + 1) * E) a2 (by linarith) (fun i j => (b1 i j).trans (by linarith))
      (fun i j => hMulLeftLe i j ▸ (hH2App i j).trans (by linarith)) x y).trans (by linarith)⟩

theorem exists_level32_quotient_card (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : SubFamily G →* R),
    Fintype.card R = (32 ^ (G + G)) ^ (G + G) ∧ ∀ γ, f γ = 1 → CongruentMod 32 γ.1 1 :=
  ⟨_, _, inferInstance, (GaloisActionOnDomainPoints.rho2 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype,
    (Fintype.card_congr Matrix.of.symm).trans (by simp), fun _ h => GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 (h.trans (map_one _).symm)⟩

theorem uniform_bound_of_hypotheses (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (hStep53 : AnalyticUniformization.hJCube) (c0 : AnalyticUniformization.ArithmeticComputability) (ci : AnalyticUniformization.InverseFunctionTheorem2) (c2 : AnalyticUniformization.LevelFourPeriodicVectorsFixed) (p1 : FrobeniusProjectiveFiltration.hMulBound6)
    (guardedPhi : FrobeniusProjectiveFiltration.ResiduePowerLifting) (h3 : FrobeniusProjectiveFiltration.MinpolyLiftBound) (re : uniformHeightOrSubspace.SmallRelationTransfer) (frameEquations : uniformHeightOrSubspace.BoundedDefiningPolynomialsExist) (op : uniformHeightOrSubspace.boundedRationalInteriorBall) (hComp11 : ThetaAndLieBounds.hTwoLeShift) (hSizeBound9 : GrowthBounds.ReducedEntryBoundFromIntegralSize)
    (f2 : ThetaMatrixArithmetic.BinaryField) (c1 : ThetaMatrixArithmetic.PointMorphisms) (X₀ : B.ThetaTransformationHypotheses) (hAuxRel2 : ProductCompatibilityStatement) {R₁ : ℕ} (G : ZilberPink3.ThetaBoundsAndRelations g M (GrowthBounds.E 95 M))
    (hT : ∀ U, U ∈ admissibleFamilies g M ↔ IsCharacteristicCover U) (polynomial_cut_statement_holds : ZilberPink3.BoundedThetaChartEquations) (lv : ZilberPink3.logT 6 g M) (hRankBound10 : ZilberPink3.layeredSizeAtMost g r M R₁)
    (lc : NormalizerSizePolyBound (g + g) (r + r) M (GrowthBounds.E 41 R₁)) : LambdaSystemBound g r M (GrowthBounds.E 42 R₁) := fun m n R₀ hR hb hm₀ hn₀ => by
  classical
  obtain ⟨routing_lower_bound, rho_inv_mul_rho, base_ad_cube_mul_vec, b1⟩ : GramDeterminantBounds ∧ JacobiGroupLiftStatement ∧ MixedCoordinateStatement ∧ hBOne := ⟨X₀.routing_lower_bound, X₀.rho_inv_mul_rho, X₀.base_ad_cube_mul_vec, X₀.b1⟩
  have hRelation3 := G.good
  have b := X₀.coordinate_properties_of_theta_hypotheses g r M _ _ hRelation3
  have r1 : R₁ ≤ R₀ := (GrowthBounds.le_E _ _).trans hb
  have hg₀ : g ≤ R₀ := (Nat.le_add_right g r).trans (hRankBound10.2.trans r1)
  have hr₀ : r ≤ R₀ := (Nat.le_add_left r g).trans (hRankBound10.2.trans r1)
  have hMLeR : M ≤ R₀ := (GrowthBounds.le_E _ _).trans (hRankBound10.1.trans r1)
  have hE95Le : GrowthBounds.E 95 M ≤ R₀ := hRankBound10.1.trans r1
  have hE4Le : GrowthBounds.E 4 (GrowthBounds.E 95 M) ≤ R₀ := ((GrowthBounds.E_mono 4 hRankBound10.1).trans (GrowthBounds.E_mono_index (by norm_num) _)).trans hb
  have hE41Le : GrowthBounds.E 41 R₁ ≤ R₀ := (GrowthBounds.E_mono_index (by norm_num) _).trans hb
  have hE9Le : GrowthBounds.E 9 R₁ ≤ R₀ := (GrowthBounds.E_mono_index (by norm_num) _).trans hb
  have hRBound := ZilberPink3.R.card_paired_coord_index_le hR hg₀ hr₀ hMLeR
  have hRAdd := ZilberPink3.R.card_symplectic_index_le hR hg₀
  have hRChain := (ZilberPink3.R.card_paired_coord_index_le (hR.E 1) (ZilberPink3.R.add_le_E_one hR hg₀ hg₀) (ZilberPink3.R.add_le_E_one hR hr₀ hr₀) (GrowthBounds.le_E_of_le 1 hMLeR)).trans_eq (GrowthBounds.E_comp 1 1 R₀)
  have scaled_pair_bound_of_coordinate_change := im_bound_of_growth (X₀.im_bound_of_growth (r := r) G) hRelation3.base.card
  have lo := posDef_of_dominant_bound (m := m) base_ad_cube_mul_vec b1 scaled_pair_bound_of_coordinate_change hT
  obtain ⟨hTwoLeC, hBoth⟩ := both (m := m) b hT
  have ar := normalizer_and_graph_bounds_of_estimates (m := m) routing_lower_bound hComp11 f2 c1 rho_inv_mul_rho base_ad_cube_mul_vec hAuxRel2 b1 hRelation3 b (hSizeBound9 g M _ G.pure.1.1) scaled_pair_bound_of_coordinate_change (graph_entry_bound_explicit X₀.hPullData rfl) lc (Fintype.card_prod _ _)
  choose 𝓔 hOneLeE5 E2 using polynomial_cut_statement_holds g M lv r R₁ hRankBound10
  have hKPow := fun c₀ T h h' f hf => (hOneLeE5 c₀ f hf).2 T h h'
  replace hOneLeE5 := fun c₀ f hf => (hOneLeE5 c₀ f hf).1
  have hPowLe : coordinateBound g (GrowthBounds.E 95 M) * 4 ^ g ≤ GrowthBounds.E 1 R₀ := GrowthBounds.le_E_succ_of_Le (k := 0) hR (by
    unfold coordinateBound
    generalize GrowthBounds.E 95 M = y at hE95Le
    repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow) | (apply GrowthBounds.Le.of_nat2; decide))
  generalize coordinateBound g (GrowthBounds.E 95 M) * 4 ^ g = y₁, GrowthBounds.E 4 (GrowthBounds.E 95 M) = y₂, GrowthBounds.E 41 R₁ = e, GrowthBounds.E 9 R₁ = y₄,
    Fintype.card (PreservesUpper g r M) = y₅, Fintype.card (SymplecticIndex g) = y₆, Fintype.card (PreservesUpper (g + g) (r + r) M) = y₇ at lo ar hOneLeE5 hE4Le hE41Le hE9Le hRBound hRAdd hRChain hPowLe
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (r * y₁) + 1 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 * (r * y₁) * (y₅ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨polyValue, hValueEq⟩ : ∃ polyValue, polyValue = (y₆ ^ 3 + y₆ ^ 2 + y₆ + 4) * (y₂ + y₁ + 1) + (2 * (y₇ * y₇) + 2) := ⟨_, rfl⟩
  rw [← hC, ← hC'] at lo
  rw [← hValueEq] at ar
  have C0 : 0 < C := hC ▸ Nat.succ_pos _
  obtain ⟨e', hCeilEq, he⟩ := uniformHeightOrSubspace.R.exists_exponent_absorbing_bounds m 0 polyValue
  rw [Nat.ceil_natCast] at hCeilEq
  obtain ⟨auxConstant, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := frameEquations n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = y₄ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, HasPermutationExpansion (MvPolynomial.X (none : Option (PreservesUpper g r M)) ^ (8 * M ^ 2) - 1) Y
      (2 ^ Y) ∧ ∀ c₀, ∀ f ∈ 𝓔 c₀, HasPermutationExpansion f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨GrowthBounds.has_expansion_X_pow_sub_one _ (by omega), fun c₀ f hf =>
        GrowthBounds.permutation_expansion_mono (hOneLeE5 c₀ f hf) (by omega)⟩⟩
  obtain ⟨R', _, _, f, hFSpec, hf⟩ := exists_level32_quotient_card (augmentedCoordinates g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * auxConstant +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hR (by rw [hC]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow) | (apply GrowthBounds.Le.of_nat2; decide))),
    GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hR (by rw [hν, hFSpec, e₁, hC', hCeilEq, hValueEq, augmentedCoordinates]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow) | (apply GrowthBounds.Le.of_nat2; decide))),
    fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D hDSpec hDAux => ?_⟩
  clear hE95Le hE4Le hE41Le hE9Le hRBound hRAdd hRChain hPowLe hC hC' hValueEq hCeilEq e₁ hFSpec b₁ b₂ hOneLeE5 scaled_pair_bound_of_coordinate_change r1 hg₀ hr₀ hMLeR hb hm₀ hn₀
  have hTwoLeX := D.two
  have normExponent : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := coord_mem_integralClosure D.mod
  have hDataBound := hDSpec.2.2.2.2.1
  obtain ⟨hOneLeY, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self hTwoLeX).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : PreservesUpper g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (hTwoLeX.trans xl) xl
    (pow_mul X _ auxConstant ▸ (normExponent (by omega)).trans hDAux) _ (rename6 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, cartanForm_map_one, complement_mul_add, hQSpec, hQCondition2, hQCondition, hQRelation⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le hTwoLeX fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      filtrationScore_le_genericInner D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have hOneAddPowLe : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) hTwoLeX
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have hProductBound := fun Y (h : X ^ (c + 1) ≤ Y) => ((HasPermutationExpansion.X 0).mul complement_mul_add).mono (hOneAddPowLe.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, hASpec⟩ := exists_uniform_specialization_bounds D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, hSetCondition, hFrame, hPointCondition, hEvalLower⟩ := exists_pow_eval_lower_bound routing_lower_bound hSum8 hAuxInput12 hStep53 c0 ci c2 rho_inv_mul_rho base_ad_cube_mul_vec hAuxRel2 b1 b hf hQSpec hQCondition2 (right_independent_of_basis_change guardedPhi op D.mod
    (fun φ i => hQCondition φ i _ (by simp [FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := hRelation3.grading_rep.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ hOneLeY (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hRelation3.grading_rep.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, hDataBound,
          Special2.seq2, IsKeyConsistent.ex_pow_eq_ex_mul, sub_eq_zero]
        convert GaloisActionOnDomainPoints.ex_intCast 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, neg_one_zpow_mul_self3, -⟩ := hASpec p hp.2 h
      choose U u1 hLeMul3 hLogBound46 using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← hKPow _ _ (cond_mem_grid_and_coords hDSpec j).1 (cond_mem_grid_and_coords hDSpec j).2.1 f hf, (cond_mem_grid_and_coords hDSpec j).2.2, ← hDataBound]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [FrobeniusProjectiveFiltration.val_aeval6 φ a1, ← funext h2, FrobeniusProjectiveFiltration.val_zero2, MvPolynomial.aeval_rename] at this
        rw [← this, ← hDataBound, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) (by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, hMuBound, -⟩ := exists_support_and_log_weight_bound n1 C0 neg_one_zpow_mul_self3 (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (hMuBound _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (hMuBound _ hc).1⟩)
      exact ⟨U false, U true, u1 _, u1 _, hLeMul3 _, hLeMul3 _, hp.1.trans hDataBound, fun c =>
        ⟨(congrFun (hLogBound46 false) c).symm, (congrFun (hLogBound46 true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.ev_eq_matrix_expression i).symm⟩ (fun h => cartanForm_map_one (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (hProductBound Z ((normExponent (by omega)).trans hDAux)) ((eval_reindexed_poly _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) hDSpec
  clear R hOneLeY y2 hKPow E2 hk Eq hQCondition
  replace hASpec := fun p hp => hASpec _ (hPointCondition p hp).1.2 (s1.mem p hp).1
  have hCondEq : ∀ j (v : Point3 (augmentedCoordinates g r)), cond j (principalSymmetricBlock true v) (principalSymmetricBlock false v) = principalSymmetricBlock j v := fun j v => j.rec rfl rfl
  have hPointwiseBound := fun p hp j => hCondEq j _ ▸ cond_mem_grid_and_coords (hPointCondition p hp).2.2 j
  have hTwoLeXReal : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 hTwoLeX
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨cartanForm_map_one, ⟨size p1 (rename6 (hProductBound _ le_rfl) _) (le_trans ?_ (normExponent (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(hPointCondition p hp).2.1 ▸ ((hAuxRel2 g r g r).1 _ _).1.2 ⟨(hPointwiseBound p hp _).1, (hPointwiseBound p hp _).1⟩, (hPointCondition p hp).2.1⟩,
    fun γ => ⟨(hFrame γ).1, (hFrame γ).2.1, fun j => ((b.mem _).1 ((hFrame γ).2.2 j).1).1⟩, fun w => (hSetCondition w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self hTwoLeX).le).trans
        ((pow_add _ _ _).ge.trans (normExponent (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (hPointwiseBound p hp j).1
      (hASpec p hp).1 (hASpec p hp).2.1 (one hR) ((hASpec p hp).2.2 R hR hw).1 (hPointwiseBound p hp j).2.1 (hPointwiseBound p hp j).2.2 ?_,
    ⟨hTwoLeC * (2 * X + X * A), fun p hp R hR hw hh j i i' => (hBoth I C X t _ _ _ j _ _ (hPointwiseBound p hp j).1 (hASpec p hp).1 C0
      (hASpec p hp).2.1 (one hR) ((hASpec p hp).2.2 R hR hw).1 (hPointwiseBound p hp j).2.1 (hPointwiseBound p hp j).2.2
      (((hASpec p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (hFrame γ).2.2 j, fun p hp => ⟨(hPointCondition p hp).2.2, (hPointCondition p hp).1.2⟩, hQRelation⟩, hEvalLower⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hTwoLeX).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self hTwoLeX).le).trans ((pow_succ _ _).ge.trans
      (normExponent (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, e3, hPointSpec⟩ := hPointCondition p hp
    obtain ⟨k, d, k1_2, k2, hDSpec2, hDCondition⟩ := exists_number_field_and_denominator p1 h3 D.mod φ hW (e1 ▸ h)
    have hXLePowNu := (pow_one X).ge.trans (normExponent (by omega))
    have hOneLePowAddW : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, hArithmeticBound⟩ := ar I c₀ _ _ _ k d _ _ hPointSpec hDSpec2 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ hDCondition i) (he X _ _ W hTwoLeX hXLePowNu hW k2).2
    simp only [hCondEq] at hArithmeticBound
    refine ⟨⟨N', e3 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ hOneLePowAddW (by omega)))⟩, fun j =>
      (hArithmeticBound j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ hOneLePowAddW (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end MixedShimura2.UniformizationLift
