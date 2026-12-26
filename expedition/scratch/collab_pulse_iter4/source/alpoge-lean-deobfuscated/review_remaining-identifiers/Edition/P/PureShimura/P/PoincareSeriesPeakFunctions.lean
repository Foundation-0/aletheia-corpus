/- Reading edition
Proves comparison inequalities for a kernel ρ and a displacement on a symmetric domain,
then uses them with summation bounds over separated points to show Poincaré-type series
are automorphic and to assemble peak functions.
-/

import Mathlib
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
import P.PureShimura.V.VanishingOrderAndIntegralDescent
import P.PureShimura.P.PoincareSeriesLocalApproximation
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex Filter Topology
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2 ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (arithmeticAction_mul_apply arithmeticAction_mem_of_terms finite_coord_valuations_below_one action_mul6 matrixPointMap_mem_polyGrowth base_point_mem_domain one_le_one_add_norm3 arithmeticAction_one_apply)
open Z.Lower (isAut_unipotent_real)

section Approximation6
variable {D : Datum2} {x y z : Vec2 D.n ℝ} {c k : ℕ} {γ : IntGL D.n} {ι : Type}

def RhoComparison (c : ℕ) (D : Datum2) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho2 D x y ∧ rho2 D x y * (1 + domainSeparation D y x / c) ≤ 1 ∧
  1 ≤ rho2 D x y * (1 + domainSeparation D y x) ^ c ∧ domainSeparation D y x = domainSeparation D x y ∧ ∀ v, hPolar D x v ≤ (1 + √(domainSeparation D y x)) ^ c * hPolar D y v
def SeparatedSumBound (c : ℕ) (D : Datum2) : Prop := ∀ (ι : Type) (q : ι → Vec2 D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ domainSeparation D (q i) (q j)) → (∀ i ∈ s, R ≤ domainSeparation D x (q i)) →
    ∑ i ∈ s, √(rho2 D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem dist_self_eq_zero : domainSeparation D x x = 0 := by simp [domainSeparation, hPolar]
theorem separated_sum_bound_of_chart_bounds (h : uniformAuxiliaryChartBounds) : forAllBoundedDimensions SeparatedSumBound := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 hrZeroCond hExpLe24 sep hSep9 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(rho2 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, dist_self_eq_zero]))]
  refine a.2 D l δ R k _ x hx d0 d1 hrZeroCond hExpLe24 fun y m => ?_
  obtain ⟨i, hiMem, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, hSep9 i hiMem, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem hodge_form_pos_def (h : x ∈ D.X) : (D.twistedKillingForm x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem hodge_norm_nonneg (h : x ∈ D.X) (v : Vec2 D.n ℝ) : 0 ≤ hPolar D x v := (hodge_form_pos_def h).posSemidef.dotProduct_mulVec_nonneg v
theorem dist_nonneg3 (h : x ∈ D.X) : 0 ≤ domainSeparation D x y := hodge_norm_nonneg h _
theorem RhoComparison.degree_blockSum_ge (N : RhoComparison c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : domainSeparation D x z ≤ 2 * domainSeparation D x y + 2 * ((1 + √(domainSeparation D x y)) ^ c * domainSeparation D y z) := by
  have a := hodge_norm_nonneg hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [domainSeparation.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [domainSeparation]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [hPolar, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem dist_eq_quadratic_form : domainSeparation D x y = (y - x) ⬝ᵥ D.twistedKillingForm x *ᵥ (y - x) := rfl
theorem gram_norm_nonneg (u : Vec2 D.n ℝ) : 0 ≤ blockMinGram D u := norm_nonneg _
attribute [local irreducible] rho2 domainSeparation EntrywiseAnalyticAt.blockMinGram Datum2.idx5
theorem RhoComparison.hTriangleMeet (N : RhoComparison c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : domainSeparation D x y ≤ 1) : domainSeparation D x z ≤ 2 * domainSeparation D x y + 2 * (2 ^ c * domainSeparation D y z) :=
  (N.degree_blockSum_ge hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (dist_nonneg3 hy)) zero_le_two))
theorem RhoComparison.value_le_one (N : RhoComparison c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : rho2 D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (dist_nonneg3 hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem RhoComparison.composeLeft (N : RhoComparison c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    rho2 D x z ^ c ≤ (2 * (1 + √(domainSeparation D y x)) ^ (c + 2) * c) ^ c * rho2 D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨hProdB, -, hScaledLe, hANOneLe, -⟩ := N y hy z hz
  have t := N.degree_blockSum_ge (z := z) hy hx
  have d0 := dist_nonneg3 (y := z) hx
  have d1 := dist_nonneg3 (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [hANOneLe] at hScaledLe
  nth_rw 1 [← Real.sq_sqrt (dist_nonneg3 (y := x) hy)] at t
  have s0 := Real.sqrt_nonneg (domainSeparation D y x)
  generalize √(domainSeparation D y x) = s at t s0 ⊢
  have hOneLePow := one_le_pow₀ (n := c) (le_add_of_nonneg_right s0 : 1 ≤ 1 + s)
  have e : 1 + domainSeparation D y z ≤ 2 * (1 + s) ^ (c + 2) * (c + domainSeparation D x z) := by
    rw [pow_add]
    generalize (1 + s) ^ c = w at t hOneLePow ⊢
    calc _ ≤ 2 * (1 * (1 + s) ^ 2) * 1 + 2 * (w * 1) * domainSeparation D x z := by nlinarith
      _ ≤ 2 * (w * (1 + s) ^ 2) * c + 2 * (w * (1 + s) ^ 2) * domainSeparation D x z := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ rho2 D x z ^ c * (rho2 D y z * (2 * (1 + s) ^ (c + 2) * (c + domainSeparation D x z)) ^ c) := le_mul_of_one_le_right (by positivity)
        (hScaledLe.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e c) hProdB.le))
    _ = (2 * (1 + s) ^ (c + 2) * (rho2 D x z * (c + domainSeparation D x z))) ^ c * rho2 D y z := by
        generalize 2 * (1 + s) ^ (c + 2) = A
        generalize c + domainSeparation D x z = B
        ring
    _ ≤ _ := by gcongr
theorem norm_hasSum_le_of_partial_bound {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem pow_le_sqrt_pow_of_le_one2 {g : ℝ} (hStepAux5 : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ hStepAux5 g1) two_ne_zero)

variable (cn : ProjectiveThetaImageInvariance) (modelDim3 : ModelDimensionFormula)
include cn
theorem dist_invariant_of_aut (h : IsAut2 D.L D.y₀ γ) : domainSeparation D (act2 γ x) (act2 γ y) = domainSeparation D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [dist_eq_quadratic_form, dist_eq_quadratic_form, act2, act2, ← mulVec_sub, EntrywiseAnalyticAt.P.twisted_killing_transpose_conj a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def kernelTerm (k : ℕ) (p : Vec2 D.n ℝ) (γ : IntGL D.n) (x : Vec2 D.n ℝ) : ℂ := √(blockMinGram D p ^ k) / D.idx5 (tensor2 D p * domainActionMatrix D γ) x ^ k
include modelDim3
theorem kernel_term_norm_eq (h : γ ∈ D.level2 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.idx5 (tensor2 D y * domainActionMatrix D γ) x ≠ 0 ∧
    ‖kernelTerm k y γ x‖ * √(blockMinGram D x ^ k) = √(rho2 D x (act2 γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, act2 γ z = y := ⟨_, arithmeticAction_mem_of_terms (isAut_unipotent_real (inv_mem h)) hy, LinearGroup.arithmetic_action_inv_apply2 γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (modelDim3 D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (isAut_unipotent_real h))
  rw [realScaledPeriod, realScaledPeriod, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = domainActionMatrix D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((finite_coord_valuations_below_one cn (isAut_unipotent_real h) hx).2.1 (tensor2 D (act2 γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @gram_norm_nonneg D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (finite_coord_valuations_below_one cn (isAut_unipotent_real h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [LinearGroup.arithmetic_action_inv_apply2, rho2, ← e, ← (finite_coord_valuations_below_one cn (isAut_unipotent_real h) hz).2.2, kernelTerm, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp


omit cn modelDim3 in
theorem holomorphic_mul3 {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity fun x => f x * g x := by
  obtain ⟨φ, a, b⟩ := hf
  obtain ⟨φ', a', b'⟩ := hg
  exact ⟨fun v => φ v * φ' v, a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩

theorem poincare_series_automorphic (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (N : RhoComparison c D) (c0 : 0 < c) {Γ : Subgroup (IntGL D.n)} (le : Γ ≤ D.level2 3) (hy : y ∈ D.X)
    {e : ℕ} (hExpLe24 : c * e * 2 ≤ k) (scaleChain : Summable fun γ : Γ => √(rho2 D D.y₀ (act2 γ.1⁻¹ y) ^ (e * 2)))
    {ψ : Vec2 D.n ℝ → ℂ} (hψ : ψ ∈ D.polynomialGrowthFunctions) {B : ℝ} (hPsiBound2 : ∀ x ∈ D.X, ‖ψ x‖ ≤ B) :
    GeometricPointStabilizers.isAutomorphicOfWeight D Γ k fun x => ∑' γ : Γ, ψ (act2 γ.1 x) * kernelTerm k y γ.1 x := by
  obtain ⟨ch, -⟩ := height_bound_of_offdiag D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, hAProp, hA⟩ := FunctionalTranscendence.BoundedDomainChart.exists_biadditive_polarization (toBilin' (D.twistedKillingForm D.y₀))
  have hBNonneg : 0 ≤ B := (norm_nonneg _).trans (hPsiBound2 _ base_point_mem_domain)
  have tb : ∀ (γ : Γ), ∀ x ∈ D.X, ‖kernelTerm k y γ.1 x‖ ≤ √(rho2 D D.y₀ (act2 γ.1⁻¹ y) ^ (e * 2)) *
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k) * (1 + ‖x‖) ^ ((c + 2) * c * e + n * k) := by
    intro γ x q
    have m := arithmeticAction_mem_of_terms (isAut_unipotent_real (inv_mem (le γ.2))) hy
    obtain ⟨hStepAux5, g1, -, g2, -⟩ := g x q
    have hrZeroCond := (N x q _ m).1
    have r1 := (N _ base_point_mem_domain _ m).1
    have s : 1 + √(domainSeparation D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (one_le_one_add_norm3 x) ((Real.sqrt_le_sqrt (((dist_eq_quadratic_form.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul hAProp.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖kernelTerm k y γ.1 x‖ ≤ ‖kernelTerm k y γ.1 x‖ * (√(blockMinGram D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            hStepAux5.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (pow_le_sqrt_pow_of_le_one2 hStepAux5.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * rho2 D D.y₀ (act2 γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (kernel_term_norm_eq cn modelDim3 (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one hrZeroCond.le (N.value_le_one q m) hExpLe24)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.composeLeft c0 q base_point_mem_domain m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  refine ⟨(EntrywiseAnalyticAt.P.tsum_mem_polynomialGrowth ch (F := fun (γ : Γ) x => ψ (act2 γ.1 x) * kernelTerm k y γ.1 x) (q := (c + 2) * c * e + n * k)
    (fun γ => holomorphic_mul3 (EntrywiseAnalyticAt.P.polyGrowth_comp_arithmeticAction ch (isAut_unipotent_real (le γ.2)) hψ).1 (EntrywiseAnalyticAt.P.holomorphic_div_pow ((EntrywiseAnalyticAt.P.relMatrix D).algebraMap_mem _).1
      (matrixPointMap_mem_polyGrowth cn _).1 (fun x q => (kernel_term_norm_eq (k := 0) cn modelDim3 (le γ.2) q hy).1) k))
    ((scaleChain.mul_right (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)).mul_left B)
    fun γ => ⟨mul_nonneg hBNonneg (by positivity), fun x q => ?_⟩).1, fun δ d x q => ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (hPsiBound2 _ (arithmeticAction_mem_of_terms (isAut_unipotent_real (le γ.2)) q)) (tb γ x q) (norm_nonneg _) hBNonneg
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show ψ (act2 γ.1 (act2 δ x)) * kernelTerm k y γ.1 (act2 δ x) =
      D.idx5 (domainActionMatrix D δ) x ^ k * (ψ (act2 (γ.1 * δ) x) * kernelTerm k y (γ.1 * δ) x)
    rw [arithmeticAction_mul_apply, kernelTerm, kernelTerm, action_mul6, ← mul_assoc (tensor2 D y), (finite_coord_valuations_below_one cn (isAut_unipotent_real (le d)) q).2.1, mul_pow, ← div_div,
      mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_unipotent_real (le d)) q).1)]

end Approximation6

theorem cubic_le_pow_of_large (K V k : ℕ) (K1 : 1 ≤ K) (hOneLeV2 : 1 ≤ V) (hk : 16 * 32 ^ 3 * K * V ^ 4 ≤ k) :
    (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4) := by
  obtain ⟨j, hj⟩ : ∃ j, j = k / 16 := ⟨_, rfl⟩
  have a1 : 32 ^ 3 * K * V ^ 4 * 16 ≤ k := le_of_eq_of_le (by ring) hk
  have hjLower : 32 ^ 3 * K * V ^ 4 ≤ j := hj ▸ (Nat.le_div_iff_mul_le (by norm_num)).2 a1
  have p1 : 1 ≤ 32 ^ 3 * K * V ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hkLe : k ≤ 32 * j := by omega
  have h4 : 4 * j ≤ k / 4 := by omega
  have nat : K * k ^ 3 * V ^ 4 ≤ j ^ 4 := calc
    K * k ^ 3 * V ^ 4 ≤ K * (32 * j) ^ 3 * V ^ 4 := by gcongr
    _ = (32 ^ 3 * K * V ^ 4) * j ^ 3 := by ring
    _ ≤ j * j ^ 3 := by gcongr
    _ = j ^ 4 := by ring
  have hVPos3 : (0 : ℝ) < V := by exact_mod_cast hOneLeV2
  have h1 : (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast nat
  have hInvVNonneg : (0 : ℝ) ≤ 1 / V := div_nonneg zero_le_one hVPos3.le
  have h2 : (j : ℝ) / V ≤ (1 + 1 / (V : ℝ)) ^ j := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / V) j
    rw [mul_one_div] at this
    linarith
  calc (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := h1
    _ ≤ ((1 + 1 / (V : ℝ)) ^ j) ^ 4 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hVPos3.le) h2 4
    _ = (1 + 1 / (V : ℝ)) ^ (4 * j) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h4

theorem mul_le_of_half_le_factor {a g s S B : ℝ} (a0 : 0 ≤ a) (hStepAux5 : 0 ≤ g) (s1 : 1 / 2 ≤ s) (e : a * (g * s) ≤ B * S) :
    a * g ≤ 2 * B * S := by
  nlinarith [mul_nonneg (mul_nonneg a0 hStepAux5) (sub_nonneg.2 s1)]

theorem one_add_pow_le_three {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (h : m * t ≤ 1) : (1 + t) ^ m ≤ 3 := by
  calc (1 + t) ^ m ≤ Real.exp t ^ m := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) m
    _ = Real.exp (m * t) := (Real.exp_nat_mul t m).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem inv_div_eq_one_div_nat_cast (shift_invariant_of_le : ℝ) (T c₀ c₂ : ℕ) (baseMultiplicity : (T : ℝ) = shift_invariant_of_le) (WeightControlled : 0 < shift_invariant_of_le) (c2 : 0 < c₂) :
    shift_invariant_of_le⁻¹ / 2 ^ (c₀ + 2) / c₂ = 1 / ((T * 2 ^ (c₀ + 2) * c₂ : ℕ) : ℝ) := by
  subst baseMultiplicity
  have : (0 : ℝ) < c₂ := by exact_mod_cast c2
  push_cast
  field_simp

theorem weighted_tail_le_inv_cube (K V k c₀ c₂ : ℕ) (R : ℝ) (hRatio17 : R / c₂ = 1 / (V : ℝ)) (hKEq4 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂)
    (ar : (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4)) (k1_2 : 1 ≤ k) :
    2 * (1 + (c₀ : ℝ)) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4)) ≤ 1 / (k : ℝ) ^ 3 := by
  have hVPos3 : (0 : ℝ) ≤ 1 / (V : ℝ) := by positivity
  have hkPos : (0 : ℝ) < k := by exact_mod_cast k1_2
  rw [hRatio17, ← mul_div_assoc, ← mul_assoc, ← hKEq4, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact ar

set_option maxHeartbeats 1000000 in
theorem peak_function_assembly_holds (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : peakFunctionAssembly := fun modelDim3 nu ta hBound41 n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := separated_sum_bound_of_chart_bounds ta n
  obtain ⟨growthExponent, hBound41⟩ := hBound41 n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  refine ⟨4 * growthExponent + A + K, fun D X hn hs hX Z k y b ℓ hy2 hk hb hl => ?_⟩
  have hy : y ∈ D.X := hy2.1
  have N : RhoComparison c₀ D := fun x a y b => let ⟨u1, hLeMul3, hMemCover2, u4, _⟩ := nu D hn x a y b
    ⟨u1, hLeMul3, hMemCover2, ((modelDim3 D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ growthExponent := ⟨_, rfl⟩
  rw [← hW] at hk
  have hPowDiv2 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hKBounds : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have hKLeA : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have hATPowLeK : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * growthExponent) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left hPowDiv2 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * growthExponent) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * growthExponent + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have hALeATPow : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have hCTwoLeK : c₂ ≤ k := by omega
  have hCProdLeK : c₀ * c₂ * 2 ≤ k := by omega
  have hCZeroLeK : c₀ ≤ k := by omega
  have k1_2 : 1 ≤ k := by omega
  have hFourTLeK : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨shift_invariant_of_le, hTRealEq⟩ : ∃ shift_invariant_of_le : ℝ, shift_invariant_of_le = ((X : ℝ) + Z + 2) ^ growthExponent := ⟨_, rfl⟩
  have hTCastEq : (T : ℝ) = shift_invariant_of_le := by rw [hTRealEq, hT, hW]; push_cast; ring
  have WeightControlled : 0 < shift_invariant_of_le := hTCastEq ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have hOneLeTReal : 1 ≤ shift_invariant_of_le := hTCastEq ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = shift_invariant_of_le⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 WeightControlled
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ hOneLeTReal
  have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast k1_2
  have hOneLeKDelta : 1 ≤ (k : ℝ) * δ := by
    have : shift_invariant_of_le ≤ k := hTCastEq ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ WeightControlled, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ hOneLeKDelta (by positivity)]) _
  have hDeltaLeDisplacement : ∀ γ : IntGL D.n, γ ∈ D.level2 3 → γ ≠ 1 → δ ≤ domainSeparation D y (act2 γ y) := fun γ m ne => by
    have := ((hBound41 D X hn hs hX 3 Z y hy2).2 γ m ne (dvd_refl 3)).1
    rw [← hTRealEq] at this
    refine le_of_mul_le_mul_left ?_ WeightControlled
    rw [hδ, mul_inv_cancel₀ WeightControlled.ne']
    exact this
  have hOrbitSeparation : ∀ γ γ' : D.level2 3, γ ≠ γ' → δ ≤ domainSeparation D (act2 γ.1⁻¹ y) (act2 γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← dist_invariant_of_aut cn (isAut_unipotent_real γ.2), ← arithmeticAction_mul_apply, ← arithmeticAction_mul_apply, mul_inv_cancel, arithmeticAction_one_apply]
    exact hDeltaLeDisplacement _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have baseMultiplicity : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.level2 3)) (x : Vec2 D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ domainSeparation D x (act2 γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(rho2 D x (act2 γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx hrZeroCond hExpLe24 hSep9 => ta D hn (D.level2 3) (fun γ => act2 γ.1⁻¹ y) δ R k' s x hx d0 d1 hrZeroCond hExpLe24
      (fun γ => ⟨arithmeticAction_mem_of_terms (isAut_unipotent_real (inv_mem γ.2)) hy, fun γ' ne => hOrbitSeparation γ γ' ne⟩) hSep9
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, hPowerBound, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (hPowerBound.trans ?_))
    calc (c₀ : ℝ) * min 1 (domainSeparation D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : Vec2 D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have hPsiBound2 : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.polynomialGrowthFunctions := ⟨((modelDim3 D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact hPsiBound2 x hx⟩
  have scaleChain : Summable fun γ : D.level2 3 => √(rho2 D D.y₀ (act2 γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      baseMultiplicity 0 (c₂ * 2) s _ base_point_mem_domain le_rfl (by omega) fun _ _ => dist_nonneg3 base_point_mem_domain
  have hSqrtGramPos : ∀ x ∈ D.X, 0 < √(blockMinGram D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have hWeightedTermBound : ∀ x ∈ D.X, ∀ γ : D.level2 3, ‖ψ (act2 γ.1 x) * kernelTerm k y γ.1 x‖ * √(blockMinGram D x ^ k) ≤
      (1 + c₀) * √(rho2 D x (act2 γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (kernel_term_norm_eq cn modelDim3 γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (hPsiBound2 _ (arithmeticAction_mem_of_terms (isAut_unipotent_real γ.2) hx)) (Real.sqrt_nonneg _)
  have hPsiMulSummable : ∀ x ∈ D.X, Summable fun γ : D.level2 3 => ψ (act2 γ.1 x) * kernelTerm k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      baseMultiplicity 0 k s x hx le_rfl hCTwoLeK fun _ _ => dist_nonneg3 hx).mul_left (1 + (c₀ : ℝ))).div_const (√(blockMinGram D x ^ k)))
      fun γ => (le_div_iff₀ (hSqrtGramPos x hx)).2 (hWeightedTermBound x hx γ)
  refine ⟨fun x => ∑' γ : D.level2 3, ψ (act2 γ.1 x) * kernelTerm k y γ.1 x,
    poincare_series_automorphic cn modelDim3 height_bound_of_offdiag N p0 le_rfl hy (e := c₂) hCProdLeK scaleChain hψ hPsiBound2, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (hPsiMulSummable x hx).hasSum.mul_right (√(blockMinGram D x ^ k) : ℂ)
    have := norm_hasSum_le_of_partial_bound hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hWeightedTermBound x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (baseMultiplicity 0 k s x hx le_rfl hCTwoLeK fun _ _ => dist_nonneg3 hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * growthExponent + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * growthExponent + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have hDistLeInvSq : domainSeparation D y x ≤ 1 / k ^ 2 := dist_eq_quadratic_form.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have hInvSqLeQuarterDelta : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have hFourTRealLeK : 4 * shift_invariant_of_le ≤ (k : ℝ) := by rw [← hTCastEq]; exact_mod_cast hFourTLeK
      rw [hδ, show shift_invariant_of_le⁻¹ / 4 = 1 / (4 * shift_invariant_of_le) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hDistLeOne : domainSeparation D y x ≤ 1 := hDistLeInvSq.trans (hInvSqLeQuarterDelta.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have hRNonneg : 0 ≤ R := hR ▸ by positivity
    have hSep9 : ∀ γ : D.level2 3, γ ≠ 1 → R ≤ domainSeparation D x (act2 γ.1⁻¹ y) := fun γ ne => by
      have a := hDeltaLeDisplacement _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : domainSeparation D y (act2 γ.1⁻¹ y) ≤ 2 * domainSeparation D y x + 2 * (2 ^ c₀ * domainSeparation D x (act2 γ.1⁻¹ y)) := N.hTriangleMeet hy hx hDistLeOne
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.idx5 (tensor2 D y) x ^ k / (√(blockMinGram D y ^ k) : ℂ) := ⟨_, rfl⟩
    have hPairAux := ((modelDim3 D y hy).2.2.1 x hx).2.1
    have s0 : (√(blockMinGram D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hSqrtGramPos y hy).ne'
    have h1 : kernelTerm k y 1 x * G = 1 := by
      rw [hG, kernelTerm, show domainActionMatrix D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have hNormGMulSqrtRho : ‖G‖ * √(rho2 D x y ^ k) = √(blockMinGram D x ^ k) := by
      have t1 := (kernel_term_norm_eq (k := k) cn modelDim3 (one_mem (D.level2 3)) hx hy).2
      rw [inv_one, EntrywiseAnalyticAt.P.arithmeticAction_one_apply] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ rho2 D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have hDistNonneg : 0 ≤ domainSeparation D y x := dist_nonneg3 hy
      have hDistPowBound : (1 + domainSeparation D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have hExponentMulInvSqLeOne : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCZeroLeK) (by positivity)
      have e1 : (1 + domainSeparation D y x) ^ (c₀ * k) ≤ 3 := hDistPowBound.trans (one_add_pow_le_three (by positivity) hExponentMulInvSqLeOne)
      have hrZeroCond : 0 ≤ rho2 D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ rho2 D x y ^ k * (1 + domainSeparation D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have hRhoMulPowBound : rho2 D x y ^ k * (1 + domainSeparation D y x) ^ (c₀ * k) ≤ rho2 D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 hrZeroCond
      linarith
    have sr : 1 / 2 ≤ √(rho2 D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.level2 3, ‖ψ (act2 γ.1 x) * kernelTerm k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(rho2 D x (act2 γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact mul_le_of_half_le_factor (norm_nonneg _) (norm_nonneg _) sr (by rw [hNormGMulSqrtRho]; exact hWeightedTermBound x hx γ)
    have h := (hPsiMulSummable x hx).hasSum.mul_right G
    have t1 : ψ (act2 (1 : D.level2 3).1 x) * kernelTerm k y (1 : D.level2 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, arithmeticAction_one_apply, mul_assoc, h1, mul_one]
    have key := norm_hasSum_le_of_partial_bound (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.level2 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((baseMultiplicity R k (s.erase 1) x hx hRNonneg hCTwoLeK fun γ m => hSep9 γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have hOneLeV2 : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := cubic_le_pow_of_large K V k K1 hOneLeV2 (le_of_eq_of_le (by rw [hA, hV]; ring) hATPowLeK)
    have hRDivCTwoEq : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact inv_div_eq_one_div_nat_cast shift_invariant_of_le T c₀ c₂ hTCastEq WeightControlled p2
    have hKEq4 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact weighted_tail_le_inv_cube K V k c₀ c₂ R hRDivCTwoEq hKEq4 ar k1_2

end PureShimura2.SubdataAndModularForms
