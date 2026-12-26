/- Reading edition
Defines a quadratic distance from a positive definite twisted Killing form and proves
nonnegativity, invariance and triangle-type bounds. It then shows that the Poincaré-type
sum of rescaled terms is automorphic of the given weight.
-/

import P.PureShimura.V.VanishingOrderAndIntegralDescent
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
import P.PureShimura.P.PoincareSeriesLocalApproximation
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex Filter Topology PureShimura2.SubdataAndModularForms
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix tensor2 blockMinGram ProjectiveThetaImageInvariance)
open PureShimura2.EntrywiseAnalyticAt.P (arithmeticAction_mul_apply arithmeticAction_mem_of_terms finite_coord_valuations_below_one action_mul6 matrixPointMap_mem_polyGrowth base_point_mem_domain one_le_one_add_norm3)
open Z.Lower (isAut_unipotent_real)
variable {D : Datum2} {x y z : Vec2 D.n ℝ} {c k : ℕ} {γ : IntGL D.n} {ι : Type}

def IsPlaneNorm (c : ℕ) (D : Datum2) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho2 D x y ∧ rho2 D x y * (1 + domainSeparation D y x / c) ≤ 1 ∧
  1 ≤ rho2 D x y * (1 + domainSeparation D y x) ^ c ∧ domainSeparation D y x = domainSeparation D x y ∧ ∀ v, hPolar D x v ≤ (1 + √(domainSeparation D y x)) ^ c * hPolar D y v
def SeparationBoundData (c : ℕ) (D : Datum2) : Prop := ∀ (ι : Type) (q : ι → Vec2 D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ domainSeparation D (q i) (q j)) → (∀ i ∈ s, R ≤ domainSeparation D x (q i)) →
    ∑ i ∈ s, √(rho2 D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem domainDist_self : domainSeparation D x x = 0 := by simp [domainSeparation, hPolar]
theorem hTLeL (h : uniformAuxiliaryChartBounds) : forAllBoundedDimensions SeparationBoundData := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 hrZeroCond hCELe sep hCond => by
  classical
  rw [← Finset.sum_image (f := fun y => √(rho2 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, domainDist_self]))]
  refine a.2 D l δ R k _ x hx d0 d1 hrZeroCond hCELe fun y m => ?_
  obtain ⟨i, hiMem, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, hCond i hiMem, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem twistedKillingForm_posDef (h : x ∈ D.X) : (D.twistedKillingForm x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem domainPairMatrix_quadForm_nonneg (h : x ∈ D.X) (v : Vec2 D.n ℝ) : 0 ≤ hPolar D x v := (twistedKillingForm_posDef h).posSemidef.dotProduct_mulVec_nonneg v
theorem domainDist_nonneg (h : x ∈ D.X) : 0 ≤ domainSeparation D x y := domainPairMatrix_quadForm_nonneg h _
theorem IsPlaneNorm.degree_blockSum_ge (N : IsPlaneNorm c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : domainSeparation D x z ≤ 2 * domainSeparation D x y + 2 * ((1 + √(domainSeparation D x y)) ^ c * domainSeparation D y z) := by
  have a := domainPairMatrix_quadForm_nonneg hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [domainSeparation.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [domainSeparation]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [hPolar, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem domainDist_eq_quadratic : domainSeparation D x y = (y - x) ⬝ᵥ D.twistedKillingForm x *ᵥ (y - x) := rfl
theorem blockMinGram_nonneg3 (u : Vec2 D.n ℝ) : 0 ≤ blockMinGram D u := norm_nonneg _
attribute [local irreducible] rho2 domainSeparation EntrywiseAnalyticAt.blockMinGram Datum2.idx5
theorem IsPlaneNorm.dist_quasi_triangle_of_near (N : IsPlaneNorm c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : domainSeparation D x y ≤ 1) : domainSeparation D x z ≤ 2 * domainSeparation D x y + 2 * (2 ^ c * domainSeparation D y z) :=
  (N.degree_blockSum_ge hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (domainDist_nonneg hy)) zero_le_two))
theorem IsPlaneNorm.value_le_one (N : IsPlaneNorm c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : rho2 D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (domainDist_nonneg hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem IsPlaneNorm.composeLeft (N : IsPlaneNorm c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    rho2 D x z ^ c ≤ (2 * (1 + √(domainSeparation D y x)) ^ (c + 2) * c) ^ c * rho2 D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨hProdB, -, hScaledLe, hANOneLe, -⟩ := N y hy z hz
  have t := N.degree_blockSum_ge (z := z) hy hx
  have d0 := domainDist_nonneg (y := z) hx
  have d1 := domainDist_nonneg (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [hANOneLe] at hScaledLe
  nth_rw 1 [← Real.sq_sqrt (domainDist_nonneg (y := x) hy)] at t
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
theorem norm_le_of_hasSum_of_sum_norm_le {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem pow_le_sqrt_pow_of_le_one {g : ℝ} (hStepAux5 : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ hStepAux5 g1) two_ne_zero)

variable (cn : ProjectiveThetaImageInvariance) (modelDim2 : ModelDimensionFormula)
include cn
theorem dist_action_eq_of_isAut (h : IsAut2 D.L D.y₀ γ) : domainSeparation D (act2 γ x) (act2 γ y) = domainSeparation D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [domainDist_eq_quadratic, domainDist_eq_quadratic, act2, act2, ← mulVec_sub, EntrywiseAnalyticAt.P.twisted_killing_transpose_conj a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def automorphyFactor4 (k : ℕ) (p : Vec2 D.n ℝ) (γ : IntGL D.n) (x : Vec2 D.n ℝ) : ℂ := √(blockMinGram D p ^ k) / D.idx5 (tensor2 D p * domainActionMatrix D γ) x ^ k
include modelDim2
theorem poincare_term_ne_zero_and_norm (h : γ ∈ D.level2 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.idx5 (tensor2 D y * domainActionMatrix D γ) x ≠ 0 ∧
    ‖automorphyFactor4 k y γ x‖ * √(blockMinGram D x ^ k) = √(rho2 D x (act2 γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, act2 γ z = y := ⟨_, arithmeticAction_mem_of_terms (isAut_unipotent_real (inv_mem h)) hy, LinearGroup.arithmetic_action_inv_apply2 γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (modelDim2 D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (isAut_unipotent_real h))
  rw [realScaledPeriod, realScaledPeriod, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = domainActionMatrix D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((finite_coord_valuations_below_one cn (isAut_unipotent_real h) hx).2.1 (tensor2 D (act2 γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @blockMinGram_nonneg3 D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (finite_coord_valuations_below_one cn (isAut_unipotent_real h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [LinearGroup.arithmetic_action_inv_apply2, rho2, ← e, ← (finite_coord_valuations_below_one cn (isAut_unipotent_real h) hz).2.2, automorphyFactor4, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp

theorem tensorEval (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (N : IsPlaneNorm c D) (c0 : 0 < c) {Γ : Subgroup (IntGL D.n)} (le : Γ ≤ D.level2 3) (hy : y ∈ D.X) {e : ℕ}
    (hCELe : c * e * 2 ≤ k) (scaleChain : Summable fun γ : Γ => √(rho2 D D.y₀ (act2 γ.1⁻¹ y) ^ (e * 2))) :
    GeometricPointStabilizers.isAutomorphicOfWeight D Γ k fun x => ∑' γ : Γ, automorphyFactor4 k y γ.1 x := by
  obtain ⟨ch, -⟩ := height_bound_of_offdiag D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, hAProp, hA⟩ := FunctionalTranscendence.BoundedDomainChart.exists_biadditive_polarization (toBilin' (D.twistedKillingForm D.y₀))
  refine ⟨(EntrywiseAnalyticAt.P.tsum_mem_polynomialGrowth ch (q := (c + 2) * c * e + n * k) (fun γ => EntrywiseAnalyticAt.P.holomorphic_div_pow ((EntrywiseAnalyticAt.P.relMatrix D).algebraMap_mem _).1 (matrixPointMap_mem_polyGrowth cn _).1
    (fun x q => (poincare_term_ne_zero_and_norm (k := 0) cn modelDim2 (le γ.2) q hy).1) k) (scaleChain.mul_right
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)) fun γ => ⟨by positivity, fun x q => ?_⟩).1,
    fun δ d x q => ?_⟩
  · have m := arithmeticAction_mem_of_terms (isAut_unipotent_real (inv_mem (le γ.2))) hy
    obtain ⟨hStepAux5, g1, -, g2, -⟩ := g x q
    have hrZeroCond := (N x q _ m).1
    have r1 := (N _ base_point_mem_domain _ m).1
    have s : 1 + √(domainSeparation D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (one_le_one_add_norm3 x) ((Real.sqrt_le_sqrt (((domainDist_eq_quadratic.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul hAProp.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖automorphyFactor4 k y γ.1 x‖ ≤ ‖automorphyFactor4 k y γ.1 x‖ * (√(blockMinGram D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            hStepAux5.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (pow_le_sqrt_pow_of_le_one hStepAux5.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * rho2 D D.y₀ (act2 γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (poincare_term_ne_zero_and_norm cn modelDim2 (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one hrZeroCond.le (N.value_le_one q m) hCELe)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.composeLeft c0 q base_point_mem_domain m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show automorphyFactor4 k y γ.1 _ = D.idx5 (domainActionMatrix D δ) x ^ k * automorphyFactor4 k y (γ.1 * δ) x
    rw [automorphyFactor4, automorphyFactor4, action_mul6, ← mul_assoc, (finite_coord_valuations_below_one cn (isAut_unipotent_real (le d)) q).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_unipotent_real (le d)) q).1)]

end PureShimura2.AlgebraicIdempotentExists.Q
