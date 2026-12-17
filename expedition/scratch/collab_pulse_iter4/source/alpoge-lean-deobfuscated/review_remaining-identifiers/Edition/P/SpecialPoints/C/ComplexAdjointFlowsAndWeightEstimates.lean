/- Reading edition
Combines real and imaginary coordinate formulas for adjoint exponentials with an upper
half-plane estimate to bound weighted quadratic forms along imaginary flows.
-/

import P.SpecialPoints.S.ShortSlTwoWeightsAndCartanBounds
import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.C.CuspShiftMovedPoints
import P.PureShimura.C.ComplexStructureProjectors
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.K.KillingFormDomainInstance

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.ChartBounds
open PureShimura2 PureShimura2.Datum2 PureShimura2.L Matrix Complex Filter Topology
open PureShimura2.N.A (IsZeroWeightSupported cartanInnerProduct)
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.N.NilpotentOrbitDegeneration (killingBilin twistTerm isLocalThetaSystem_of_mem mk_eq_of_eventuallyEq)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff left_auxiliary_condition_proof)
open PureShimura2.EntrywiseAnalyticAt.Y (chosenPoint movesTo_movedPoint sigma_equivariant chosenPoint_eq rational_action_mul e2_zero3 eq_mulVec_of_movesTo_real grw realMatrix_mulVec_ofReal coeff_monomial_sum_of_not_mem)
open scoped PureShimura2.N.NilpotentOrbitDegeneration
variable {D : Datum2} {x y e h f a b a' b' : Vec2 D.n ℝ} {t : ℝ}

abbrev Q (y : Vec2 D.n ℝ) := cartanInnerProduct (killingBilin D) (twistTerm D y)
theorem finiteness_branch_of_auxiliary_results {A : SquareMatrix D.n ℝ} (m : ad D.L ℝ y ^ 3 = A) (u : Vec2 D.n ℝ) : ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = A *ᵥ u := by
  rw [← m, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
theorem point2 (m : y ∈ periodPoints2 D.L) : CoordinateFamily (killingBilin D) (twistTerm D y) y := { isLocalThetaSystem_of_mem m with
  exceptionRateNNReal := fun u => by
    show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = u + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ u
    rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  finalCost := fun u => (finiteness_branch_of_auxiliary_results m.1 u).trans (neg_mulVec _ _) }
theorem hEstimate13 (T : IsSplitGadget e h f) : IsShortSlTwoTriple e h f := ⟨fun u => (finiteness_branch_of_auxiliary_results T.1 u).trans (zero_mulVec u), T.2.1, T.2.2.1, T.2.2.2.trans (neg_smul _ _).symm⟩
theorem cartanForm_map_one (m : y ∈ periodPoints2 D.L) (u : Vec2 D.n ℝ) : Q y ⁅y, u⁆ ⁅y, u⁆ ≤ Q y u u := by
  have P := point2 m
  have := P.nonneg8 (u + ⁅y, ⁅y, u⁆⁆)
  simp only [map_add, LinearMap.add_apply, P.complement_mul_add, P.cartanForm_symm ⁅y, ⁅y, u⁆⁆ u] at this
  linarith [P.cartan_form_lie_y u ⁅y, u⁆, P.cartan_form_lie_y ⁅y, u⁆ u, P.inv2 y u ⁅y, u⁆]
theorem quadratic_sub_and_cross_bounds (m : y ∈ periodPoints2 D.L) (u v : Vec2 D.n ℝ) : Q y (u - v) (u - v) ≤ 2 * (Q y u u + Q y v v) ∧ 2 * Q y u v ≤ Q y u u + Q y v v := by
  have a := (point2 m).nonneg8 (u + v)
  have b := (point2 m).nonneg8 (u - v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, (point2 m).cartanForm_symm v u] at a b ⊢
  constructor <;> linarith

def hcLe2 (a b : Vec2 D.n ℝ) : Vec2 D.n ℂ := permutationTags a + I • permutationTags b
theorem exists_real_imag_decomposition (v : Vec2 D.n ℂ) : ∃ a b, v = hcLe2 a b := ⟨fun i => (v i).re, fun i => (v i).im, funext fun i => by simp [hcLe2, permutationTags, mul_comm I]⟩
theorem of_real_eq_complex_pair_zero : permutationTags a = hcLe2 a 0 := funext fun i => by simp [hcLe2, permutationTags]
theorem complex_pair_injective (k : hcLe2 a b = hcLe2 a' b') : a = a' ∧ b = b' :=
  ⟨funext fun i => by simpa [hcLe2, permutationTags] using congrArg re (congrFun k i), funext fun i => by simpa [hcLe2, permutationTags] using congrArg im (congrFun k i)⟩
theorem I_smul_complex_pair : I • hcLe2 a b = hcLe2 (-b) a := funext fun i => by apply Complex.ext <;> simp [hcLe2, permutationTags]
theorem real_matrix_mul_complex_pair (M : SquareMatrix D.n ℝ) : M.map ofReal *ᵥ hcLe2 a b = hcLe2 (M *ᵥ a) (M *ᵥ b) := by rw [hcLe2, mulVec_add, mulVec_smul, realMatrix_mulVec_ofReal, realMatrix_mulVec_ofReal, hcLe2]
theorem ad_real_mul_complex_pair : ad D.L ℂ (permutationTags y) *ᵥ hcLe2 a b = hcLe2 ⁅y, a⁆ ⁅y, b⁆ := by rw [ad_complexify, real_matrix_mul_complex_pair]; rfl
theorem re_hermitian_eq_sum_quadratic : (star (hcLe2 a b) ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ hcLe2 a' b').re = Q y a a' + Q y b b' := by
  rw [real_matrix_mul_complex_pair, mk_eq_of_eventuallyEq, mk_eq_of_eventuallyEq]
  generalize D.twistedKillingForm y *ᵥ a' = c, D.twistedKillingForm y *ᵥ b' = d
  simp [dotProduct, hcLe2, permutationTags, Finset.sum_add_distrib]
theorem quadratic_form_of_real : supportFiltration D y (permutationTags a) = Q y a a := by rw [of_real_eq_complex_pair_zero, supportFiltration, re_hermitian_eq_sum_quadratic]; simp
theorem pm_mul_complex_pair (m : y ∈ periodPoints2 D.L) : D.pm y *ᵥ hcLe2 a b = hcLe2 ((-2⁻¹ : ℝ) • ⁅y, ⁅y, a - ⁅y, b⁆⁆⁆) ((2⁻¹ : ℝ) • ⁅y, a - ⁅y, b⁆⁆) := by
  rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Datum2.complexAdjoint, ad_real_mul_complex_pair, ad_real_mul_complex_pair, lie_sub, lie_sub, (point2 m).finalCost]
  generalize ⁅y, ⁅y, a⁆⁆ = p, ⁅y, ⁅y, b⁆⁆ = q
  generalize ⁅y, a⁆ = r, ⁅y, b⁆ = s
  funext i
  apply Complex.ext <;> simp [hcLe2, permutationTags] <;> ring
theorem quadratic_pm_complex_pair (m : y ∈ periodPoints2 D.L) : supportFiltration D y (D.pm y *ᵥ hcLe2 a b) = Q y ⁅y, a - ⁅y, b⁆⁆ ⁅y, a - ⁅y, b⁆⁆ / 2 := by
  rw [pm_mul_complex_pair m, supportFiltration, re_hermitian_eq_sum_quadratic]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, (point2 m).complement_mul_add]
  ring
theorem e2_imaginary_mul_complex_pair : D.e2 ((I * t) • permutationTags e) *ᵥ hcLe2 a b =
    hcLe2 (a - (t ^ 2 / 2) • ⁅e, ⁅e, a⁆⁆ - t • ⁅e, b⁆) (b + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, b⁆⁆) := by
  simp only [Datum2.e2, ad_smul, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, ad_real_mul_complex_pair]
  generalize ⁅e, ⁅e, a⁆⁆ = p, ⁅e, ⁅e, b⁆⁆ = q
  generalize ⁅e, a⁆ = r, ⁅e, b⁆ = s
  funext i
  apply Complex.ext <;> simp [hcLe2, permutationTags] <;> ring
theorem norm_pairing_le_half_sum (m : y ∈ periodPoints2 D.L) (r w : Vec2 D.n ℂ) : ‖star r ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ w‖ ≤ (supportFiltration D y r + supportFiltration D y w) / 2 := by
  obtain ⟨c, c1, k⟩ := exists_norm_eq_mul_self (star r ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ w)
  have g : supportFiltration D y (c • w) = supportFiltration D y w := by
    rw [supportFiltration, supportFiltration, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_def, conj_mul', c1]; simp
  rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul] at k
  obtain ⟨a, b, rfl⟩ := exists_real_imag_decomposition r
  obtain ⟨a', b', s⟩ := exists_real_imag_decomposition (c • w)
  rw [← g, ← ofReal_re ‖_‖, k, s, supportFiltration, supportFiltration, re_hermitian_eq_sum_quadratic, re_hermitian_eq_sum_quadratic, re_hermitian_eq_sum_quadratic]
  linarith [(quadratic_sub_and_cross_bounds m a a').2, (quadratic_sub_and_cross_bounds m b b').2]

theorem isAut_unipotent_real (c : ad D.L ℝ e ^ 3 = 0) (z : ℂ) : isAutomorphismMatrix D (D.e2 (z • permutationTags e)) ∧ ∀ z', D.e2 ((z + z') • permutationTags e) = D.e2 (z • permutationTags e) * D.e2 (z' • permutationTags e) := by
  have k : ad D.L ℂ (permutationTags e) ^ 3 = 0 := by
    rw [ad_complexify]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [c, map_zero])
  refine ⟨(domain_automorphism_properties3 D).1 _ (by rw [ad_smul, smul_pow, k, smul_zero]), fun z' => ?_⟩
  rw [add_smul, Datum2.e2, ad_add]
  rw [pow_three'] at k
  exact truncExp_add_of_commute (by simp [ad_smul, smul_comm z]) (by simp [ad_smul, k]) (by simp [ad_smul, k])
def inverseTransformation (e : Vec2 D.n ℝ) (s : ℝ) : SquareMatrix D.n ℝ := 1 + s • ad D.L ℝ e + (s ^ 2 / 2) • (ad D.L ℝ e * ad D.L ℝ e)
theorem e2_real_eq_map_real_exp (s : ℝ) : D.e2 ((s : ℂ) • permutationTags e) = (inverseTransformation e s).map ofReal := by
  rw [Datum2.e2, ad_smul, ad_complexify, smul_pow, pow_two (Matrix.map _ _)]
  ext i j
  simp [inverseTransformation, mul_apply, one_apply, apply_ite]
  ring
theorem real_aut_preserves_lie_and_form {g : SquareMatrix D.n ℝ} (k : isAutomorphismMatrix D (g.map ofReal)) : (∀ u v : Vec2 D.n ℝ, ⁅g *ᵥ u, g *ᵥ v⁆ = g *ᵥ ⁅u, v⁆) ∧
    ∀ y u v, Q (g *ᵥ y) (g *ᵥ u) (g *ᵥ v) = Q y u v := by
  have j : isAutomorphismMatrix D g := ⟨isUnit_iff_ne_zero.2 fun z => k.1.ne_zero ((ofRealHom.map_det g).symm.trans (by rw [z, map_zero])), fun u =>
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (Eq.trans
      (by have := k.2 (permutationTags u); simp only [realMatrix_mulVec_ofReal, ad_complexify] at this; exact this) (Matrix.map_mul (f := ofRealHom)).symm))⟩
  refine ⟨fun u v => (harm.monoElt j.2 u v).symm, fun y u v => ?_⟩
  rw [mk_eq_of_eventuallyEq, mk_eq_of_eventuallyEq, EntrywiseAnalyticAt.P.twisted_killing_transpose_conj j, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec v,
    nonsing_inv_mul _ j.1, one_mulVec, one_mulVec]
theorem translateWitt {g : SquareMatrix D.n ℂ} (hx : x ∈ D.X) (k : isAutomorphismMatrix D g) (T : movesTo D g x y) (v : Vec2 D.n ℂ) : (D.pm x *ᵥ v = 0 → D.pm y *ᵥ g *ᵥ v = 0) ∧
    (D.complexAdjoint x *ᵥ v = I • v → D.complexAdjoint y *ᵥ g *ᵥ v = I • g *ᵥ v) := by
  have i := mul_nonsing_inv g k.1
  have u : Upper D.L (permutationTags y) (permutationTags y - g *ᵥ permutationTags x) := by have := T.2; rwa [upperProj_eq] at this
  have hT := tripotent_of_mem_period (mem_periods_of_mem_domain T.1)
  refine ⟨fun z => ?_, fun z => (upperProj_fixed_iff_eigen_I (mem_periods_of_mem_domain T.1)).1 ?_⟩
  · rw [pm_eq_lowerProj, ← (projection_relation hT (u.rel hT)).1, harm.scaling_zero_iff_components k.2 i, posProj_conj (mul_eq_one_comm.1 i), ← pm_eq_lowerProj D x, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec v, mul_eq_one_comm.1 i, one_mulVec, ← mulVec_mulVec, z, mulVec_zero, mulVec_zero]
  · rw [← upperProj_fixed_iff_eigen_I (mem_periods_of_mem_domain hx)] at z
    rw [upperProj_eq] at z ⊢
    exact (u.target_matches hT (harm.finalCost k.2 i (tripotent_of_mem_period (mem_periods_of_mem_domain hx))) _).2 (harm.up k.2 i z)

theorem norm_at_I_le_real_boundary_bound {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

theorem projected_imaginary_flow_bound (hbMem : N.AdaptedValuationEstimates) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) {R : ℝ} (hRNonneg3 : 0 ≤ R) (c : ad D.L ℝ e ^ 3 = 0) (p : SlotIndex e) (t0 : 0 ≤ t) (hx : x ∈ D.X)
    (k : ∀ y ∈ D.X, ∀ v, supportFiltration D D.y₀ (D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ v) ≤ R * supportFiltration D y (D.pm y *ᵥ v))
    (T : D.IsAdjointDomainShift ((I * t) • permutationTags e) x D.y₀) (v : Vec2 D.n ℂ) : supportFiltration D D.y₀ (D.pm D.y₀ *ᵥ D.e2 ((I * t) • permutationTags e) *ᵥ v) ≤ R * supportFiltration D x v := by
  generalize hr : D.pm D.y₀ *ᵥ D.e2 ((I * t) • permutationTags e) *ᵥ v = r
  have m0 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ}, z ∈ 𝓡 → BoundedEntries 𝓡 fun q => D.e2 ((z q * t) • permutationTags e) := fun {_ 𝓡 _} z =>
    HasPolynomialCoordinates.e2 fun i => mul_mem (mul_mem z (𝓡.algebraMap_mem t)) (𝓡.algebraMap_mem (e i))
  have m1 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ} {ξ : X → Vec2 D.n ℂ}, z ∈ 𝓡 → HasPolynomialCoordinates 𝓡 ξ → (fun q => star r ⬝ᵥ
      (D.twistedKillingForm D.y₀).map ofReal *ᵥ D.pm D.y₀ *ᵥ D.e2 (-ξ q) *ᵥ D.e2 ((z q * t) • permutationTags e) *ᵥ v) ∈ 𝓡 := fun z ξ =>
    left_auxiliary_condition_proof (HasPolynomialCoordinates.const _) ((BoundedEntries.const _).modularAction ((BoundedEntries.const _).modularAction (ξ.neg2.e2.modularAction ((m0 z).modularAction (HasPolynomialCoordinates.const v)))))
  have o : ∀ z : ℂ, 0 ≤ z.im → movesTo D _ x (chosenPoint x (D.e2 ((z * t) • permutationTags e))) := fun z i => movesTo_movedPoint (p _ (by simpa using mul_nonneg i t0) x hx)
  obtain ⟨B, hB⟩ := (ch D).2.1.exists_norm_le
  obtain ⟨C, j, -, g⟩ := m1 (𝓡 := grw (fun q : {z : ℂ // 0 ≤ z.im} => 1 + ‖q.1‖) fun q => le_add_of_nonneg_right (norm_nonneg _))
    (z := (·.1)) (ξ := fun q => D.co D.y₀ (chosenPoint x (D.e2 ((q.1 * t) • permutationTags e)))) ⟨1, 1, one_pos.le, fun q => by simp⟩ fun i =>
      ⟨|B|, 0, abs_nonneg B, fun q => (norm_le_pi_norm _ i).trans ((hB _ ⟨_, (o _ q.2).1, rfl⟩).trans (by simp [le_abs_self]))⟩
  have := norm_at_I_le_real_boundary_bound (M := (supportFiltration D D.y₀ r + R * supportFiltration D x v) / 2) (fun z i => AnalyticAt.differentiableAt (m1 (𝓡 := analyticAtSubalgebra z) analyticAt_id
    (vector_mem_analyticAt_iff.2 (sigma_equivariant domain_automorphism_properties3 hbMem hx (m0 analyticAt_id) (fun q => (isAut_unipotent_real c _).1) (o z i)).2.2))) (fun z i => g ⟨z, i⟩) fun s =>
      (norm_pairing_le_half_sum D.mem _ _).trans (by
        have u := o s (ofReal_im s).ge
        refine div_le_div_of_nonneg_right (add_le_add_right ((k _ u.1 _).trans (mul_le_mul_of_nonneg_left ?_ hRNonneg3)) _) two_pos.le
        have w := (isAut_unipotent_real c (s * t)).1
        obtain ⟨a, b, rfl⟩ := exists_real_imag_decomposition v
        rw [id, ← ofReal_mul, e2_real_eq_map_real_exp] at *
        rw [real_matrix_mul_complex_pair, quadratic_pm_complex_pair (mem_periods_of_mem_domain u.1), eq_mulVec_of_movesTo_real u, (real_aut_preserves_lie_and_form w).1, ← mulVec_sub, (real_aut_preserves_lie_and_form w).1, (real_aut_preserves_lie_and_form w).2, supportFiltration, re_hermitian_eq_sum_quadratic, lie_sub]
        linarith [(quadratic_sub_and_cross_bounds (mem_periods_of_mem_domain hx) ⁅x, a⁆ ⁅x, ⁅x, b⁆⁆).1, cartanForm_map_one (mem_periods_of_mem_domain hx) a, cartanForm_map_one (mem_periods_of_mem_domain hx) b, (point2 (mem_periods_of_mem_domain hx)).complement_mul_add b])
  rw [id, chosenPoint_eq domain_automorphism_properties3 hx (isAut_unipotent_real c _).1 T, coeff_monomial_sum_of_not_mem, neg_zero, e2_zero3, one_mulVec, hr] at this
  have z : supportFiltration D D.y₀ r ≤ _ := (re_le_norm _).trans this
  linarith

theorem k1_2 (hbMem : N.AdaptedValuationEstimates) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) : AdjointPairs := fun D R e G c p t t0 x hx y T => by
  have X := component_eq_domain T.1
  refine ⟨projected_imaginary_flow_bound (D := ⟨D.n, D.L, y, mem_periods_of_mem_domain T.1⟩) hbMem ch R.cast_nonneg c (fun w i z m => (p w i z (X.le m)).imp fun _ k => ⟨X.ge k.1, k.2⟩) t0
    (X.ge hx) (fun z m => G.exists_supported_translate_relation z (X.le m) y T.1) ⟨X.ge T.1, T.2⟩, ?_⟩
  rcases t0.eq_or_lt with rfl | t1
  · simp
  have o : ∀ z ∈ Metric.ball (0 : ℂ) t, movesTo D _ y (chosenPoint y (D.e2 (z • permutationTags e))) := fun z i => movesTo_movedPoint ((p (z + I * t) (by
    have := (abs_le.1 (abs_im_le_norm z)).1
    rw [mem_ball_zero_iff] at i
    simp; linarith) x hx).imp fun _ k => (rational_action_mul domain_automorphism_properties3 hx (isAut_unipotent_real c _).1 T (isAut_unipotent_real c _).1).2 (by rwa [← (isAut_unipotent_real c _).2]))
  have s := G.exists_scalar_of_commute _ 0 t (fun z i => (o z i).1) fun z i => (sigma_equivariant domain_automorphism_properties3 hbMem T.1
    (HasPolynomialCoordinates.e2 fun j => mul_mem (S := Subalgebra ℂ (ℂ → ℂ)) analyticAt_id ((analyticAtSubalgebra z).algebraMap_mem (e j))) (fun q => (isAut_unipotent_real c _).1) (o z i)).2.2
  have k : ∀ s : ℝ, |s| = t / 2 → ∀ v, Q y (inverseTransformation e s *ᵥ v) (inverseTransformation e s *ᵥ v) ≤ 2 ^ R * Q y v v := fun r i v => by
    have m : (r : ℂ) ∈ Metric.ball (0 : ℂ) t := by simp [i, t1]
    have u := o r m
    have w := (isAut_unipotent_real c r).1
    have := (s r m (inverseTransformation e r *ᵥ v)).2
    rw [e2_real_eq_map_real_exp] at u w this
    rwa [eq_mulVec_of_movesTo_real u, zero_smul, e2_zero3, chosenPoint_eq domain_automorphism_properties3 T.1 N.ComplexStructureProjections.one_mem8 (N.ComplexStructureProjections.movesTo_one_self T.1), ← mk_eq_of_eventuallyEq, ← mk_eq_of_eventuallyEq, (real_aut_preserves_lie_and_form w).2, sub_zero,
      norm_real, Real.norm_eq_abs, i, sub_half, div_div_cancel₀ t1.ne'] at this
  have := hsb (isLocalThetaSystem_of_mem (mem_periods_of_mem_domain T.1)) (u := t • e) (B := 4 * 2 ^ R) fun v => by
    rw [show ⁅t • e, v⁆ = inverseTransformation e (t / 2) *ᵥ v - inverseTransformation e (-(t / 2)) *ᵥ v by
      rw [← sub_mulVec]; exact congrArg (· *ᵥ v) (by rw [ad_smul, inverseTransformation, inverseTransformation]; module)]
    linarith [(quadratic_sub_and_cross_bounds (mem_periods_of_mem_domain T.1) (inverseTransformation e (t / 2) *ᵥ v) (inverseTransformation e (-(t / 2)) *ᵥ v)).1, k _ (abs_of_pos (half_pos t1)) v,
      k _ ((abs_neg _).trans (abs_of_pos (half_pos t1))) v]
  have n : D.n * (4 * 2 ^ R) ≤ A 1 R := by
    have b : 65536 ≤ R := G.scaleChain.1
    refine le_trans ?_ ((Nat.pow_le_pow_left (show 2 * (4 * 2) ≤ R by omega) R).trans (Setup6.intStep R))
    rw [mul_pow, mul_pow]
    exact Nat.mul_le_mul (G.scaleChain.2.1.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4))
  rw [Module.finrank_fin_fun, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, ← quadratic_form_of_real] at this
  exact this.trans (by exact_mod_cast n)

theorem abs_sum_le_mul {n : ℕ} {φ : Fin n → ℝ} {B R : ℝ} (l : n ≤ R) (hBNonneg : 0 ≤ B) (k : ∀ i, |φ i| ≤ B) : |∑ i, φ i| ≤ R * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => k i).trans (by simp; gcongr))
theorem scaleChain {R : ℕ} (s : Small2 D.L R) (a : Vec2 D.n ℝ) : (∀ b : Vec2 D.n ℝ, ‖ad D.L ℝ a *ᵥ b‖ ≤ R ^ 3 * (‖a‖ * ‖b‖)) ∧
    ∀ b, |a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ b| ≤ R ^ 6 * (‖a‖ * ‖b‖) := by
  have l : (D.n : ℝ) ≤ R := by exact_mod_cast s.1
  have k : ∀ (a : Vec2 D.n ℝ) i j, |ad D.L ℝ a i j| ≤ R * (‖a‖ * R) := fun a i j => by
    rw [ad, Matrix.sum_apply]
    exact abs_sum_le_mul l (by positivity) fun m => (abs_mul _ _).trans_le
      (mul_le_mul (norm_le_pi_norm a m) (by rw [map_apply]; exact_mod_cast s.2 m i j) (abs_nonneg _) (norm_nonneg _))
  refine ⟨fun b => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (abs_sum_le_mul l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (norm_le_pi_norm b j) (abs_nonneg _) (by positivity))).trans_eq (by ring), fun b => ?_⟩
  rw [killing_eq_trace_ad_mul]
  exact (abs_sum_le_mul l (by positivity) fun i => abs_sum_le_mul l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (k b j i) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem shiftedCentralBlock : WeightedSlTwoNormEstimate := fun D R e h f y t B s m T ne _ hInput t0 k l w a => by
  have b : 65536 ≤ R := B
  have r : (2 : ℝ) ≤ R := by exact_mod_cast le_trans (by norm_num) b
  have hPowMono : ∀ {i j : ℕ}, i ≤ j → (R : ℝ) ^ i ≤ R ^ j := pow_le_pow_right₀ (by linarith)
  have n : 200 * (R ^ 4) ^ 10 ≤ slotDegree 4 R := by
    have i : ∀ z : ℕ, z ≤ 2 ^ z := fun _ => Nat.lt_two_pow_self.le
    calc _ ≤ R ^ 41 := by rw [← pow_mul, pow_succ' R 40]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ R) ^ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left (i R) R)
      _ ≤ 2 ^ (2 ^ R * 2 ^ R) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (i R) (i R))
      _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ R := by
        rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ((Nat.mul_le_pow (by norm_num) R).trans (i _)))
  have o : ∀ {e : Vec2 D.n ℝ}, ‖e‖ ≤ R → ∀ u : Vec2 D.n ℝ, ‖ad D.L ℝ e *ᵥ u‖ ≤ R ^ 4 * ‖u‖ := fun ne u =>
    ((scaleChain s _).1 u).trans (by rw [pow_succ _ 3, mul_assoc]; gcongr)
  rw [quadratic_form_of_real]
  refine (weighted_cartan_sq_le (point2 m) (hEstimate13 T) (normSeminorm ℝ _) (c := R ^ 4) (one_le_pow₀ (by linarith)) t0
    (fun a b => ((scaleChain s a).1 b).trans (mul_le_mul_of_nonneg_right (hPowMono (by norm_num)) (by positivity))) (fun a => ?_) ?_ (o ne) (o hInput)
    (fun u z i => ?_) l a).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n) (sq_nonneg _))
  · refine ((neg_le_abs _).trans ((scaleChain s a).2 a)).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_two]
    exact mul_le_mul_of_nonneg_right (hPowMono (by norm_num)) (sq_nonneg _)
  · refine (hsb (isLocalThetaSystem_of_mem m) (B := 1) fun v => (cartanForm_map_one m v).trans_eq (one_mul _).symm).trans ?_
    rw [Module.finrank_fin_fun, mul_one, ← pow_mul]
    exact le_trans (by exact_mod_cast s.1) (le_self_pow₀ (by linarith) (by norm_num))
  · have := k (permutationTags u)
    rw [show ‖permutationTags u‖ = ‖u‖ by simp [permutationTags, Pi.norm_def], of_real_eq_complex_pair_zero (a := u), e2_imaginary_mul_complex_pair, quadratic_pm_complex_pair m] at this
    simp only [lie_zero, smul_zero, sub_zero, zero_add, ← i] at this
    rw [mul_pow, ← pow_mul]
    exact (show _ ≤ (2 * R : ℝ) * ‖u‖ ^ 2 by linarith).trans
      (mul_le_mul_of_nonneg_right (le_trans (by nlinarith) (hPowMono (i := 2) (by norm_num))) (sq_nonneg _))

theorem relfinrank_bounds_of_orbit_card (k1_2 : AdjointPairs) (g : EventualDomainAndChartBounds) (T : IsSplitGadget e h f) (p : SlotIndex e) (hx : x ∈ D.X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ y,
    D.IsAdjointDomainShift ((I * t) • permutationTags e) x y → ∀ l w, HasAdjointWeight h l w → Q y w w * (1 + t) ^ l ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨_, g⟩ := g D
  obtain ⟨R₀, G₀, -⟩ := g.exists
  have u := fun z : ℝ => tendsto_natCast_atTop_atTop.eventually_ge_atTop z
  obtain ⟨R, ⟨G, -⟩, i, j, k, l⟩ := (g.and ((u ‖e‖).and ((u ‖h‖).and ((u ‖f‖).and (u (R₀ * ∑ i, ∑ j, |D.twistedKillingForm x i j|)))))).exists
  refine ⟨_, Nat.cast_nonneg _, fun t t0 y z m w a => quadratic_form_of_real (y := y) ▸ shiftedCentralBlock D R e h f y t G.scaleChain.1 G.scaleChain.2 (mem_periods_of_mem_domain z.1) T i j k t0 (fun v =>
    ((k1_2 D R₀ e G₀ T.1 p t t0 x hx y z).1 v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right l (sq_nonneg _)))) m w a⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((re_le_norm _).trans (norm_sum_le_of_le _ fun i _ => ?_)) R₀.cast_nonneg
  rw [norm_mul, pow_two, mul_left_comm, Finset.sum_mul]
  exact mul_le_mul (by simpa using norm_le_pi_norm v i) ((norm_sum_le Finset.univ fun j => (D.twistedKillingForm x i j : ℂ) * v j).trans (Finset.sum_le_sum fun j _ => by
    simpa using mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _))) (norm_nonneg _) (norm_nonneg _)

theorem finiteness_of_uniform_weight_bounds (k1_2 : AdjointPairs) (g : EventualDomainAndChartBounds) : FinitenessEstimates := fun D e h f T p x hx => by
  obtain ⟨C, C0, o⟩ := relfinrank_bounds_of_orbit_card k1_2 g T p hx
  have hWeightOne : ∀ {u}, HasAdjointWeight h 1 u ↔ ⁅h, u⁆ = (1 : ℝ) • u := by simp only [HasAdjointWeight, Int.cast_one]; rfl
  have hWeightTwo : ∀ {u}, HasAdjointWeight h 2 u ↔ ⁅h, u⁆ = (2 : ℝ) • u := by simp only [HasAdjointWeight, Int.cast_ofNat]; rfl
  have T' := hEstimate13 T
  obtain ⟨u, v, c, u1, v1, c1, k⟩ := (point2 (mem_periods_of_mem_domain hx)).star T' fun a m w i j n ε ε0 => by
    have t0 : 0 ≤ C * ‖w‖ ^ 2 / ε := by positivity
    obtain ⟨y, z⟩ := p (I * (C * ‖w‖ ^ 2 / ε : ℝ)) (by rwa [I_mul_im, ofReal_re]) x hx
    have b := o _ t0 y z 1 w (hWeightOne.2 n)
    have d := (translateWitt hx (isAut_unipotent_real T.1 _).1 z (hcLe2 a m)).2 (by rw [Datum2.complexAdjoint, ad_real_mul_complex_pair, I_smul_complex_pair, i, j])
    rw [e2_imaginary_mul_complex_pair, Datum2.complexAdjoint, ad_real_mul_complex_pair, I_smul_complex_pair] at d
    refine ⟨C * ‖w‖ ^ 2 / ε, _, isLocalThetaSystem_of_mem (mem_periods_of_mem_domain z.1), le_of_mul_le_mul_right (a := 1 + C * ‖w‖ ^ 2 / ε) ?_ (by linarith), ?_⟩
    · rw [zpow_one] at b
      rw [mul_add ε, mul_div_cancel₀ _ ε0.ne']
      linarith
    · rw [(point2 (mem_periods_of_mem_domain z.1)).exceptionRateNNReal, (complex_pair_injective d).2, (complex_pair_injective d).1]; module
  refine ⟨u, v, hWeightOne.2 u1, hWeightTwo.2 v1, fun z y hZ r => ?_⟩
  rw [hWeightTwo] at hZ
  have hAdCubeZero : ad D.L ℝ z ^ 3 = 0 := matrix_ext_of_dot_mul_vec fun _ q => congrArg _ (by
    obtain ⟨a, b, c, d, g, rfl, a1, hBOne, c1, d1, g1⟩ := T'.exists_scaled_trace_projection q
    have := fun {l q} (m : ⁅h, q⁆ = (l : ℝ) • q) => T'.hundred_le_lam hZ (N.A.lie_eigen_add hZ (N.A.lie_eigen_add hZ m))
    simp [← finiteness_branch_of_auxiliary_results rfl, this a1 (by norm_num), this hBOne (by norm_num), this c1 (by norm_num), this d1 (by norm_num), this g1 (by norm_num)])
  have d := (translateWitt hx (isAut_unipotent_real hAdCubeZero I).1 r (hcLe2 (h + u + v) c)).1 (by rw [pm_mul_complex_pair (mem_periods_of_mem_domain hx), k]; funext i; simp [hcLe2, permutationTags])
  have hBracketZ : ⁅z, h + u + v⁆ = (-2 : ℝ) • z := by
    rw [lie_add, lie_add, T'.hundred_le_lam hZ u1 (by norm_num), T'.hundred_le_lam hZ v1 (by norm_num), ← lie_skew, hZ]; module
  rw [← mul_one I, ← ofReal_one, e2_imaginary_mul_complex_pair, pm_mul_complex_pair (mem_periods_of_mem_domain r.1), show (0 : Vec2 D.n ℂ) = hcLe2 0 0 from funext fun i => by simp [hcLe2, permutationTags]] at d
  refine (point2 (mem_periods_of_mem_domain r.1)).neg2 T' u1 v1 (c := c + (-2 : ℝ) • z) (by rw [lie_add, lie_smul, c1, hZ]; module) ?_
  simpa only [hBracketZ, T'.hundred_le_lam hZ c1 (by norm_num), lie_smul, lie_self, lie_zero, smul_zero, sub_zero, one_smul, smul_eq_zero, inv_eq_zero,
    two_ne_zero, false_or] using (complex_pair_injective d).2

end PureShimuraBounds2.HeightSizeComparisons.ChartBounds
