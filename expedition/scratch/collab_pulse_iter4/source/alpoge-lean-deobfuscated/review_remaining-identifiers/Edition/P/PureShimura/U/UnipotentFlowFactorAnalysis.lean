/- Reading edition
Studies complex unipotent flows on the period domain, defining automorphy factor
polynomials and slashed functions, and proves analyticity, nonvanishing, periodicity, and
root-distance ratio bounds.
-/

import P.PureShimura.I.IntegralLatticeKillingFormTools
import P.PureShimura.S.SideFactorAndBoundedFormInputs
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.H.HolomorphicSliceMapNearIdentity
import P.PureShimura.D.DomainCayleySurjectivity
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.C.ComplexifiedAdjointKillingIdentities
import P.PureShimura.S.Sl2FrameCoordinatesAndEigenvalues

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.H
open Matrix Complex Filter Topology
open W (norm2 realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice Control BoundedEquationFamily)
open N (isAutomorphismMatrix movesTo)
open N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff)
open EntrywiseAnalyticAt.Y (chosenPoint movesTo_movedPoint sigma_equivariant chosenPoint_eq rational_action_mul isAutomorphism_e2_shift blockMinGram_mul_norm_sq_eq e2_zero3 matrixPointMap_mem_subalgebra eq_mulVec_of_movesTo_real analyticAt_comp_holomorphic indicatorWeight)
open EntrywiseAnalyticAt.P (finite_coord_valuations_below_one integral_automorph_props base_point_mem_domain)
open U
open scoped N.NilpotentOrbitDegeneration

theorem idealUnit : N.domainAutomorphismProperties := L.domain_automorphism_properties3
theorem selectCoordinateBlock : N.BoundedFrobeniusPrime := L.bounded_frobenius_prime_holds
theorem hbMem : N.AdaptedValuationEstimates := PureShimura2.N.HolomorphicSliceChart.relfinrank_bounds_of_orbit_card selectCoordinateBlock idealUnit
theorem dist_sq_le_of_segment : ProjectiveThetaImageInvariance := EntrywiseAnalyticAt.P.projective_theta_invariance_holds selectCoordinateBlock idealUnit L.cayley_param_bijection L.lie_domain_chart_structure L.analytic_frame_coordinates_exist L.galois_equiv_theta_ratios

theorem poly_eval_ratio_bound (p : Polynomial ℂ) {a b : ℂ} {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : p.natDegree ≤ m)
    (h : ∀ r, p.eval r = 0 → t * ‖a - r‖ ≤ ‖b - r‖) : t ^ m * ‖p.eval a‖ ≤ ‖p.eval b‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, t * ‖a - r‖ ≤ ‖b - r‖) →
      t ^ s.card * ‖(s.map (a - ·)).prod‖ ≤ ‖(s.map (b - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul, Multiset.card_cons,
        pow_succ', mul_mul_mul_comm]
      exact mul_le_mul (h r (Multiset.mem_cons_self _ _)) (ih fun a m => h a (Multiset.mem_cons_of_mem m)) (by positivity)
        (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 t1 (p.card_roots'.trans d))
    (norm_nonneg _)).trans (k _ fun r m => h r (Polynomial.isRoot_of_mem_roots m))) (norm_nonneg _)
open Polynomial in
theorem exists_poly_det_quadratic {n : ℕ} (A B E : SquareMatrix n ℂ) : ∃ p : ℂ[X], p.natDegree ≤ n * 2 ∧ ∀ ζ, p.eval ζ = (A + ζ • B + ζ ^ 2 • E).det := by
  refine ⟨(of fun i j => C (E i j) * X ^ 2 + C (B i j) * X + C (A i j)).det, ?_, fun ζ => ?_⟩
  · rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => natDegree_quadratic_le).trans (by simp))
  · refine (RingHom.map_det (evalRingHom ζ) _).trans (congrArg det (Matrix.ext fun i j => ?_))
    simp
    ring

variable {D : Datum2} {x y : Vec2 D.n ℝ} {f : Vec2 D.n ℝ → ℂ} {k : ℕ} {ζ : ℂ} {γ : IntGL D.n}
theorem blockMinGram_pos (h : x ∈ D.X) : 0 < blockMinGram D x := EntrywiseAnalyticAt.P.blockMinGram_pos2 selectCoordinateBlock idealUnit h
theorem hTrivial (h : x ∈ D.X) : blockMinGram D x ≤ 1 := let ⟨_, _, c, _⟩ := (dist_sq_le_of_segment D).2.2.2.2; (c x h).2.1
theorem matrixPointMap_tensor_ne_zero2 (hx : x ∈ D.X) (hy : y ∈ D.X) : D.idx5 (tensor2 D x) y ≠ 0 := fun c => (mul_pos (blockMinGram_pos hx) (blockMinGram_pos hy)).ne' (by
  rw [← EntrywiseAnalyticAt.P.nsmul_eq_zero_of_mem_kernel selectCoordinateBlock idealUnit hx hy, c, norm_zero, zero_pow two_ne_zero, mul_zero])
theorem isAut_of_mem_congruence {M : ℕ} (h : γ ∈ D.level2 M) : IsAut2 D.L D.y₀ γ := (((L.canonical_heights_holds3 D M).1 γ).1 h).1
theorem weightedNorm_nonneg2 : 0 ≤ norm2 D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
theorem normFromZero_sq : norm2 D k f y ^ 2 = ‖f y‖ ^ 2 * blockMinGram D y ^ k := by
  rw [norm2, mul_pow, Real.sq_sqrt (x := blockMinGram D y ^ k) (pow_nonneg (norm_nonneg _) _)]
theorem normFromZero_le_norm (h : y ∈ D.X) : norm2 D k f y ≤ ‖f y‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (blockMinGram_pos h).le (hTrivial h)))
theorem normFromZero_action_eq (h : IsAut2 D.L D.y₀ γ) (hy : y ∈ D.X) (e : ‖f (act2 γ y)‖ = ‖D.idx5 (domainActionMatrix D γ) y‖ ^ k * ‖f y‖) :
    norm2 D k f (act2 γ y) = norm2 D k f y := (sq_eq_sq₀ weightedNorm_nonneg2 weightedNorm_nonneg2).1 (by
  rw [normFromZero_sq, normFromZero_sq, e, ← (finite_coord_valuations_below_one dist_sq_le_of_segment h hy).2.2]; ring)
theorem map_ofReal_mul4 {n : ℕ} (A B : SquareMatrix n ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem isAut_map_ofReal {g : SquareMatrix D.n ℝ} (h : isAutomorphismMatrix D g) : isAutomorphismMatrix D (g.map ofReal) := ⟨(ofRealHom.map_det g).subst (h.1.map ofRealHom), fun x => by
  obtain ⟨u, v, rfl⟩ : ∃ u v, x = permutationTags u + I • permutationTags v := ⟨re ∘ x, im ∘ x, funext fun i => by simp [permutationTags, mul_comm I]⟩
  simp only [L.ad_add, L.ad_smul, mulVec_add, mulVec_smul, ← L.complexify_mulVec2, L.ad_complexify, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    ← map_ofReal_mul4, h.2]⟩
theorem frameZeroSet_intVec_eq_cast {n : ℕ} (v : Vec2 n ℤ) : frameZeroSet v = fun i => (v i : ℝ) := funext fun _ => Rat.cast_intCast _
def nilpotentExp (Z : Vec2 D.n ℝ) : SquareMatrix D.n ℝ := 1 + ad D.L ℝ Z + (2⁻¹ : ℝ) • ad D.L ℝ Z ^ 2
theorem e2_eq_quadExpMap (Z : Vec2 D.n ℝ) : D.e2 (permutationTags Z) = (nilpotentExp Z).map ofReal := by
  change _ = ofRealHom.mapMatrix _
  rw [nilpotentExp, map_add, map_add, map_one, Datum2.e2, show ad D.L ℂ (permutationTags Z) = ofRealHom.mapMatrix (ad D.L ℝ Z) from L.ad_complexify Z, ← map_pow]
  congr 1
  ext
  simp
theorem quadExpMap_mulVec (Z v : Vec2 D.n ℝ) : nilpotentExp Z *ᵥ v = v + ⁅Z, v⁆ + (2⁻¹ : ℝ) • ⁅Z, ⁅Z, v⁆⁆ := by
  rw [nilpotentExp, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]; rfl

variable (a : D.NilpotentConeData) (c : Vec2 a.m ℝ)
def combinedVector : Vec2 D.n ℝ := ∑ j, c j • frameZeroSet (a.N j)
def G (ζ : ℂ) : SquareMatrix D.n ℂ := D.e2 (a.coordVal (ζ • permutationTags c))
def automorphyFactor5 (x : Vec2 D.n ℝ) (ζ : ℂ) : ℂ := D.idx5 (tensor2 D x * G a c ζ) x
def slashAction2 (k : ℕ) (f : Vec2 D.n ℝ → ℂ) (x : Vec2 D.n ℝ) (ζ : ℂ) : ℂ := f (chosenPoint x (G a c ζ)) / D.idx5 (G a c ζ) x ^ k
theorem nilpotentSum_smul_eq (ζ : ℂ) : a.coordVal (ζ • permutationTags c) = ζ • permutationTags (combinedVector a c) := by
  ext i; simp [Datum2.NilpotentConeData.coordVal, combinedVector, permutationTags, frameZeroSet_intVec_eq_cast, Finset.mul_sum, mul_assoc]
theorem frameVariable_single (j : Fin a.m) : combinedVector a (Pi.single j 1) = frameZeroSet (a.N j) := by simp [combinedVector, Pi.single_apply]
theorem flow_single_eq (j : Fin a.m) (ζ : ℂ) : G a (Pi.single j 1) ζ = D.e2 (a.coordVal (Pi.single j ζ)) :=
  congrArg (fun z => D.e2 (a.coordVal z)) (funext fun i => by by_cases e : i = j <;> simp [permutationTags, e])
theorem isAut_flow (ζ : ℂ) : isAutomorphismMatrix D (G a c ζ) := isAutomorphism_e2_shift idealUnit a _
theorem flow_add (ζ ζ' : ℂ) : G a c (ζ + ζ') = G a c ζ * G a c ζ' := by rw [G, add_smul, (idealUnit D).2.1]; rfl
theorem flow_zero : G a c 0 = 1 := by rw [G, nilpotentSum_smul_eq, zero_smul, e2_zero3]
theorem eq_quadratic_exp (ζ : ℂ) : G a c ζ = 1 + ζ • D.complexAdjoint (combinedVector a c) + ζ ^ 2 • (2 : ℂ)⁻¹ • D.complexAdjoint (combinedVector a c) ^ 2 := by
  rw [G, nilpotentSum_smul_eq, Datum2.e2, L.ad_smul, smul_pow, smul_comm]; rfl
theorem bounded_entries_of_analytic (p : ℂ) : BoundedEntries (analyticAtSubalgebra p) (G a c) :=
  HasPolynomialCoordinates.e2 (D := D) (HasPolynomialCoordinates.padded_tensor_map_iff (c := fun ζ : ℂ => ζ • permutationTags c) (vector_mem_analyticAt_iff.2 (analyticAt_id.smul analyticAt_const)) _)
theorem flow_real_eq_map (s : ℝ) : G a c s = (nilpotentExp (s • combinedVector a c)).map ofReal := by
  rw [G, nilpotentSum_smul_eq, ← e2_eq_quadExpMap]; congr 1; ext; simp [permutationTags]
theorem exists_congruence_power_eq (j : Fin a.m) : ∃ γ ∈ D.level2 3, ∀ i : ℕ, domainActionMatrix D (γ ^ i) = G a (Pi.single j 1) ((6 * i : ℝ) : ℂ) := by
  obtain ⟨γ, g1, -, hGammaSpec⟩ := indicatorWeight idealUnit a 3 (Pi.single j 1)
  refine ⟨γ, g1, fun i => ?_⟩
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, ofReal_zero, flow_zero]; exact L.cast_integral_matrix_one
  | succ i ih =>
    rw [pow_succ, EntrywiseAnalyticAt.P.action_mul6, ih, Nat.cast_succ, mul_add, ofReal_add, flow_add, flow_single_eq a j (6 * 1 : ℝ), hGammaSpec]
    refine congrArg (fun z => _ * D.e2 (a.coordVal z)) (funext fun i => ?_)
    by_cases e : i = j
    · simp [e]; norm_num
    · simp [e]
theorem analyticAt_flow_factor (g : SquareMatrix D.n ℂ) (x : Vec2 D.n ℝ) (p : ℂ) : AnalyticAt ℂ (fun q => D.idx5 (g * G a c q) x) p :=
  matrixPointMap_mem_subalgebra ((BoundedEntries.const g).mul (bounded_entries_of_analytic a c p)) x
theorem exists_poly_flowFactor (x : Vec2 D.n ℝ) : ∃ p : Polynomial ℂ, p.natDegree ≤ D.n * 2 ∧ ∀ ζ, p.eval ζ = automorphyFactor5 a c x ζ := by
  refine (exists_poly_det_quadratic (D.bracket2 D.y₀ * tensor2 D x * D.e2 (D.co D.y₀ x) * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀))
    (D.bracket2 D.y₀ * tensor2 D x * D.complexAdjoint (combinedVector a c) * D.e2 (D.co D.y₀ x) * D.bracket2 D.y₀)
    (D.bracket2 D.y₀ * tensor2 D x * ((2 : ℂ)⁻¹ • D.complexAdjoint (combinedVector a c) ^ 2) * D.e2 (D.co D.y₀ x) * D.bracket2 D.y₀)).imp fun p h => ⟨h.1, fun ζ => ?_⟩
  rw [h.2, automorphyFactor5, Datum2.idx5, eq_quadratic_exp]
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  abel
theorem norm_flowFactor_zero : ‖automorphyFactor5 a c x 0‖ = blockMinGram D x := by rw [automorphyFactor5, flow_zero, mul_one, EntrywiseAnalyticAt.blockMinGram]
variable (hx : x ∈ D.X)
include hx
theorem related_expFlow_point (s : ℝ) : movesTo D (G a c s) x (nilpotentExp (s • combinedVector a c) *ᵥ x) := by
  obtain ⟨y, t⟩ := a.pos ((s : ℂ) • permutationTags c) (fun j => by simp [permutationTags]) x hx
  have t' : movesTo D (G a c s) x y := t
  have e := eq_mulVec_of_movesTo_real (flow_real_eq_map a c s ▸ t')
  rwa [← e]
theorem bracket_basis_ne_zero (j : Fin a.m) : ⁅frameZeroSet (a.N j), x⁆ ≠ 0 := fun h => by
  have h3 : ad D.L ℝ x *ᵥ frameZeroSet (a.N j) = 0 := by rw [L.ad_mul_vec_antisymm, neg_eq_zero]; exact h
  have h4 := (EntrywiseAnalyticAt.P.point2 hx).2.dotProduct_mulVec_pos (x := frameZeroSet (a.N j)) fun e => a.ind.ne_zero j (funext fun i =>
    Int.cast_eq_zero.1 (congrFun ((frameZeroSet_intVec_eq_cast _).symm.trans e) i))
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
    mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.killing_eq_trace_ad_mul, (isNilpotent_trace_of_isNilpotent ⟨2, by
      rw [sq, ← mul_assoc, frameZeroSet_intVec_eq_cast, EntrywiseAnalyticAt.Y.ad_intCast3, ← map_mul, ← map_mul, (a.stabilizer_proj_eq_of_cond_indep j j j).2, map_zero, zero_mul]⟩).eq_zero,
    neg_zero] at h4
  exact lt_irrefl _ h4
theorem slash_zero_eq : slashAction2 a c k f x 0 = f x := by
  rw [slashAction2, flow_zero, chosenPoint_eq idealUnit hx N.ComplexStructureProjections.one_mem8 (N.ComplexStructureProjections.movesTo_one_self hx), EntrywiseAnalyticAt.P.matrixPointMap_one dist_sq_le_of_segment hx, one_pow, div_one]
variable {a c}
theorem movesTo_of_imaginary_part (h : ∃ y, movesTo D (G a c (I * ζ.im)) x y) : ∃ y, movesTo D (G a c ζ) x y := h.elim fun y t => ⟨_, by
  have := (rational_action_mul idealUnit hx (isAut_flow a c _) t (isAut_flow a c ζ.re)).1 (related_expFlow_point a c t.1 _)
  rwa [← flow_add, mul_comm I, re_add_im] at this⟩
section
variable (t : movesTo D (G a c ζ) x y)
include t
theorem finiteness_branch_of_auxiliary_results : blockMinGram D y * ‖D.idx5 (G a c ζ) x‖ ^ 2 = ‖automorphyFactor5 a c x (I * (2 * ζ.im : ℝ))‖ := (blockMinGram_mul_norm_sq_eq idealUnit a dist_sq_le_of_segment (z := ζ • permutationTags c) hx t).trans (by
  rw [automorphyFactor5, G, show -star (ζ • permutationTags c) + ζ • permutationTags c = (I * (2 * ζ.im : ℝ)) • permutationTags c by
    ext j; apply Complex.ext <;> simp [permutationTags, two_mul, add_mul]])
theorem matrixPointMap_ne_zero : D.idx5 (G a c ζ) x ≠ 0 := ((dist_sq_le_of_segment D).1 _ (isAut_flow a c ζ) x hx y t).1
theorem matrixPointMap_mul (g : SquareMatrix D.n ℂ) : D.idx5 (g * G a c ζ) x = D.idx5 g y * D.idx5 (G a c ζ) x := ((dist_sq_le_of_segment D).1 _ (isAut_flow a c ζ) x hx y t).2.1 g
theorem flowFactor_ne_zero : automorphyFactor5 a c x ζ ≠ 0 := (matrixPointMap_mul hx t _).trans_ne (mul_ne_zero (matrixPointMap_tensor_ne_zero2 hx t.1) (matrixPointMap_ne_zero hx t))
theorem analyticAt_comp_flow (h : D.IsHolomorphicAtIdentity f) : AnalyticAt ℂ (fun q => f (chosenPoint x (G a c q))) ζ :=
  let ⟨e, _, b⟩ := sigma_equivariant idealUnit hbMem hx (bounded_entries_of_analytic a c ζ) (isAut_flow a c) t; analyticAt_comp_holomorphic h (e.mono fun _ h => h.1) b
theorem analyticAt_slash (h : D.IsHolomorphicAtIdentity f) : AnalyticAt ℂ (slashAction2 a c k f x) ζ := (analyticAt_comp_flow hx t h).div
  (AnalyticAt.pow (f := fun q => D.idx5 (G a c q) x) (matrixPointMap_mem_subalgebra (bounded_entries_of_analytic a c ζ) x) k) (pow_ne_zero _ (matrixPointMap_ne_zero hx t))
theorem norm_slash_sq_eq : ‖slashAction2 a c k f x ζ‖ ^ 2 * ‖automorphyFactor5 a c x (I * (2 * ζ.im : ℝ))‖ ^ k = norm2 D k f y ^ 2 := by
  have := norm_ne_zero_iff.2 (matrixPointMap_ne_zero hx t)
  rw [← finiteness_branch_of_auxiliary_results hx t, slashAction2, chosenPoint_eq idealUnit hx (isAut_flow a c ζ) t, normFromZero_sq, norm_div, norm_pow, mul_pow, div_pow, pow_right_comm _ 2 k]
  field_simp
theorem slash_periodic (h : IsAut2 D.L D.y₀ γ) {p : ℂ} (e : domainActionMatrix D γ = G a c p) (l : f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y) :
    slashAction2 a c k f x (ζ + p) = slashAction2 a c k f x ζ := by
  have := (rational_action_mul idealUnit hx (isAut_flow a c ζ) t (integral_automorph_props h).1).1 ((integral_automorph_props h).2.2 y t.1)
  rw [slashAction2, slashAction2, add_comm, flow_add, ← e, chosenPoint_eq idealUnit hx (N.ComplexStructureProjections.mul_mem12 (integral_automorph_props h).1 (isAut_flow a c ζ)) this, chosenPoint_eq idealUnit hx (isAut_flow a c ζ) t,
    matrixPointMap_mul hx t, l, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (finite_coord_valuations_below_one dist_sq_le_of_segment h t.1).1)]
theorem gram_mul_norm_sq_eq : rho2 D y x * ‖automorphyFactor5 a c x ζ‖ ^ 2 = blockMinGram D x * ‖automorphyFactor5 a c x (I * (2 * ζ.im : ℝ))‖ := by
  have := norm_ne_zero_iff.2 (matrixPointMap_tensor_ne_zero2 hx t.1)
  rw [← finiteness_branch_of_auxiliary_results hx t, automorphyFactor5, matrixPointMap_mul hx t, rho2, norm_mul]
  field_simp
end
theorem flowFactor_root_ratio_bound {S : Set ℂ} (T : ∀ ζ ∈ S, ∃ y, movesTo D (G a c ζ) x y) {u v : ℂ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : ∀ r ∉ S, t * ‖u - r‖ ≤ ‖v - r‖) : t ^ (D.n * 2) * ‖automorphyFactor5 a c x u‖ ≤ ‖automorphyFactor5 a c x v‖ := by
  obtain ⟨p, d, e⟩ := exists_poly_flowFactor a c x
  rw [← e, ← e]
  exact poly_eval_ratio_bound p t0 t1 d fun r z => h r fun m => (T r m).elim fun _ t => flowFactor_ne_zero hx t ((e r).symm.trans z)
theorem norm_monotone_imaginary (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, movesTo D (G a c ζ) x y) {s t : ℝ} (s0 : 0 ≤ s) (l : s ≤ t) :
    ‖automorphyFactor5 a c x (I * s)‖ ≤ ‖automorphyFactor5 a c x (I * t)‖ := by
  have := flowFactor_root_ratio_bound hx (S := {ζ | 0 ≤ ζ.im}) T (u := I * s) (v := I * t) zero_le_one le_rfl fun r m => by
    have m : r.im < 0 := not_le.1 m
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im]
    nlinarith
  rwa [one_pow, one_mul] at this
theorem tendsto_norm_atTop_imaginary (j : Fin a.m) : Tendsto (fun t : ℝ => ‖automorphyFactor5 a (Pi.single j 1) x (I * (2 * t : ℝ))‖) atTop atTop := by
  obtain ⟨p, -, hp⟩ := exists_poly_flowFactor a (Pi.single j 1) x
  have d : 0 < p.degree := not_le.1 fun h => bracket_basis_ne_zero a hx j (by
    have fix : ∀ s : ℝ, x = nilpotentExp (s • frameZeroSet (a.N j)) *ᵥ x := fun s => by_contra fun c => by
      have t := related_expFlow_point a (Pi.single j 1) hx s
      have e := gram_mul_norm_sq_eq hx t
      have e2 : ∀ ζ, ‖automorphyFactor5 a (Pi.single j 1) x ζ‖ = blockMinGram D x := fun ζ => by
        rw [← norm_flowFactor_zero a (Pi.single j 1), ← hp, ← hp, Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [frameVariable_single] at t e
      rw [e2, e2, ← sq, mul_eq_right₀ (pow_pos (blockMinGram_pos hx) 2).ne', rho2, div_eq_one_iff_eq
        (pow_ne_zero _ (norm_ne_zero_iff.2 (matrixPointMap_tensor_ne_zero2 hx t.1))), mul_comm] at e
      exact ((dist_sq_le_of_segment D).2.2.2.1 x hx _ t.1 c).ne e
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [quadExpMap_mulVec, smul_lie, lie_smul] at h1 h2
    linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1)
  simp only [← hp]
  exact p.tendsto_norm_atTop d (by
    simp only [norm_mul, norm_I, norm_real, one_mul]
    exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp))

end PureShimura2.SubdataAndModularForms.H
