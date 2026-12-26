/- Reading edition
Computes the positive eigenspace projection, proves injectivity of the bracket action on
the opposite eigenspace, and establishes analyticity of domain coordinates under chart
hypotheses.
-/

import P.PureShimura.Z.ZilberPinkStructuralHypotheses
import P.PureShimura.A.AdjointRepresentationEigenvectors
import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.PureShimura.C.ComplexStructureProjectorAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)
namespace AdjointCharts
open PureShimura2.negStep Filter Topology
variable {D : Datum2} {x y : Vec2 D.n ℝ} {ξ v : Vec2 D.n ℂ} {a : ℂ}

theorem positive_proj_apply_eigenvector (h : LaurentPoly y a v) : D.bracket2 y *ᵥ v = -((2 : ℂ)⁻¹ * (I * a + a * a)) • v := by
  rw [Datum2.bracket2, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h]
  module
theorem positive_proj_eq_self_of_eigen_I (h : LaurentPoly y I v) : D.bracket2 y *ᵥ v = v := by
  rw [positive_proj_apply_eigenvector h, I_mul_I]; module
theorem eigen_neg_I_of_negative_proj_fixed (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) : LaurentPoly y (-I) ξ := h ▸ pm_mulVec_eigen_neg_I hy ξ
theorem positive_and_zero_proj_exp_ad (h : LaurentPoly y (-I) ξ) (hWitness : LaurentPoly y I v) : D.bracket2 y *ᵥ D.e2 ξ *ᵥ v = v ∧
    (1 - D.bracket2 y - D.pm y) *ᵥ D.e2 ξ *ᵥ v = ad D.L ℂ ξ *ᵥ v := by
  have h1 := h.monoElt hWitness
  have h2 := h.monoElt h1
  have e : D.bracket2 y + D.pm y = -(D.complexAdjoint y * D.complexAdjoint y) := by rw [Datum2.bracket2, Datum2.pm, sq]; module
  rw [neg_add_cancel] at h1 h2
  rw [add_zero] at h2
  constructor
  · rw [exp_mulVec_expand, mulVec_add, mulVec_add, mulVec_smul, positive_proj_eq_self_of_eigen_I hWitness, positive_proj_apply_eigenvector h1, positive_proj_apply_eigenvector h2]; simp
  · rw [sub_sub, e, sub_neg_eq_add, add_mulVec, one_mulVec, ← mulVec_mulVec, exp_mulVec_expand]
    unfold LaurentPoly at hWitness h1 h2
    simp only [mulVec_add, mulVec_smul, hWitness, h1, h2, smul_smul, mul_assoc, neg_mul_neg, I_mul_I, zero_smul, mulVec_zero]
    module
theorem inj (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) (z : ∀ v, LaurentPoly y I v → ad D.L ℂ ξ *ᵥ v = 0) : ξ = 0 := by
  have w := eigen_neg_I_of_negative_proj_fixed hy h
  refine eq_zero_of_mulVec_eq_zero (L.killing_det_ne_zero (R := ℂ) D.mem) (dotProduct_eq_zero _ fun u => ?_)
  have k : ∀ u, (D.complexAdjoint y *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ξ = I * (u ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ξ) := fun u => by
    rw [Datum2.complexAdjoint, L.killing_ad_mulVec_left, show ad D.L ℂ (permutationTags y) *ᵥ ξ = -I • ξ from w, mulVec_smul, dotProduct_smul]; simp
  have a1 : (D.bracket2 y *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ξ = u ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ξ := by
    rw [Datum2.bracket2, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, neg_dotProduct, smul_dotProduct,
      add_dotProduct, smul_dotProduct, k (D.complexAdjoint y *ᵥ u), k u]
    simp only [smul_eq_mul]
    linear_combination (-(u ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ξ)) * I_mul_I
  have a2 := k (D.bracket2 y *ᵥ u)
  rw [a1, Datum2.complexAdjoint, L.ad_mul_vec_antisymm, neg_dotProduct, L.killing_ad_mulVec_left, neg_neg, L.ad_mul_vec_antisymm, z _ (proj_mulVec_eigen_I hy u), neg_zero, mulVec_zero,
    dotProduct_zero] at a2
  rw [dotProduct_comm]
  exact (mul_eq_zero.1 a2.symm).resolve_left I_ne_zero
theorem change_support_weight_bound (idealUnit : N.domainAutomorphismProperties) (hx : x ∈ D.X) (h : D.pm x *ᵥ ξ = ξ) (t : D.IsAdjointDomainShift ξ x y) :
    (∀ v, LaurentPoly x I v → LaurentPoly y I (D.e2 ξ *ᵥ v)) ∧ ∀ u, LaurentPoly y I u → LaurentPoly x I (D.e2 (-ξ) *ᵥ u) := by
  have w := eigen_neg_I_of_negative_proj_fixed hx h
  have ww : LaurentPoly y I (permutationTags y - D.e2 ξ *ᵥ permutationTags x) := t.2 ▸ proj_mulVec_eigen_I t.1 _
  have c : D.e2 ξ * D.complexAdjoint x = (D.complexAdjoint y - ad D.L ℂ (permutationTags y - D.e2 ξ *ᵥ permutationTags x)) * D.e2 ξ := by
    rw [ad_sub, Datum2.complexAdjoint, Datum2.complexAdjoint, sub_sub_cancel]
    exact ((idealUnit D).1 ξ (((idealUnit D).2.2 x hx).2.1 ξ h)).2 _
  refine ⟨fun v hWitness => ?_, fun u hu => ?_⟩
  · refine FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.k1_2 (E := (D.complexAdjoint y).mulVecLin) (W := (ad D.L ℂ (permutationTags y - D.e2 ξ *ᵥ permutationTags x)).mulVecLin) I_mul_I
      (fun u => ?_) (fun u => ?_) ?_ <;> simp only [mulVecLin_apply]
    · rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, ResidueVector t.1, neg_mulVec]
    · rw [mulVec_mulVec, ww.shift, add_mulVec, smul_mulVec, mulVec_mulVec]
    · rw [← mulVec_smul, ← show D.complexAdjoint x *ᵥ v = I • v from hWitness, mulVec_mulVec v (D.e2 ξ), c, ← mulVec_mulVec, sub_mulVec,
        sub_sub_cancel]
  · have z := LaurentPoly.eq_zero_of_laurent_int_mul_I t.1 2 (ww.monoElt hu) (by push_cast; ring) (by norm_num)
    have : D.complexAdjoint x * D.e2 (-ξ) = D.e2 (-ξ) * (D.complexAdjoint y - ad D.L ℂ (permutationTags y - D.e2 ξ *ᵥ permutationTags x)) := by
      rw [← one_mul (D.complexAdjoint x), ← (e2_neg_mul_self hx w).1, mul_assoc _ (D.e2 ξ), c, mul_assoc, mul_assoc, (e2_neg_mul_self hx w).2, mul_one]
    rw [LaurentPoly, mulVec_mulVec, this, ← mulVec_mulVec, sub_mulVec, z, sub_zero, hu, mulVec_smul]
theorem eigen_I_of_complement_mul_eq_zero {Q : SquareMatrix D.n ℂ} (hy : y ∈ D.X) (h : (1 - D.bracket2 y) * Q = 0) (u : Vec2 D.n ℂ) : LaurentPoly y I (Q *ᵥ u) := by
  rw [sub_mul, one_mul, sub_eq_zero] at h
  rw [h, ← mulVec_mulVec]; exact proj_mulVec_eigen_I hy _
theorem analyticAt_exp_ad_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Vec2 D.n ℂ} {p : E} (h : AnalyticAt ℂ f p)
    (i j : Fin D.n) : AnalyticAt ℂ (fun q => D.e2 (f q) i j) p := by
  have k : ∀ i j, AnalyticAt ℂ (fun q => ad D.L ℂ (f q) i j) p := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.1 h l).mul analyticAt_const
  simp only [Datum2.e2, sq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact (analyticAt_const.add (k i j)).add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => (k i l).mul (k l j)))
theorem basepoint_mem_domain (D : Datum2) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem analyticAt_coord_comp_chart (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hbMem : N.AdaptedValuationEstimates) (c : FunctionalTranscendence.ThetaCoordinateChange D) (hx : x ∈ D.X) {v : Fin c.N → ℂ} (hWitness : v ∈ c.Ω) :
    AnalyticAt ℂ (fun v => D.co x (c.pt v)) v := by
  have h0 := basepoint_mem_domain D
  have pm : ∀ u, D.pm D.y₀ *ᵥ c.B *ᵥ u = c.B *ᵥ u := fun u => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have hMulVecProp : ∀ u, N.isAutomorphismMatrix D (D.e2 (c.B *ᵥ u)) := fun u => (idealUnit D).1 _ (((idealUnit D).2.2 _ h0).2.1 _ (pm u))
  have tr : ∀ u ∈ c.Ω, N.movesTo D (D.e2 (c.B *ᵥ u)) D.y₀ (c.pt u) := fun u h => by
    have := ((((ch D).1 _ h0).2 _ (c.bij.1 u h).1).2.1)
    rwa [← (c.bij.2 _ (c.bij.1 u h).1).2.2, (c.bij.1 u h).2] at this
  obtain ⟨Φ, a, -, e⟩ := hbMem D x hx _ (c.bij.1 v hWitness).1
  have g : AnalyticAt ℂ (fun u i j => D.e2 (c.B *ᵥ (u - v)) i j) v := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    analyticAt_exp_ad_entry (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp (analyticAt_id.sub analyticAt_const)) i j
  have g1 : (fun i j => D.e2 (c.B *ᵥ (v - v)) i j) = (1 : SquareMatrix D.n ℂ) := by
    rw [sub_self, mulVec_zero, Datum2.e2, eq_zero_of_ad_eq_zero]; simp
  have hgTendsto := g.continuousAt.tendsto
  rw [g1] at hgTendsto
  refine (a.comp_of_eq g g1).congr ?_
  filter_upwards [hgTendsto.eventually (e _ univ_mem), c.op.1.mem_nhds hWitness] with u h hu
  obtain ⟨z, -, t, r⟩ := h (hMulVecProp _)
  have t' := ((((idealUnit D).2.2 _ h0).2.2.2 _ _ (hMulVecProp v) (tr v hWitness)).2.1 _ z (hMulVecProp (u - v))).1 t
  rw [← exp_add_of_eigen h0 (eigen_neg_I_of_negative_proj_fixed h0 (pm _)) (eigen_neg_I_of_negative_proj_fixed h0 (pm _)), ← mulVec_add, sub_add_cancel] at t'
  rw [← (((idealUnit D).2.2 _ h0).2.2.2 _ _ (hMulVecProp u) (tr u hu)).1 z t']
  exact r.symm

theorem analytic_charts_of_domain_properties (overflow_le_bucket_capacity : F.SpecialLieStructure) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hbMem : N.AdaptedValuationEstimates) : G.AnalyticProjectionSections := by
  intro D c U x o
  obtain ⟨-, -, -, -, -, li, fr, -⟩ := overflow_le_bucket_capacity D U x o
  have b := Module.finBasisOfFinrankEq ℂ _ fr
  obtain ⟨π, hπ⟩ := (D.slice U x).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have pm : ∀ s : D.slice U x, D.pm x *ᵥ s.1 = s.1 := fun s => by
    obtain ⟨u, hu⟩ := s.2.2
    have w : LaurentPoly x (-I) s.1 := hu ▸ pm_mulVec_eigen_neg_I o.1 u
    rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w, mulVec_smul, w, smul_smul, smul_smul,
      neg_mul_neg, mul_neg, I_mul_I]
    module
  let q : Option (Fin (D.hFinMod U x)) × Option (Fin (D.hFinMod U x)) → SquareMatrix D.n ℂ := fun a => a.1.elim (a.2.elim (D.bracket2 x) fun _ => 0)
    fun i => a.2.elim (ad D.L ℂ (b i) * D.bracket2 x) fun j => (2 : ℂ)⁻¹ • (ad D.L ℂ (b i) * ad D.L ℂ (b j) * D.bracket2 x)
  have eq : ∀ z, G.quadraticCombination q z = D.e2 (b.equivFun.symm z).1 * D.bracket2 x := fun z => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Datum2.e2, L.ad_sum, sq, Finset.sum_mul_sum]
    simp only [G.quadraticCombination, q, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Submodule.coe_smul, ad_smul, smul_mul_smul_comm, add_mul,
      Finset.sum_mul, Finset.smul_sum, add_assoc]
    simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add]
  refine ⟨q, fun v => b.equivFun (π (D.co x (c.pt v))), fun v => D.e2 (-D.co x (c.pt v)), fun y hy z h => ?_,
    fun v hWitness => ⟨((LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap ∘ₗ π)).analyticAt _).comp (analyticAt_coord_comp_chart ch idealUnit hbMem c o.1 hWitness),
      analyticAt_exp_ad_entry (analyticAt_coord_comp_chart ch idealUnit hbMem c o.1 hWitness).neg, fun h => ?_⟩⟩
  · obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 y hy
    rw [eq] at h
    generalize b.equivFun.symm z = s at h
    have p2 : D.pm x *ᵥ (-D.co x y + s.1) = -D.co x y + s.1 := by rw [mulVec_add, mulVec_neg, p, pm]
    have := inj o.1 p2 fun v hWitness => by
      have k := (change_support_weight_bound idealUnit o.1 p t).2 _ (eigen_I_of_complement_mul_eq_zero hy h.1 v)
      rw [← mulVec_mulVec, positive_proj_eq_self_of_eigen_I hWitness, mulVec_mulVec, ← exp_add_of_eigen o.1 (eigen_neg_I_of_negative_proj_fixed o.1 p).neg2 (eigen_neg_I_of_negative_proj_fixed o.1 (pm s))] at k
      rw [← (positive_and_zero_proj_exp_ad (eigen_neg_I_of_negative_proj_fixed o.1 p2) hWitness).2, sub_mulVec, sub_mulVec, one_mulVec, positive_proj_eq_self_of_eigen_I k, k.pm rfl, sub_self, sub_zero]
    rw [li y hy, neg_add_eq_zero.1 this]; exact s.2
  · have hy := h.1
    obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 _ hy
    have e : (π (D.co x (c.pt v))).1 = D.co x (c.pt v) :=
      congrArg Subtype.val (LinearMap.congr_fun hπ ⟨_, (li _ hy).1 h⟩)
    rw [eq, LinearEquiv.symm_apply_apply, e]
    refine ⟨ext_iff_mulVec.2 fun u => ?_, ext_iff_mulVec.2 fun u => ?_⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, positive_proj_eq_self_of_eigen_I ((change_support_weight_bound idealUnit o.1 p t).1 _ (proj_mulVec_eigen_I o.1 u)), sub_self,
        zero_mulVec]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, positive_proj_eq_self_of_eigen_I ((change_support_weight_bound idealUnit o.1 p t).2 _ (proj_mulVec_eigen_I hy u)), mulVec_mulVec,
        (e2_neg_mul_self o.1 (eigen_neg_I_of_negative_proj_fixed o.1 p)).2, one_mulVec]

theorem exists_poly_eval_eq_affine_map {n : ℕ} (f : SquareMatrix n ℂ →ₗ[ℂ] ℂ) (a : ℂ) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ Q : SquareMatrix n ℂ, eval (fun r => Q r.1 r.2) p = f Q + a :=
  ⟨∑ r, MvPolynomial.X r * C (f (Matrix.single r.1 r.2 1)) + C a, fun Q => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single Q]
    simp only [map_add, map_sum, map_mul, eval_X, eval_C, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]⟩
theorem arc_bound_of_chart_properties (tb : Siegel2.HolomorphicTranscendenceDegreeRules) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) : G.TranscendenceDegreeComparison := by
  intro D y Q a ar ho cl rk
  have h0 := basepoint_mem_domain D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar.2.1 t ht)
  let T : SquareMatrix D.n ℂ → Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix D.n ℂ × Vec2 D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.bracket2 D.y₀ * A) ∘ₗ adLinear D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.bracket2 D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v hWitness => ?_
    rw [← (positive_and_zero_proj_exp_ad (eigen_neg_I_of_negative_proj_fixed h0 (k 0 z0).1) hWitness).1, ← positive_proj_eq_self_of_eigen_I ((change_support_weight_bound idealUnit h0 (k 0 z0).1 (k 0 z0).2.1).1 v hWitness), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.bracket2 D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => exists_poly_eval_eq_affine_map (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.bracket2 D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => exists_poly_eval_eq_affine_map (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.bracket2 D.y₀ - D.pm D.y₀)) 0
  have hEvalMapMatrixEq : ∀ t, (eval (partitionEntropy Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine (tb _ _ a _ _ ho ar.1 rk).2 fun j => ⟨Polynomial.C (Matrix.of M).det * Polynomial.X -
    Polynomial.C (((Matrix.of M).adjugate *ᵥ r) j), ⟨0, z0, fun e => ?_⟩, fun t ht => ?_⟩
  · have := congrArg (fun p => p.coeff 1) e
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, Polynomial.coeff_zero] at this
    rw [RingHom.map_det, hEvalMapMatrixEq, hS, LinearMap.toMatrix'_id, det_one] at this
    exact one_ne_zero this
  · have w := eigen_neg_I_of_negative_proj_fixed h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.bracket2 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := positive_and_zero_proj_exp_ad w ((change_support_weight_bound idealUnit h0 (k t ht).1 (k t ht).2.1).2 _ (eigen_I_of_complement_mul_eq_zero (ar.2.1 t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (e2_neg_mul_self h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (partitionEntropy Q t) ∘ r = (eval (partitionEntropy Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [hEvalMapMatrixEq, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have hEvalAdjugateMulVec := (eval (partitionEntropy Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at hEvalAdjugateMulVec
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hEvalAdjugateMulVec]
    exact sub_self _
end AdjointCharts

end PureShimura2
