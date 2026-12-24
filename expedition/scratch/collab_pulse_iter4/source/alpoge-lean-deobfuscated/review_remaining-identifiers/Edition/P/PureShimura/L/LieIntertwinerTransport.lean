/- Reading edition
Studies matrix pairs intertwining two Lie lattice adjoint actions, showing conjugation
transports Killing forms, domains, point maps and holomorphy, and derives symmetry and
equivariance identities for the point map.
-/

import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
import P.PureShimura.C.ChartTranslationJacobianIdentity
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.L.LocalOrbitParametrizationByExponential

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.A
open Matrix Complex PureShimura2.L
open W (isLieEmbeddingWithBasepoint FrameworkConditions)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram tensor2 ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (degree4 liftToGenericFiber E base_point_mem_domain channelSide rebased_domain_eq)
open Z.Lattice5 (map_ofReal_mul8 map_ofReal_mul_eq_one2 map_ofReal movesTo_map_ofReal familySize_mul exists_inverse_pair_moving_base)

section
variable {n : ℕ} {L L' : LieLattice2 n} {g g' : SquareMatrix n ℝ} {a a' x : Vec2 n ℝ} {m : a ∈ periodPoints2 L} {m' : a' ∈ periodPoints2 L'}
structure Is (L L' : LieLattice2 n) (g g' : SquareMatrix n ℝ) : Prop where
  e : g * g' = 1
  h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g
variable (i : Is L L' g g')
include i
lemma Is.e' : g' * g = 1 := mul_eq_one_comm.1 i.e
lemma Is.mulVec_mulVec_cancel2 (x : Vec2 n ℝ) : g' *ᵥ g *ᵥ x = x := by rw [mulVec_mulVec, i.e', one_mulVec]
lemma Is.ad (x : Vec2 n ℝ) : ad L' ℝ (g *ᵥ x) = g * ad L ℝ x * g' := by rw [i.h, mul_assoc, i.e, mul_one]
lemma Is.symm : Is L' L g' g := ⟨i.e', fun x => by
  have := i.ad (g' *ᵥ x)
  rw [mulVec_mulVec, i.e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, i.e', one_mul]⟩
lemma Is.mul {L'' : LieLattice2 n} {k k' : SquareMatrix n ℝ} (j : Is L' L'' k k') : Is L L'' (k * g) (g' * k') :=
  ⟨by rw [mul_assoc, ← mul_assoc g, i.e, one_mul, j.e], fun x => by
    rw [mul_assoc, i.h, ← mul_assoc, j.h, mulVec_mulVec, mul_assoc]⟩
lemma Is.hermitianDomain2 (h : g *ᵥ a ∈ hermitianDomain2 L' a') (m : a ∈ periodPoints2 L) (k : x ∈ hermitianDomain2 L a) : g *ᵥ x ∈ hermitianDomain2 L' a' := by
  rw [PureShimura2.hermitianDomain2, connectedComponentIn_eq h]
  exact (isPreconnected_connectedComponentIn.image (g *ᵥ ·) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn ⟨a, mem_connectedComponentIn m, rfl⟩ (by
      rintro _ ⟨z, b, rfl⟩
      exact mem_periodPoints_of_conj i.e' i.symm.h ((i.mulVec_mulVec_cancel2 z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, k, rfl⟩
lemma Is.eq_of_comp_equiv_symm_eq (h : g *ᵥ a ∈ PureShimura2.hermitianDomain2 L' a') (m : a ∈ periodPoints2 L) (m' : a' ∈ periodPoints2 L') : g' *ᵥ a' ∈ PureShimura2.hermitianDomain2 L a :=
  i.symm.hermitianDomain2 (a := g *ᵥ a) (by rw [i.mulVec_mulVec_cancel2]; exact mem_connectedComponentIn m) (connectedComponentIn_subset _ _ h)
    ((connectedComponentIn_eq h).subset (mem_connectedComponentIn m'))
lemma Is.killingMatrix2 : gᵀ * killingMatrix2 L' ℝ * g = killingMatrix2 L ℝ := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ← mul_one (_ * _), ← i.e,
    ← mul_assoc, trace_mul_comm, mul_assoc, ← i.h, ← mul_assoc _ g, ← i.h, mul_assoc g, ← mul_assoc g', i.e', one_mul]
lemma Is.hPolar (y v : Vec2 n ℝ) : hPolar ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ v) = hPolar ⟨n, L, a, m⟩ y v := by
  have p := (SemiconjBy.pow_right (i.h y) 2).eq
  unfold SubdataAndModularForms.hPolar Datum2.twistedKillingForm
  dsimp only
  rw [mulVec_mulVec, ← vecMul_transpose g v, ← dotProduct_mulVec, mulVec_mulVec, ← i.killingMatrix2]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]
lemma Is.map_ofReal_mul_inv_eq_one : g.map ofReal * g'.map ofReal = 1 :=
  (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [i.e, Matrix.map_one _ (map_zero _) (map_one _)])
def Is.powAct : SquareMatrix n ℂ →ₐ[ℂ] SquareMatrix n ℂ where
  toFun M := g.map ofReal * M * g'.map ofReal
  map_one' := by rw [mul_one, i.map_ofReal_mul_inv_eq_one]
  map_mul' M N := by simp only [mul_assoc, EntrywiseAnalyticAt.P.mul_mul_of_mul_eq i.symm.map_ofReal_mul_inv_eq_one, one_mul]
  map_zero' := by simp
  map_add' M N := by rw [mul_add, add_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, i.map_ofReal_mul_inv_eq_one]
lemma Is.conj_action_eq2 (M : SquareMatrix n ℂ) : i.powAct M = g.map ofReal * M * g'.map ofReal := rfl
lemma Is.conj_mulVec_map (M : SquareMatrix n ℂ) (v : Vec2 n ℂ) : i.powAct M *ᵥ g.map ofReal *ᵥ v = g.map ofReal *ᵥ M *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, i.conj_action_eq2, mul_assoc, i.symm.map_ofReal_mul_inv_eq_one, mul_one]
lemma Is.det_conj2 (M : SquareMatrix n ℂ) : (i.powAct M).det = M.det := by
  rw [i.conj_action_eq2, det_mul_comm, ← mul_assoc, i.symm.map_ofReal_mul_inv_eq_one, one_mul]
lemma Is.conj_inv2 (M : SquareMatrix n ℂ) : (i.powAct M)⁻¹ = i.powAct M⁻¹ := by
  rw [i.conj_action_eq2, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i.map_ofReal_mul_inv_eq_one, inv_eq_left_inv i.map_ofReal_mul_inv_eq_one, i.conj_action_eq2, mul_assoc]
lemma Is.map_conj_eq (h : SquareMatrix n ℝ) : (g * h * g').map ofReal = i.powAct (h.map ofReal) := by
  rw [i.conj_action_eq2]
  exact (Matrix.map_mul (f := ofRealHom)).trans (congrArg (· * _) (Matrix.map_mul (f := ofRealHom)))
lemma Is.ad_mulVec_eq_conj2 (Z : Vec2 n ℂ) : PureShimura2.ad L' ℂ (g.map ofReal *ᵥ Z) = i.powAct (PureShimura2.ad L ℂ Z) := by
  have r : ∀ x, PureShimura2.ad L' ℂ (g.map ofReal *ᵥ permutationTags x) = i.powAct (PureShimura2.ad L ℂ (permutationTags x)) := fun x => by
    rw [← complexify_mulVec2, ad_complexify, ad_complexify, i.ad, i.map_conj_eq]
  rw [show Z = permutationTags (fun j => (Z j).re) + I • permutationTags fun j => (Z j).im from funext fun j =>
    (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add, mulVec_smul, ad_add, ad_add, ad_smul, ad_smul, r, r,
    map_add, map_smul]
lemma Is.pm (y : Vec2 n ℝ) : Datum2.pm ⟨n, L', a', m'⟩ (g *ᵥ y) = i.powAct (Datum2.pm ⟨n, L, a, m⟩ y) := by
  simp only [Datum2.pm, Datum2.complexAdjoint, complexify_mulVec2, i.ad_mulVec_eq_conj2, map_smul, map_sub, map_pow]
lemma Is.bracket2 (y : Vec2 n ℝ) : Datum2.bracket2 ⟨n, L', a', m'⟩ (g *ᵥ y) = i.powAct (Datum2.bracket2 ⟨n, L, a, m⟩ y) := by
  simp only [Datum2.bracket2, Datum2.complexAdjoint, complexify_mulVec2, i.ad_mulVec_eq_conj2, map_smul, map_add, map_pow, map_neg]
lemma Is.e2 (Z : Vec2 n ℂ) : Datum2.e2 ⟨n, L', a', m'⟩ (g.map ofReal *ᵥ Z) = i.powAct (Datum2.e2 ⟨n, L, a, m⟩ Z) := by
  simp only [Datum2.e2, i.ad_mulVec_eq_conj2, map_smul, map_add, map_pow, map_one]
lemma Is.co (y x : Vec2 n ℝ) : Datum2.co ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ Datum2.co ⟨n, L, a, m⟩ y x := by
  unfold Datum2.co
  rw [i.pm (m := m), i.pm (m := m), complexify_mulVec2, i.conj_mulVec_map, ← map_one i.powAct, ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add,
    i.conj_inv2, i.conj_mulVec_map, mulVec_smul, map_one]
variable (b : a' = g *ᵥ a)
include b
lemma Is.idx5 (M : SquareMatrix n ℂ) (x : Vec2 n ℝ) : Datum2.idx5 ⟨n, L', a', m'⟩ (i.powAct M) (g *ᵥ x) = Datum2.idx5 ⟨n, L, a, m⟩ M x := by
  subst b
  unfold Datum2.idx5
  rw [i.co (m := m), i.e2 (m := m), i.bracket2 (m := m), ← map_one i.powAct, ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, i.det_conj2,
    map_one]
lemma Is.tensor2 (y : Vec2 n ℝ) : tensor2 ⟨n, L', a', m'⟩ (g *ᵥ y) = i.powAct (tensor2 ⟨n, L, a, m⟩ y) := by
  subst b
  unfold EntrywiseAnalyticAt.tensor2
  rw [i.co (m := m), ← i.e2 (m' := m'), mulVec_neg]
  refine congrArg (fun v => Datum2.e2 _ (-v)) (funext fun j => ?_)
  simp [mulVec, dotProduct]
lemma Is.holomorphic {f : Vec2 n ℝ → ℂ} (h : Datum2.IsHolomorphicAtIdentity ⟨n, L', a', m'⟩ f) : Datum2.IsHolomorphicAtIdentity ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  subst b
  obtain ⟨φ, p, q⟩ := h
  have k := fun x => i.hermitianDomain2 (x := x) (mem_connectedComponentIn m') m
  exact ⟨fun ξ => φ (g.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (g.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, k x hx, i.co a x⟩), fun x hx => (q _ (k x hx)).trans (congrArg φ (i.co a x))⟩
end

variable {D : Datum2} {g g' : SquareMatrix D.n ℝ} {x y : Vec2 D.n ℝ} {f : Vec2 D.n ℝ → ℂ}
lemma isIntertwiner_of_aut (a : hasFamilySizeWithAdvice D g) : Is D.L D.L g g⁻¹ := ⟨mul_nonsing_inv g a.1.1, a.1.2⟩
lemma holomorphic_comp_aut (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (a : hasFamilySizeWithAdvice D g) (h : D.IsHolomorphicAtIdentity f) : D.IsHolomorphicAtIdentity fun x => f (g *ᵥ x) := by
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  rw [EntrywiseAnalyticAt.P.holomorphic_iff_chart c] at h ⊢
  have k := fun v hWitness => c.bij.2 _ (a.2 _ (c.bij.1 v hWitness).1)
  exact (h.comp (fun v hWitness => (Z.Lattice5.analyticAt_chart_translate c a hWitness).differentiableAt.differentiableWithinAt) fun v hWitness => (k v hWitness).1).congr
    fun v hWitness => congrArg f (k v hWitness).2.1.symm
lemma involution_involutive (M : SquareMatrix D.n ℂ) : degree4 D (degree4 D M) = M := by
  have k : (killingMatrix2 D.L ℂ)ᴴ = killingMatrix2 D.L ℂ := Matrix.ext fun i j => (star_intCast _).trans (congrFun (congrFun killing_matrix_transpose i) j)
  simp only [degree4, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, k, mul_assoc,
    nonsing_inv_mul _ EntrywiseAnalyticAt.P.isUnit_killingMatrix_det, mul_one, nonsing_inv_mul_cancel_left _ _ EntrywiseAnalyticAt.P.isUnit_killingMatrix_det]
lemma point_map_star_swap (M : SquareMatrix D.n ℂ) (x y : Vec2 D.n ℝ) : D.idx5 (degree4 D (E D y) * degree4 D M) x = star (D.idx5 (degree4 D (E D x) * M) y) := by
  have d : ∀ M, (degree4 D M).det = star M.det := fun M => by
    rw [degree4, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ EntrywiseAnalyticAt.P.isUnit_killingMatrix_det, mul_one, det_conjTranspose]
  rw [EntrywiseAnalyticAt.P.matrixPointMap_eq_det_lift, EntrywiseAnalyticAt.P.matrixPointMap_eq_det_lift, ← d]
  simp only [liftToGenericFiber, sub_eq_add_neg, EntrywiseAnalyticAt.P.degree_add, EntrywiseAnalyticAt.P.degree_mul4, EntrywiseAnalyticAt.P.degree_neg3, EntrywiseAnalyticAt.P.degree_basis, EntrywiseAnalyticAt.P.degree_projector, mul_assoc, involution_involutive]
lemma tensor_eq_involution (y : Vec2 D.n ℝ) : tensor2 D y = degree4 D (E D y) := (EntrywiseAnalyticAt.P.degree_e2 _).symm
lemma point_map_tensor_symm (x y : Vec2 D.n ℝ) : D.idx5 (tensor2 D y) x = star (D.idx5 (tensor2 D x) y) := by
  simpa only [EntrywiseAnalyticAt.P.degree_basis, mul_one, tensor_eq_involution] using point_map_star_swap 1 x y
lemma point_map_mul_real (a : hasFamilySizeWithAdvice D g) (hx : x ∈ D.X) (M : SquareMatrix D.n ℂ) : D.idx5 (M * g.map ofReal) x = D.idx5 M (g *ᵥ x) * realScaledPeriod D g x :=
  EntrywiseAnalyticAt.P.automorphyFactor_mul2 bounded_frobenius_prime_holds domain_automorphism_properties3 hx (map_ofReal a.1) (movesTo_map_ofReal a hx) M
lemma point_map_tensor_equivariant (a : hasFamilySizeWithAdvice D g) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    D.idx5 (tensor2 D (g *ᵥ y)) (g *ᵥ x) * realScaledPeriod D g x * star (realScaledPeriod D g y) = D.idx5 (tensor2 D y) x := by
  have e : degree4 D (g.map ofReal) * g.map ofReal = 1 := by
    rw [degree4, show (g.map ofReal)ᴴ = (g.map ofReal)ᵀ from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
      N.ComplexStructureProjections.killing_invariant_of_automorphism (map_ofReal a.1), nonsing_inv_mul _ EntrywiseAnalyticAt.P.isUnit_killingMatrix_det]
  rw [← mul_one (tensor2 D y), ← e, ← mul_assoc, point_map_mul_real a hx, tensor_eq_involution y, point_map_star_swap, point_map_mul_real a hy, ← tensor_eq_involution, star_mul', ← point_map_tensor_symm, mul_right_comm]
lemma point_map_basepoint_one (cn : ProjectiveThetaImageInvariance) (hx : x ∈ D.X) : D.idx5 (tensor2 D D.y₀) x = 1 := by
  rw [tensor2, EntrywiseAnalyticAt.Y.coeff_monomial_sum_of_not_mem, star_zero, neg_zero, EntrywiseAnalyticAt.Y.e2_zero3, EntrywiseAnalyticAt.P.matrixPointMap_one cn hx]
lemma norm_sq_scaledPeriod_mul_gram (a : hasFamilySizeWithAdvice D g) (hx : x ∈ D.X) : ‖realScaledPeriod D g x‖ ^ 2 * blockMinGram D (g *ᵥ x) = blockMinGram D x := by
  rw [EntrywiseAnalyticAt.blockMinGram, EntrywiseAnalyticAt.blockMinGram, ← point_map_tensor_equivariant a hx hx, norm_mul, norm_mul, norm_star]; ring
open scoped Matrix.Norms.Operator in
lemma exp_mulVec_of_eigenvector {n : ℕ} {M : SquareMatrix n ℂ} {v : Vec2 n ℂ} {a : ℂ} (h : M *ᵥ v = a • v) : NormedSpace.exp M *ᵥ v = exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Complex.exp_eq_exp_ℂ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

end PureShimura2.SubdataAndModularForms.A
