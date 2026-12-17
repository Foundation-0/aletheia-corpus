/- Reading edition
Proves the identity component of Lie automorphisms is closed, contains exponentials of
adjoint maps, is closed under products and inverses, and has compact bounded orbits,
verifying the framework conditions.
-/

import P.PureShimura.L.LieIntertwinerTransport
import P.PureShimura.E.ExponentialOrbitDescriptions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.A
open Matrix PureShimura2.L Filter Topology
open NormedSpace (exp)
open W (FrameworkConditions)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open N (isAutomorphismMatrix)
open Z.Lattice5 (familySize_mul)

lemma exp_factorization_near_one {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (l : 𝔸 →ₗ[ℝ] F)
    (q : 𝔸 →ₗ[ℝ] 𝔸 →ₗ[ℝ] F) (k : ∀ w, l w = 0 → w ∈ LinearMap.range a) {O : Set E} (hO : O ∈ 𝓝 0) :
    ∀ᶠ g in 𝓝 (1 : 𝔸), ∃ x ∈ O, ∃ w, g = exp (a x) * (1 + w) ∧ (l w = q w w → w = 0) := by
  obtain ⟨W, hW⟩ := (LinearMap.range a).exists_isCompl
  have := FiniteDimensional.complete ℝ (E × W)
  obtain ⟨K, -, hK⟩ := (l ∘ₗ W.subtype).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun w h =>
    Subtype.ext (Submodule.disjoint_def.1 hW.1 w (k w h) w.2))
  let Q := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ q)
  have d := (N.LocalExponentialSurjectivity.change_support_weight_bound (a ∘ₗ LinearMap.fst ℝ E W) LinearMap.id).fun_mul' ((W.subtypeL.comp
    (ContinuousLinearMap.snd ℝ E W)).hasStrictFDerivAt.const_add 1)
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun g => by
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.2.eq_top.ge (Submodule.mem_top (x := g)))
    exact ⟨(x, ⟨w, hw⟩), by simp [add_comm]⟩)
  simp only [map_zero, NormedSpace.exp_zero, LinearMap.id_apply, add_zero, mul_one] at e
  rw [← e, eventually_map]
  filter_upwards [continuousAt_fst.eventually hO, ((continuous_snd.norm.const_mul (K * ‖Q‖)).tendsto (0 : E × W)).eventually_lt_const
    (show _ < (1 : ℝ) by simp)] with p p1 p2
  refine ⟨p.1, p1, p.2, rfl, fun h => norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))⟩
  have b := (hK.le_mul_norm (map_zero _) p.2).trans (mul_le_mul_of_nonneg_left ((congrArg norm h).trans_le (Q.le_opNorm₂ p.2 p.2)) K.2)
  change ‖p.2.1‖ ≤ _ at b
  change _ * ‖p.2.1‖ < 1 at p2
  nlinarith [norm_nonneg p.2.1]
lemma exp_continuousAt_zero_and_local_inverse {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ContinuousAt exp (0 : 𝔸) ∧ ∃ s : 𝔸 → 𝔸, ∀ᶠ x in 𝓝 0, s (exp x) = x :=
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  ⟨h.continuousAt, _, h.eventually_left_inverse⟩
lemma eq_of_sq_eq_posSemidef {n : ℕ} {Q s s' : SquareMatrix n ℝ} (h : Q.PosDef) (a : sᵀ * Q = Q * s) (a' : s'ᵀ * Q = Q * s') (p : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s *ᵥ v)
    (p' : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s' *ᵥ v) (e : s * s = s' * s') : s = s' := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint h a
  have z : ∀ w, w ⬝ᵥ Q *ᵥ w ≤ 0 → w = 0 := fun w k => by_contra fun o => (h.dotProduct_mulVec_pos o).not_ge k
  refine c.ext' fun t _ v k => by_contra fun o => ?_
  have hSqAction : s' *ᵥ s' *ᵥ v = (t * t) • v := by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, k, mulVec_smul, k, smul_smul]
  rcases lt_trichotomy t 0 with l | l | l
  · have := p v
    rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
    exact o (by rw [z v (nonpos_of_mul_nonneg_right this l), mulVec_zero, mulVec_zero])
  · rw [l, mul_zero, zero_smul] at hSqAction
    rw [l, zero_smul] at k
    refine o (k.trans (z (s' *ᵥ v) (Eq.le ?_)).symm)
    have := congrArg (fun M => v ⬝ᵥ M *ᵥ s' *ᵥ v) a'
    simpa only [← mulVec_mulVec, dotProduct_mulVec v s'ᵀ, vecMul_transpose, hSqAction, mulVec_zero, dotProduct_zero] using this
  have := p' (s' *ᵥ v - t • v)
  rw [show s' *ᵥ (s' *ᵥ v - t • v) = -t • (s' *ᵥ v - t • v) by rw [mulVec_sub, hSqAction, mulVec_smul]; module, mulVec_smul,
    dotProduct_smul, smul_eq_mul] at this
  exact o (k.trans (sub_eq_zero.1 (z _ (nonpos_of_mul_nonneg_right this (neg_neg_of_pos l)))).symm)

variable {D : Datum2} {g h t : SquareMatrix D.n ℝ} {x y : Vec2 D.n ℝ}
lemma continuous_ad3 : Continuous (ad D.L ℝ) := (adLinear D.L ℝ).continuous_of_finiteDimensional
lemma tendsto_ad_zero : Tendsto (ad D.L ℝ) (𝓝 0) (𝓝 0) := continuous_ad3.tendsto' _ _ ad_zero
lemma isClosed_automorphisms : IsClosed {g | hasFamilySizeWithAdvice D g} := by
  rw [show {g | hasFamilySizeWithAdvice D g} = {g | gᵀ * killingMatrix2 D.L ℝ * g = killingMatrix2 D.L ℝ} ∩ ((⋂ x, {g | g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g}) ∩
    ⋂ y ∈ D.X, (· *ᵥ y) ⁻¹' D.X) from Set.ext fun g => ⟨fun h => ⟨N.ComplexStructureProjections.killing_invariant_of_automorphism h.1, Set.mem_iInter.2 h.1.2, Set.mem_iInter₂.2 h.2⟩,
      fun h => ⟨⟨(right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne ((congrArg det h.1).trans_ne (killing_det_ne_zero D.mem)))).isUnit,
        Set.mem_iInter.1 h.2.1⟩, Set.mem_iInter₂.1 h.2.2⟩⟩]
  have c := fun y : Vec2 D.n ℝ => (continuous_id (X := SquareMatrix D.n ℝ)).matrix_mulVec (continuous_const (y := y))
  exact (isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id) continuous_const).inter
    ((isClosed_iInter fun x => isClosed_eq (continuous_id.matrix_mul continuous_const) ((continuous_ad3.comp (c x)).matrix_mul continuous_id)).inter
      (isClosed_biInter fun y _ => (hermitianDomain_complexModel_eq_image D.mem).2.preimage (c y)))
lemma one_mem_component : 1 ∈ FrameworkConditions D := mem_connectedComponentIn ⟨N.ComplexStructureProjections.one_mem8, fun y h => (one_mulVec y).symm ▸ h⟩
lemma isAut_of_mem_component (a : g ∈ FrameworkConditions D) : hasFamilySizeWithAdvice D g := connectedComponentIn_subset {g | hasFamilySizeWithAdvice D g} 1 a
lemma component_isClosed2 : IsClosed (FrameworkConditions D) := isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
  (subset_closure one_mem_component) (closure_minimal (connectedComponentIn_subset _ _) isClosed_automorphisms))
lemma exp_ad_mem_component (x : Vec2 D.n ℝ) : exp (ad D.L ℝ x) ∈ FrameworkConditions D :=
  (isPreconnected_range (continuous_exp_smul_const (ad D.L ℝ x))).subset_connectedComponentIn (x := 1) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← ad_smul]
    exact exp_ad_preserves_domain D _) ⟨1, by simp⟩
lemma mul_mem_component_of (r : hasFamilySizeWithAdvice D g) (a : t ∈ FrameworkConditions D) (b : g * t ∈ FrameworkConditions D) (k : h ∈ FrameworkConditions D) : g * h ∈ FrameworkConditions D := by
  rw [FrameworkConditions, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (g * ·) (continuous_const.matrix_mul continuous_id).continuousOn).subset_connectedComponentIn
    ⟨t, a, rfl⟩ (by rintro _ ⟨_, c, rfl⟩; exact familySize_mul r (isAut_of_mem_component c)) ⟨h, k, rfl⟩
lemma mul_mem_component (a : g ∈ FrameworkConditions D) (k : h ∈ FrameworkConditions D) : g * h ∈ FrameworkConditions D := mul_mem_component_of (isAut_of_mem_component a) one_mem_component ((mul_one g).symm ▸ a) k
lemma inv_mem_component (a : g ∈ FrameworkConditions D) : g⁻¹ ∈ FrameworkConditions D :=
  mul_one g⁻¹ ▸ mul_mem_component_of (EntrywiseAnalyticAt.P.inv_of_admissible (isAut_of_mem_component a)) a ((nonsing_inv_mul g (isAut_of_mem_component a).1.1).symm ▸ one_mem_component) one_mem_component
open scoped Matrix.Norms.Operator in
lemma controlled_approx_of_same_point {O : Set (Vec2 D.n ℝ)} (hO : O ∈ 𝓝 0) : ∀ᶠ g in 𝓝 (1 : SquareMatrix D.n ℝ), isAutomorphismMatrix D g → ∃ x ∈ O, exp (ad D.L ℝ x) = g := by
  let e := fun i : Fin D.n => adLinear D.L ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (Pi.single i 1)
  refine (exp_factorization_near_one (adLinear D.L ℝ) (LinearMap.pi fun i => LinearMap.mulRight ℝ (ad D.L ℝ (Pi.single i 1)) -
    LinearMap.mulLeft ℝ (ad D.L ℝ (Pi.single i 1)) - e i) (LinearMap.mk₂ ℝ (fun w w' i => e i w * w') (fun _ _ _ => funext fun _ => by
      simp [add_mul]) (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => mul_add _ _ _) fun _ _ _ =>
        funext fun _ => mul_smul_comm _ _ _) (fun w k => ?_) hO).mono fun g ⟨x, hx, w, e1, e2⟩ a => ⟨x, hx, ?_⟩
  · obtain ⟨y, rfl⟩ := exists_ad_of_derivation D.mem (δ := w) fun x => by
      have hAdMulVec : ∀ i, ad D.L ℝ (w *ᵥ Pi.single i 1) = w * ad D.L ℝ (Pi.single i 1) - ad D.L ℝ (Pi.single i 1) * w := fun i =>
        (sub_eq_zero.1 (congrFun k i)).symm
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, ad_sum, ad_smul, hAdMulVec, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
    exact ⟨y, rfl⟩
  have m := harm.mul (exp_ad_intertwines_ad (L := D.L) (-x)) a.2
  rw [show exp (ad D.L ℝ (-x)) * g = 1 + w from (congrArg _ e1).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * (1 + w))
    (ad_neg x ▸ mul_eq_one_comm.1 (exp_mul_exp_neg _))).trans (one_mul _)))] at m
  rw [e2 (funext fun i => ?_), add_zero, mul_one] at e1
  · exact e1.symm
  have := m (Pi.single i 1)
  rw [add_mulVec, one_mulVec, ad_add] at this
  change w * _ - _ * w - ad D.L ℝ (w *ᵥ _) = ad D.L ℝ (w *ᵥ _) * w
  linear_combination (norm := noncomm_ring) this
lemma isCompact_bounded_orbit (hy : y ∈ D.X) (R : ℝ) : IsCompact {g ∈ FrameworkConditions D | domainSeparation D y (g *ᵥ y) ≤ R} := by
  have c : Continuous (hPolar D y) := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨B, hB⟩ := (hCompact2 (mem_periods_of_mem_domain hy).2 R (isClosed_le c continuous_const) fun _ => id).isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_by_orbit (D := EntrywiseAnalyticAt.P.channelSide hy)
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := -(|C| * (1 + (B + ‖y‖))))
    (b := |C| * (1 + (B + ‖y‖)))).of_isClosed_subset (component_isClosed2.inter (isClosed_le (c.comp ((continuous_id.matrix_mulVec
      continuous_const).sub continuous_const)) continuous_const)) fun g a i _ j _ => abs_le.1 ((hC g (isAut_of_mem_component a.1).1 i j).1.trans ?_)
  have := (norm_le_norm_sub_add (g *ᵥ y) y).trans (add_le_add_left (hB _ a.2) _)
  exact mul_le_mul (le_abs_self C) (add_le_add_right this 1) (by positivity) (abs_nonneg C)
lemma exists_nonzero_coeff (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ v, weightAt D.L y v ∧ x = exp (ad D.L ℝ v) *ᵥ y ∧
    ∀ t, hasFamilySizeWithAdvice D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v := by
  let V : Submodule ℝ (Vec2 D.n ℝ) := ⟨⟨⟨{v | ∀ t, hasFamilySizeWithAdvice D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v}, fun a b t r p q => by
    rw [mulVec_add, a t r p q, b t r p q]⟩, fun t _ _ _ => mulVec_zero t⟩, fun c v a t r p q => by rw [mulVec_smul, a t r p q]⟩
  have s : Lie.Sub D.L V := fun u a v b t r p q => (harm.monoElt r.1.2 u v).trans (by rw [a t r p q, b t r p q]; rfl)
  obtain ⟨Y, a, b, c⟩ := LinearGroup.DomainOrbitGeometry.exists_exp_orbit_rep hy s (s y fun _ _ _ => id) hx (V.sub_mem (fun _ _ p _ => p) fun _ _ _ => id)
  exact ⟨Y, b, c, a⟩
lemma diagonal_equalizer_stable (hy : y ∈ D.X) : IsPreconnected {g ∈ FrameworkConditions D | g *ᵥ y = y} := by
  have Q := (mem_periods_of_mem_domain hy).2
  change (D.twistedKillingForm y).PosDef at Q
  have u := Q.det_pos.ne'.isUnit
  have K : IsCompact {g ∈ FrameworkConditions D | g *ᵥ y = y} := (isCompact_bounded_orbit hy 0).of_isClosed_subset (component_isClosed2.inter (isClosed_eq
    (continuous_id.matrix_mulVec continuous_const) continuous_const)) fun g a => ⟨a.1, by simp [domainSeparation, hPolar, a.2]⟩
  have o : ∀ k ∈ {g ∈ FrameworkConditions D | g *ᵥ y = y}, kᵀ * D.twistedKillingForm y * k = D.twistedKillingForm y := fun k a => by
    have := EntrywiseAnalyticAt.P.twisted_killing_transpose_conj (isAut_of_mem_component (inv_mem_component a.1)).1 (k *ᵥ y)
    rw [(isIntertwiner_of_aut (isAut_of_mem_component a.1)).mulVec_mulVec_cancel2, a.2, nonsing_inv_nonsing_inv _ (isAut_of_mem_component a.1).1.1] at this
    exact (mul_assoc _ _ _).trans this.symm
  let S := fun A : Set (SquareMatrix D.n ℝ) => Prod.fst '' {p : SquareMatrix D.n ℝ × ↥({g ∈ FrameworkConditions D | g *ᵥ y = y} ∩ A) |
    (p.2.1 * p.1)ᵀ * D.twistedKillingForm y = D.twistedKillingForm y * (p.2.1 * p.1) ∧ ∀ v, 0 ≤ v ⬝ᵥ D.twistedKillingForm y *ᵥ (p.2.1 * p.1) *ᵥ v}
  have cl : ∀ A, IsClosed A → IsClosed (S A) := fun A a => by
    have := isCompact_iff_compactSpace.1 (K.inter_right a)
    have c : Continuous fun p : SquareMatrix D.n ℝ × ↥({g ∈ FrameworkConditions D | g *ᵥ y = y} ∩ A) => p.2.1 * p.1 :=
      (continuous_subtype_val.comp continuous_snd).matrix_mul continuous_fst
    refine isClosedMap_fst_of_compactSpace _ (IsClosed.and (isClosed_eq (c.matrix_transpose.matrix_mul continuous_const)
      (continuous_const.matrix_mul c)) ?_)
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_const.dotProduct
      (continuous_const.matrix_mulVec (c.matrix_mulVec continuous_const)))
  have ne : ∀ A, ({g ∈ FrameworkConditions D | g *ᵥ y = y} ∩ A).Nonempty → (FrameworkConditions D ∩ S A).Nonempty := fun A ⟨k, a⟩ =>
    ⟨k⁻¹, inv_mem_component a.1.1, (k⁻¹, ⟨k, a⟩), by
      simp only [Set.mem_setOf_eq, (isIntertwiner_of_aut (isAut_of_mem_component a.1.1)).e, transpose_one, one_mul, mul_one, one_mulVec, true_and]
      exact Q.posSemidef.dotProduct_mulVec_nonneg, rfl⟩
  refine isPreconnected_closed_iff.2 fun A B a b hCover hNonemptyA hNonemptyB => ?_
  obtain ⟨g, m, ⟨⟨_, k⟩, p, rfl⟩, ⟨_, k'⟩, p', rfl⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _ (cl A a) (cl B b)
    (fun g (m : g ∈ FrameworkConditions D) => by
      obtain ⟨v, p, e, -⟩ := exists_nonzero_coeff hy ((isAut_of_mem_component (inv_mem_component m)).2 y hy)
      have s : (D.twistedKillingForm y * exp (-ad D.L ℝ v)).PosDef := (p.ex (mem_periods_of_mem_domain hy)).2.2.1
      have k : exp (-ad D.L ℝ v) * g⁻¹ ∈ {g ∈ FrameworkConditions D | g *ᵥ y = y} := ⟨mul_mem_component (ad_neg v ▸ exp_ad_mem_component (-v)) (inv_mem_component m), by
        rw [← mulVec_mulVec, e, mulVec_mulVec, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec]⟩
      have z : ∀ A (c : _ ∈ A), g ∈ S A := fun A c => ⟨(g, ⟨_, k, c⟩), by
        simp only [Set.mem_setOf_eq, mul_assoc, (isIntertwiner_of_aut (isAut_of_mem_component m)).e', mul_one, mulVec_mulVec]
        exact ⟨by simpa [Q.1.eq, show (D.twistedKillingForm y)ᵀ = _ from Q.1.eq] using s.1.eq, s.posSemidef.dotProduct_mulVec_nonneg⟩, rfl⟩
      exact (hCover k).imp (z A) (z B)) (ne A hNonemptyA) (ne B hNonemptyB)
  have z : ∀ k g, k ∈ {g ∈ FrameworkConditions D | g *ᵥ y = y} → (k * g)ᵀ * D.twistedKillingForm y = D.twistedKillingForm y * (k * g) →
      D.twistedKillingForm y * (k * g * (k * g)) = gᵀ * D.twistedKillingForm y * g := fun k g a e => by
    rw [← mul_assoc, ← e, transpose_mul, mul_assoc gᵀ, mul_assoc gᵀ, ← mul_assoc _ k, o k a, mul_assoc]
  have e := ((isUnit_iff_isUnit_det _).2 (isAut_of_mem_component m).1.1).mul_right_cancel (eq_of_sq_eq_posSemidef Q p.1 p'.1 p.2 p'.2
    (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel ((z _ _ k.2.1 p.1).trans (z _ _ k'.2.1 p'.1).symm)))
  exact ⟨k, k.2.1, k.2.2, (show k.1 = k'.1 from e) ▸ k'.2.2⟩
open scoped Matrix.Norms.Operator in
lemma conj_near_involution (a : hasFamilySizeWithAdvice D t) (tt : t * t = 1) {O : Set (SquareMatrix D.n ℝ)} (hO : O ∈ 𝓝 1) :
    ∀ᶠ l in 𝓝 t, isAutomorphismMatrix D l → l * l = 1 → ∃ u ∈ FrameworkConditions D ∩ O, l * u = u * t := by
  obtain ⟨c, s, hs⟩ := exp_continuousAt_zero_and_local_inverse (𝔸 := SquareMatrix D.n ℝ)
  have t0 : ∀ f : Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ, Tendsto (fun x => ad D.L ℝ (f x)) (𝓝 0) (𝓝 0) := fun f =>
    tendsto_ad_zero.comp (f.continuous_of_finiteDimensional.tendsto' _ _ f.map_zero)
  have hExpConj : ∀ x, exp (ad D.L ℝ (t *ᵥ x)) = t * exp (ad D.L ℝ x) * t := fun x => by
    rw [(isIntertwiner_of_aut a).ad, Matrix.exp_conj _ _ ((isUnit_iff_isUnit_det t).2 a.1.1), inv_eq_right_inv tt]
  filter_upwards [((continuous_id.matrix_mul continuous_const).tendsto' t 1 tt).eventually (controlled_approx_of_same_point (((t0 t.mulVecLin).eventually hs).and
    (((t0 (-LinearMap.id)).eventually hs).and ((c.tendsto.comp (t0 ((2⁻¹ : ℝ) • LinearMap.id))).eventually
      (NormedSpace.exp_zero (𝔸 := SquareMatrix D.n ℝ) ▸ hO :)))))] with l k b hInvol7
  obtain ⟨x, ⟨x1, hxMemA, hxMemB⟩, e⟩ := k (N.ComplexStructureProjections.mul_mem12 b a.1)
  replace e : exp (ad D.L ℝ x) = l * t := e
  have e1 : exp (ad D.L ℝ (t *ᵥ x)) = exp (ad D.L ℝ (-x)) := by
    rw [hExpConj, ad_neg, e, mul_assoc, mul_assoc, tt, mul_one]
    exact left_inv_eq_right_inv (a := l * t) (by rw [mul_assoc, ← mul_assoc l, hInvol7, one_mul, tt]) (e ▸ exp_mul_exp_neg _)
  have e2 : t *ᵥ x = -x := ad_injective D.mem (x1.symm.trans ((congrArg s e1).trans hxMemA))
  have hHalfAux := hExpConj ((2⁻¹ : ℝ) • x)
  have hExpSq : exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) * exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = l * t := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_add, ← add_smul, ← e]; norm_num
  rw [mulVec_smul, e2, smul_neg, ad_neg] at hHalfAux
  refine ⟨_, ⟨exp_ad_mem_component ((2⁻¹ : ℝ) • x), hxMemB⟩, ?_⟩
  have hExpAd := exp_mul_exp_neg (ad D.L ℝ ((2⁻¹ : ℝ) • x))
  rw [hHalfAux] at hExpAd
  generalize exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = u at hExpSq hExpAd
  calc l * u = l * t * (t * u * t) * t := by rw [mul_assoc, mul_assoc (t * u), tt, mul_one, mul_assoc, ← mul_assoc t, tt, one_mul]
    _ = u * t := by rw [← hExpSq, mul_assoc u, hExpAd, mul_one]

theorem fourPermutations : QuadraticFieldExtensionBound := fun _ => ⟨component_isClosed2, exp_ad_mem_component, fun _ a => ⟨isAut_of_mem_component a, inv_mem_component a, fun _ => mul_mem_component a⟩,
  fun _ hO => eventually_nhdsWithin_iff.2 (controlled_approx_of_same_point hO), fun _ hy => ⟨isCompact_bounded_orbit hy, diagonal_equalizer_stable hy,
    fun _ hx => (exists_nonzero_coeff hy hx).imp fun _ h => ⟨(mem_pp_iff_anti_fixed (mem_periods_of_mem_domain hy)).2 h.1, h.2⟩, fun _ i _ => conj_near_involution i.1 i.2.1⟩⟩

end PureShimura2.SubdataAndModularForms.A
