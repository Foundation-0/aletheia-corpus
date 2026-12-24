/- Reading edition
Shows the Killing-type pairing is nondegenerate, relates complexified actions to real
matrices, and propagates the existence of derivative solutions along connected components
and congruence subgroup translates.
-/

import P.SpecialPoints.P.ProportionalityAndTransportedDerivatives

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial
open PureShimura2 PureShimura2.Datum2 PureShimura2.scaleFactor5 PureShimura2.scaleFactor5.ChartVectorFieldCalculus Matrix Complex Filter Topology
open Siegel2 (NonzeroScalarProportional)
open EntrywiseAnalyticAt (domainActionMatrix hasFamilySizeWithAdvice)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)

section
variable {D : Datum2} {K : LocalAlgebraicChart D} (H : PointCountHypotheses) {k w r M : ℕ} {θ θ' θ₂ : Vec2 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : Vec2 D.n ℝ → Vec2 D.n ℝ} {J J₂ f f' : ComplexFunction2 D}
  {x y : Vec2 D.n ℝ} {z z' : ℂ × Vec2 D.n ℂ} {ξ : Vec2 D.n ℂ} {d d₂ : HasBoundedDuplicationModel D} {g e : SquareMatrix D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : IntGL D.n}
variable (K k θ θ' ψ J x z ξ) in
def polyQbar : Prop := ∀ i, iteratedPderiv4 K k (θ' · i) z =ᶠ[𝓝[D.X] x] slashAction k ψ J (iteratedPderiv4 K k (θ · i) (0, ξ))
variable (K k θ x ξ σ) in
def SubmoduleModel : Prop := ∃ (d : HasBoundedDuplicationModel D) (θ' : _) (ψ : _) (J : _) (z : _), d.σ = σ ∧ K.IsComponentwiseRelated d k θ θ' ∧ paddedTensor K k θ θ' ψ J d.y' ∧ ψ d.y' = x ∧ polyQbar K k θ θ' ψ J d.y' z ξ
section
variable {R : Type} [Field R] [CharZero R]
theorem rep (l : Vec2 D.n R →ₗ[R] R) : ∃ w, ∀ a, l a = w ⬝ᵥ killingMatrix2 D.L R *ᵥ a := by
  obtain ⟨w, h⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (L.killing_det_ne_zero (R := R) D.mem).isUnit) fun i => l (Pi.single i 1)
  exact ⟨w, fun a => by rw [dotProduct_mulVec, show w ᵥ* _ = _ from h, right_independent_of_basis_change a, map_sum, ← right_independent_of_basis_change a]; simp [dotProduct, mul_comm]⟩
theorem auxNode {w : Vec2 D.n R} (h : ∀ a, w ⬝ᵥ killingMatrix2 D.L R *ᵥ a = 0) : w = 0 :=
  eq_zero_of_vecMul_eq_zero (L.killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun a => (dotProduct_mulVec _ _ _).symm.trans (h a))
theorem exists_pth_power_decomp (l : Vec2 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : Vec2 D.n R) : l x = 0 := by
  obtain ⟨w, e⟩ := rep l
  rw [e, L.killing_eq_trace_ad_mul, show ad D.L R w = 0 from mulVec_injective (funext fun u => by
    rw [L.ad_mul_vec_antisymm, auxNode (w := ad D.L R u *ᵥ w) fun v => by rw [L.killing_ad_mulVec_left, ← e, h, neg_zero], neg_zero, zero_mulVec]), zero_mul, trace_zero]
end
theorem mulVec_mem_of_exp {V : Submodule ℝ (Vec2 r ℝ)} {A : SquareMatrix r ℝ} {x : Vec2 r ℝ} (h : ∀ t : ℝ, NormedSpace.exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l m => (SpanProjection.hxBound3 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((Submodule.mem_dualAnnihilator l).1 m _ (h t)))))
theorem genericFiberMap (A B : SquareMatrix r ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem domainActionMatrix_eq_map_real (γ : IntGL D.n) : domainActionMatrix D γ = (L.hgZero2 ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem adjoin_eq_ev {A B : SquareMatrix D.n ℂ} (h : Aᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * B) (u v : Vec2 D.n ℂ) :
    (A *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ v = u ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ B *ᵥ v := by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h, mulVec_mulVec]
theorem hIdem4 (hEmbedding6 : IsCompactFactorProjection D e) (v : Vec2 D.n ℂ) : e.map ofReal *ᵥ (v - e.map ofReal *ᵥ v) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, ← genericFiberMap, SpanProjection.exists_lattice_matrix_factorization hEmbedding6, sub_self]
theorem vector_field_vanishes_of_kernel (hEmbedding6 : IsCompactFactorProjection D e) (h : e.map ofReal *ᵥ ξ = 0) (p) : K.V (0, ξ) p = 0 := by
  have c := SpanProjection.squareSlot_map_ofReal hEmbedding6
  have b : e.map ofReal *ᵥ D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = 0 := by
    rw [mulVec_mulVec, show _ * D.e2 _ = D.e2 _ * _ from (((Commute.one_left _).add_left (c _)).add_left
      ((Commute.pow_left (c _) 2).smul_left _)).symm, ← mulVec_mulVec, h, mulVec_zero]
  rw [V_apply]
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = u at b ⊢
  rw [ground_dominates_ack_iterates K (by rw [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.holoProj_mulVec_eq, show D.complexAdjoint D.y₀ *ᵥ u = 0 by rw [Datum2.complexAdjoint, ← SpanProjection.projection_complex_fixes_point hEmbedding6 base_point_mem_domain, c.ad, ← c, ← mulVec_mulVec, b, mulVec_zero]]; simp),
    show tau2 D u = (D.bracket2 D.y₀ * ad D.L ℂ u).trace from rfl, ← SpanProjection.projection_mul_pointMatrix_eq hEmbedding6 base_point_mem_domain, mul_assoc, trace_mul_comm, mul_assoc, c, ← c.ad, b, L.ad_zero]
  simp
include H
theorem mem_of_invariant (hEmbedding6 : IsCompactFactorProjection D e) (hy : y ∈ D.X) {W : Submodule ℂ (Vec2 D.n ℂ)} (a : ∀ γ ∈ D.level2 3, ∀ v ∈ W, domainActionMatrix D γ *ᵥ v ∈ W)
    (b : ∀ v, D.pm y *ᵥ v ∈ W) (c : ∀ v, e.map ofReal *ᵥ v = 0 → v ∈ W) (v : Vec2 D.n ℂ) : v ∈ W := by
  obtain ⟨U, -, u, u'⟩ := H.rowSchedule D 3 three_pos dvd_rfl
  let S : Submodule ℝ (SquareMatrix D.n ℝ) :=
    { carrier := {A | ∀ v ∈ W, A.map ofReal *ᵥ v ∈ W}
      add_mem' := fun p q v m => by rw [Matrix.map_add _ ofReal_add, add_mulVec]; exact add_mem (p v m) (q v m)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun t A p v m => by
        rw [show (t • A).map ofReal = (t : ℂ) • A.map ofReal from Matrix.ext fun _ _ => ofReal_mul _ _, smul_mulVec]; exact W.smul_mem _ (p v m) }
  have s1 : project2 U ≤ S.comap (L.adLinear D.L ℝ) := Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => by
    refine (congrArg (· ∈ S) (L.ad_rat_cast_real x)).mpr (Submodule.span_induction (p := fun A _ => realMatrix A ∈ S) ?_ ?_ (fun A B _ _ p q => ?_)
      (fun t A _ p => ?_) (u' x m))
    · rintro _ ⟨γ, o, rfl⟩ v m
      rw [show (realMatrix (castMap2 γ - 1)).map ofReal = domainActionMatrix D γ - 1 from Matrix.ext fun i j => by by_cases i = j <;> simp [realMatrix, castMap2, domainActionMatrix, *], sub_mulVec, one_mulVec]
      exact sub_mem (a γ o v m) m
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_zero)).mpr S.zero_mem
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_add _ _)).mpr (S.add_mem p q)
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_mul _ _)).mpr (S.smul_mem (t : ℝ) p))
  have s2 : ∀ Z, Z ∈ S.comap (L.adLinear D.L ℝ) := fun Z => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m =>
    exists_pth_power_decomp l (fun Z v => (Submodule.mem_dualAnnihilator l).1 m _ (by
      rw [← add_sub_cancel (e *ᵥ v) v, mulVec_add]
      refine add_mem (s1 ((Submodule.span_le (p := (project2 U).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y m => mulVec_mem_of_exp (V := project2 U) fun t => ?_) (hEmbedding6.2 v).1))
        fun w _ => c _ ?_
      · rw [← L.ad_smul, ← sub_sub_sub_cancel_right _ _ D.y₀]
        exact sub_mem (u.ge (L.exp_ad_mem_hermitianDomain _ m)).2 (u.ge m).2
      · erw [← L.ad_complexify, mulVec_mulVec, ← (SpanProjection.squareSlot_map_ofReal hEmbedding6).ad, ← L.complexify_mulVec2, SpanProjection.val hEmbedding6 (zero_mem _) (by rw [sub_zero]; exact SpanProjection.ConsistentWithZero.monoElt (hEmbedding6.2 v).2 Z)]
        rw [L.ad_complexify, L.ad_zero]; simp)) Z
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m => ?_
  obtain ⟨w, h⟩ := rep l
  have t : ∀ a ∈ W, w ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ a = 0 := fun a o => (h a).symm.trans ((Submodule.mem_dualAnnihilator l).1 m a o)
  have := SpanProjection.defectIdeal hEmbedding6 hy I_ne_zero (W := {w | ∀ a ∈ W, w ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ a = 0}) (fun Z w p a o => by
    rw [L.killing_ad_mulVec_left, p _ (L.ad_complexify (L := D.L) Z ▸ s2 Z a o), neg_zero]) (fun w p => by
      have := auxNode fun a => (adjoin_eq_ev (transpose_proj_killing y) w a).trans (p _ (b a))
      simpa [Datum2.bracket2, neg_mulVec, smul_mulVec, add_mulVec, sq, Datum2.complexAdjoint, ← neg_add, ← smul_add] using this) w t
  rw [h, ← add_sub_cancel (e.map ofReal *ᵥ v) v, mulVec_add, dotProduct_add, t _ (c _ (hIdem4 hEmbedding6 v)), ← adjoin_eq_ev (SpanProjection.squareSlot_map_ofReal hEmbedding6).killingMatrix2, this]
  simp
variable (B : ExpansionTermIndex 3 k θ)
include B
theorem theta_coord_holomorphic (hx : x ∈ D.X) (i : Fin r) : isChartAnalyticAt D (θ · i) x := holomorphic H (B.2.2.1 i).1 hx
theorem exists_polyQbar_of_conjugate (j : K.IsComponentwiseRelated d k θ θ') (l : paddedTensor K k θ θ' ψ J d.y') (j₂ : K.IsComponentwiseRelated d₂ k θ θ₂) (l₂ : paddedTensor K k θ θ₂ ψ₂ J₂ d₂.y') (s : d₂.σ = d.σ)
    (m : γ ∈ D.level2 3) (e : ψ₂ d₂.y' = act2 γ (ψ d.y')) (p : polyQbar K k θ θ₂ ψ₂ J₂ d₂.y' z (domainActionMatrix D γ *ᵥ ξ)) : ∃ z', polyQbar K k θ θ' ψ J d.y' z' ξ := by
  obtain ⟨_, b, -⟩ := B.1
  have hKSpec := scaleFactor5.K.realAut_of_intAut H.cn m
  have fγ : ∀ u ∈ D.X, D.idx5 (domainActionMatrix D γ) u ^ k ≠ 0 ∧ θ (act2 γ u) = D.idx5 (domainActionMatrix D γ) u ^ k • θ u := fun u o =>
    ⟨pow_ne_zero _ (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one H.cn (isAut_of_mem_congruence m) o).1, funext fun i => (B.2.2.1 i).2 γ m u o⟩
  obtain ⟨β, o, e'⟩ := (b.sep _ d.ok.1 _ d₂.ok.1).1 (proportional_of_ring_auto d.σ (trans7 (symm11 (trans7 l.admissible_of_choice (ModularDescentOfCorrespondences.proportional_theta_at_correspondence H.hBlockEnd j)))
    (trans7 ⟨_, fγ _ l.mem_hom_iff_intertwines⟩ (trans7 (e ▸ l₂.admissible_of_choice) (s ▸ ModularDescentOfCorrespondences.proportional_theta_at_correspondence H.hBlockEnd j₂)))))
  obtain ⟨a, a1, a2, a3, -, -, haSpec⟩ := (H.hBlockEnd D K d).2.2.2.2.2.2.1
  obtain ⟨n, n1, hnEq, hnDeg, hnPeriod⟩ := ModularDescentOfCorrespondences.sigma_equivariant (K := K) H.hcLe2 H.hBlockEnd d o d.ok.1
  obtain ⟨u, u1, huEq, huMonodromy, -, -, -, u4⟩ := (H.hBlockEnd D K a).2.2.2.2.2.2.2.1 n (hnEq.trans a3.symm)
  obtain ⟨v, v1, v2, v3, -, -, -, hvSpec⟩ := (H.hBlockEnd D K u).2.2.2.2.2.2.2.1 d₂ (e'.trans (huMonodromy.trans hnDeg).symm)
  have j₃ : K.IsComponentwiseRelated v k θ' θ₂ := fun i => hvSpec _ _ _ _ (u4 _ _ _ _ ((haSpec _ _ _).1 (j i)) (ModularDescentOfCorrespondences.jetCorrespondence_congr H.hBlockEnd (hnPeriod k _ (theta_coord_holomorphic H B (e' ▸ d₂.ok.1) i))
    (fun _ => ModularDescentOfCorrespondences.slash_eq_of_congruence H.cn (B.2.2.1 i) o) fun _ _ => rfl)) (j₂ i)
  obtain ⟨t, q⟩ := (H.hBlockEnd D K v).2.2.2.2.2.2.2.2.1 (by rw [v1, u1, a1, n1, s]; exact RingEquiv.ext d.σ.apply_symm_apply)
  obtain ⟨z', rfl⟩ := (H.hBlockEnd D K v).2.1.2 z
  rw [v2, huEq, a2, v3] at t q
  have T : Tendsto (modularAction D v.h) (𝓝[D.X] d.y') (𝓝[D.X] d₂.y') := fun O o =>
    ((H.hcLe2 D K _ v.ok.2.2.1 _ l.m _ t).2.1 O o).curry.self_of_nhds.mono fun _ c => (c v.ok.2.2.1).2
  obtain ⟨O, weight_one, hImageEq20⟩ := (H.hOrderAux D K 3 k r θ three_pos dvd_rfl B _ l₂.mem_hom_iff_intertwines).2.1
  refine ⟨z', fun i => ?_⟩
  filter_upwards [l.controlled_approx_of_same_point H, T.eventually l₂.e, T.eventually (p i), eventually_all.2 fun i => ((q _ _ _).1 (j₃ i)).2,
    ((q _ _ _).1 (jet_relation_mapped H (j₃ i))).2, T (l₂.tendsto_nhdsWithin2 H weight_one), l.tendsto_nhdsWithin2 H (tendsto_matrix_action_within hKSpec l.mem_hom_iff_intertwines (e ▸ weight_one :))] with y theta_mem_projective_cone y2 hDimSplit hNonvanish12 hFinal28 hEventually37 hEventuallyNext
  have c : θ' y = (K.lam v ^ k * J₂ (modularAction D v.h y) ^ k / D.idx5 v.h y ^ k) • θ (ψ₂ (modularAction D v.h y)) := funext fun i => (hNonvanish12 i).trans (by
    simp only [weightedPullback, Pi.smul_apply, smul_eq_mul, y2.2]; ring)
  have n := b.model.ne _ theta_mem_projective_cone.mem_hom_iff_intertwines
  have h := (theta_mem_projective_cone.e.self_of_nhdsWithin theta_mem_projective_cone.m).2
  have r : ψ₂ (modularAction D v.h y) = act2 γ (ψ y) :=
    hImageEq20 _ hEventually37 _ hEventuallyNext (trans7 (proportional_of_eq_smul (h ▸ smul_ne_zero (pow_ne_zero k theta_mem_projective_cone.n) n) c) (trans7 (symm11 theta_mem_projective_cone.admissible_of_choice) ⟨_, fγ _ theta_mem_projective_cone.mem_hom_iff_intertwines⟩))
  rw [r, (fγ _ theta_mem_projective_cone.mem_hom_iff_intertwines).2, h, smul_smul] at c
  have w := ((mapped_derivative_congr (K := K) (k := k) (z := (0, ξ)) (eventually_mem_nhdsWithin.mono fun _ m' => (congrFun (scaleFactor5.K.intSlash_eq_realSlash_cast γ) _).symm.trans
    (ModularDescentOfCorrespondences.slash_eq_of_congruence H.cn (B.2.2.1 i) m m'))).self_of_nhdsWithin theta_mem_projective_cone.mem_hom_iff_intertwines).symm.trans (mapped_derivative_action_comm H hKSpec theta_mem_projective_cone.mem_hom_iff_intertwines (theta_coord_holomorphic H B (hKSpec.2 _ theta_mem_projective_cone.mem_hom_iff_intertwines) i))
  rw [← domainActionMatrix_eq_map_real, ← scaleFactor5.K.intSlash_eq_realSlash_cast] at w
  rw [hFinal28, slashAction, smul_left_injective ℂ n c, w]
  simp only [weightedPullback, Pi.smul_apply, smul_eq_mul, hDimSplit, slashAction, r, EntrywiseAnalyticAt.certificateBoxes]
  rw [mul_assoc, mul_div_cancel₀ _ (fγ _ theta_mem_projective_cone.mem_hom_iff_intertwines).1]
  ring
theorem SubmoduleModel.exists_polyQbar (p : SubmoduleModel K k θ (ψ d.y') ξ d.σ) (j : K.IsComponentwiseRelated d k θ θ') (l : paddedTensor K k θ θ' ψ J d.y') : ∃ z, polyQbar K k θ θ' ψ J d.y' z ξ :=
  let ⟨_, _, _, _, _, a, b, c, e, q⟩ := p
  exists_polyQbar_of_conjugate H B j l b c a (one_mem _) (e.trans (EntrywiseAnalyticAt.P.arithmeticAction_one_apply _).symm) (by rwa [show domainActionMatrix D 1 = 1 from L.cast_integral_matrix_one, one_mulVec])
variable (S : PreservesProjectiveImage d.σ θ)
include S
theorem exists_rat_retraction (hx : x ∈ D.X) : ∃ (c : HasBoundedDuplicationModel D) (θ' : _) (ψ : _) (J : _), c.σ = d.σ ∧ K.IsComponentwiseRelated c k θ θ' ∧ paddedTensor K k θ θ' ψ J c.y' ∧ ψ c.y' = x := by
  obtain ⟨y, hy, p⟩ := (S x hx).2
  obtain ⟨t, t', -⟩ := ((H.ch D).1 y hy).2 _ d.ok.1
  obtain ⟨a, a1, rfl, a3, -⟩ := (H.hBlockEnd D K d).2.2.2.2.2.2.2.2.2 _ ((H.idealUnit D).1 _ (((H.idealUnit D).2.2 y hy).2.1 _ t)) y hy _ t'
  obtain ⟨c, c1, c2, -⟩ := (H.hBlockEnd D K a).2.2.2.2.2.2.2.1 d a3.symm
  replace c1 : c.σ = d.σ := by rw [c1, a1]; rfl
  rw [← c1] at p S
  obtain ⟨_, _, _, q⟩ := expansion_transfer (K := K) H B (mul_one k).symm three_pos dvd_rfl B S hx (c2 ▸ p)
  exact ⟨c, _, _, _, c1, q⟩
theorem exists_bounded_algebraic_lift (hx : x ∈ D.X) (hy : y ∈ D.X) : SubmoduleModel K k θ x ξ d.σ → SubmoduleModel K k θ y ξ d.σ := by
  refine isPreconnected_connectedComponentIn.induction₂' (fun x y => SubmoduleModel K k θ x ξ d.σ → SubmoduleModel K k θ y ξ d.σ) (fun x hx => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) hx hy
  obtain ⟨c, θ', ψ, J, s, j, l, rfl⟩ := exists_rat_retraction (K := K) H B S hx
  rw [← s] at S ⊢
  obtain ⟨⟨𝒢, -, g2, hGSpec⟩, -⟩ := H.hyPolar D K _ _ _ B
  obtain ⟨G, hGMem, hGRest⟩ := hGSpec _ c.ok.1
  choose G' hEntry10 using fun a b => (H.logDetDefect D K _ _ _ c.ok.1 ((H.pf D K _ _ _ B _ c.ok.1 _).2 _ (g2 G hGMem) a b)).1 c rfl
  have h := fun a b => (H.it D _).2.1 _ l.m (monomialProduct H (hEntry10 a b)).2.1
  have n : ∀ᶠ x in 𝓝[D.X] c.y', (of fun a b => G' a b x).det ≠ 0 := ((continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => (h a b).1)).eventually_ne fun z => hGRest ((map_eq_zero (c.σ : ℂ →+* ℂ)).1 (by
      rw [RingHom.map_det, show (c.σ : ℂ →+* ℂ).mapMatrix _ = c.s ^ (k * G.1) • of fun a b => G' a b c.y' from Matrix.ext fun a b =>
        ((H.hBlockEnd D K c).2.2.2.1 _ _ _ (hEntry10 a b)).2.2.1, det_smul]
      exact mul_eq_zero_of_right _ z))
  obtain ⟨O, o, weight_one, hImageEq20, hOSpec⟩ := exists_preconnected_relOpen_nhds_subset H l.m (((l.controlled_approx_of_same_point H).and n).and ((eventually_all.2 fun i => ((H.it D _).2.1 _ l.m (monomialProduct H (j i)).2.1).2.1).and
    (eventually_all.2 fun a => eventually_all.2 fun b => (h a b).2.1)))
  have t : ∀ x ∈ O, ∀ y ∈ O, ∀ z, polyQbar K k θ θ' ψ J x z ξ → polyQbar K k θ θ' ψ J y z ξ := fun x m y m' z p i =>
    mem_of_superset (weight_one y m').2 ((H.it D _).2.2 _ _ weight_one hImageEq20 (fun u v => ⟨mapped_derivative_holomorphic H (weight_one u v).1 ((o v).2.1 i),
      (o v).1.1.holomorphic (mapped_derivative_holomorphic H (o v).1.1.mem_hom_iff_intertwines (theta_coord_holomorphic H B (o v).1.1.mem_hom_iff_intertwines i))⟩) x m (p i))
  filter_upwards [l.exists_finite_valuation_conditions (l.inj (theta_coord_holomorphic H B hx) ((nondegenerate_one H three_pos dvd_rfl B c.ok.1).powAct H j)) (P := fun p => ∃ u ∈ O, p.2 = K.cd (ψ u))
    (((tendsto_point l.m 1).eventually (weight_one _ hOSpec).2).mono fun p m => ⟨_, m, rfl⟩), self_mem_nhdsWithin] with x ⟨u, m, e⟩ hx
  obtain rfl : x = ψ u := (K.bij.2 x hx).2.1.symm.trans ((congrArg K.pt e).trans (K.bij.2 _ (o m).1.1.mem_hom_iff_intertwines).2.1)
  obtain ⟨y, hy, p⟩ := (S _ hx).2
  obtain ⟨a, a1, -, rfl, a2, -⟩ := (H.sp D K _ _ _ B c _ _ _ (fun x => of fun a b => G' a b x) _ (g2 G hGMem) j hEntry10 weight_one hImageEq20 hOSpec
    (fun x v => (o v).2) u m).2 y hy (o m).1.2 (symm11 (trans7 p (o m).1.1.admissible_of_choice))
  exact ⟨fun q => (q.exists_polyQbar H B j l).elim fun z q => ⟨a, _, _, _, z, a1, a2, (o m).1.1, rfl, t _ hOSpec _ m z q⟩,
    fun q => (SubmoduleModel.exists_polyQbar H B (a1 ▸ q) a2 (o m).1.1).elim fun z q => ⟨c, _, _, _, z, rfl, j, l, rfl, t _ m _ hOSpec z q⟩⟩
theorem all (hEmbedding6 : IsCompactFactorProjection D e) (hy : y ∈ D.X) (hx : x ∈ D.X) (h : ∀ v, SubmoduleModel K k θ x (D.pm y *ᵥ v) d.σ) (j : K.IsComponentwiseRelated d k θ θ')
    (l : paddedTensor K k θ θ' ψ J d.y') (ξ : Vec2 D.n ℂ) : ∃ z, polyQbar K k θ θ' ψ J d.y' z ξ := by
  have z0 : ∀ ξ, e.map ofReal *ᵥ ξ = 0 → ∃ z, polyQbar K k θ θ' ψ J d.y' z ξ := fun ξ u => ⟨(0, ξ), fun i => .of_forall fun y => by
    simp only [slashAction, iteratedPderiv4, coordWeight, vector_field_vanishes_of_kernel hEmbedding6 u, map_zero, mul_zero]⟩
  refine mem_of_invariant H hEmbedding6 hy (W := .ofLinearComb {ξ | ∃ z, polyQbar K k θ θ' ψ J d.y' z ξ} ⟨0, z0 0 (mulVec_zero _)⟩ ?_) (fun γ m v ⟨z, p⟩ => ?_)
    (fun v => (exists_bounded_algebraic_lift H B S hx l.mem_hom_iff_intertwines (h v)).exists_polyQbar H B j l) z0 ξ
  · rintro u ⟨z, p⟩ v ⟨z', q⟩ a b
    have := fun f z z' y => (mapped_derivative_affine (K := K) (k := k) (f := f) (z := z) (z' := b • z' + 0) (y := y) H a).trans (congrArg _ (mapped_derivative_affine H b))
    refine ⟨a • z + (b • z' + 0), fun i => ((p i).and (q i)).mono fun y m => ?_⟩
    rw [this, slashAction, show ((0, a • u + b • v) : ℂ × _) = a • (0, u) + (b • (0, v) + 0) by simp, this, m.1, m.2]
    simp only [slashAction, iteratedPderiv4, coordWeight, show ∀ p, K.V 0 p = 0 from vector_field_vanishes_of_kernel hEmbedding6 (mulVec_zero _), map_zero]
    ring
  · obtain ⟨_, _, _, _, _, a, b, c, e, q⟩ := exists_bounded_algebraic_lift H B S l.mem_hom_iff_intertwines (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms (isAut_of_mem_congruence (inv_mem m)) l.mem_hom_iff_intertwines) ⟨d, _, _, _, z, rfl, j, l, rfl, p⟩
    exact exists_polyQbar_of_conjugate H B j l b c a (inv_mem m) e (by rwa [mulVec_mulVec, show domainActionMatrix D _ * domainActionMatrix D _ = 1 from (L.cast_integral_matrix_inv_products γ).2, one_mulVec])
end

end PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial
