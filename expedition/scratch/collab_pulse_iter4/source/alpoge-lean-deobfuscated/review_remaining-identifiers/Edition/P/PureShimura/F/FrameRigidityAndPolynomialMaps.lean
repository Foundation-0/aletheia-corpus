/- Reading edition
Shows nilpotent exponentials act on frames, frames determine their base point up to Lie
automorphisms, defines polynomial maps closed under algebra operations, and proves group
translates remain controlled near zero.
-/

import P.PureShimura.F.FrameSectionsAndLiftedAutomorphisms
import P.PureShimura.S.SlashActionAndCosetFiniteness
import P.PureShimura.K.KillingFormGradingEigenvalueBounds
import P.PureShimura.L.LocalIntegralityAndWittActions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix Complex PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.L Filter Topology
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
variable {D : Datum2} {s : TaggedSlotIndex} {E E' : Frame2 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : SquareMatrix s.s.N ℂ} {x y : Vec2 D.n ℝ}
  {Z : Vec2 s.s.N ℂ} {Λ : FiniteGrowthAlgebra.AuxVar2 s.l}

theorem adExp_eq_pairedWordEquiv (Z : Vec2 s.s.N ℂ) : ex s.H Z = quadraticExp (ad s.H.L ℂ Z) := by rw [ex, Ring.inverse_eq_inv', quadraticExp]
theorem exp_homogeneous_and_mul_neg_eq_one (h : ad s.H.L ℂ Z ^ 3 = 0) : harm s.H.L (ex s.H Z) ∧ ex s.H Z * ex s.H (-Z) = 1 := by
  rw [adExp_eq_pairedWordEquiv, adExp_eq_pairedWordEquiv, ad_neg]; exact ⟨isAut_exp_of_ad_cube_zero h, truncExp_mul_truncExp_neg h⟩
theorem ad_cube_eq_zero_of_activeKeys (h : ActiveKeysBounded s.H s.μ Λ Z) : ad s.H.L ℂ Z ^ 3 = 0 := (pow_three _).trans ((hRelation3 s).degree_blockSum_ge h h h)
theorem scheme_bound_of_valuation_and_height (h : ad s.H.L ℂ Z ^ 3 = 0) (z : ℂ) : ad s.H.L ℂ (z • Z) ^ 3 = 0 := by rw [ad_smul, smul_pow, h, smul_zero]
theorem activeKeys_smul (h : ActiveKeysBounded s.H s.μ Λ Z) (z : ℂ) : ActiveKeysBounded s.H s.μ Λ (z • Z) := fun i e => h i (right_ne_zero_of_mul e)
theorem activeKeys_top (h : ActiveKeysBounded s.H s.μ Λ Z) : ActiveKeysBounded s.H s.μ ⊤ Z := fun i e => ⟨(h i e).1, trivial⟩
theorem exp_zero2 : ex s.H (0 : Vec2 s.s.N ℂ) = 1 := by simp [ex, ad_zero]
theorem productCoeff_exp_neg_mul_iff : productCoeff s (ex s.H (-Z) * E) 0 x ↔ productCoeff s E Z x := by rw [productCoeff, neg_zero, exp_zero2, Matrix.one_mul, productCoeff]
theorem productCoeff_zero_iff2 : productCoeff s E 0 y ↔ y ∈ D.X ∧ (∃ S, coefficientSpace E S) ∧ Upper s.H.L (scaledGradingVec s) (scaledGradingVec s - E *ᵥ permutationTags y) := by
  rw [productCoeff, neg_zero, exp_zero2, Matrix.one_mul]; exact and_congr_right frame_iff_exists_section
theorem frame_point_unique2 (a : productCoeff s E Z x) (b : productCoeff s E Z y) : x = y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := productCoeff_zero_iff2.1 (productCoeff_exp_neg_mul_iff.2 a)
  obtain ⟨k, -, v⟩ := productCoeff_zero_iff2.1 (productCoeff_exp_neg_mul_iff.2 b)
  have := congrArg (S *ᵥ ·) ((v.target_matches projector_scaling_spec.1 (h.finalCost k) _).1 (v.sub2 u))
  simp only [← (h.section_intertwines_projections _ _).1, sub_sub_sub_cancel_left] at this
  rw [mulVec_sub S, h.isFormula_set_eq m, h.isFormula_set_eq k, show permutationTags x - permutationTags y = permutationTags (x - y) from funext fun _ => (ofReal_sub _ _).symm] at this
  exact sub_eq_zero.1 (eq_zero_of_real_neg_eigen (Upper.wt (tripotent_of_mem_period (connectedComponentIn_subset _ _ k)) this))
theorem frame_mul_automorphism (p : productCoeff s E 0 y) (a : Lie.isAutomorphismMatrix s.H.L q) (f : isWeightTriangular s.H s.μ q) : productCoeff s (q * E) 0 y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := productCoeff_zero_iff2.1 p
  obtain ⟨q', e⟩ := a.1.exists_right_inv
  have k := (weightTriangular_iff_upper a.2 e).1 f
  refine productCoeff_zero_iff2.2 ⟨m, ⟨_, h.isAut_unipotent_real a.2 e⟩, ?_⟩
  simpa only [mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] using
    k.add ((k.target_matches projector_scaling_spec.1 (harm.finalCost a.2 e projector_scaling_spec.1) _).2 (harm.up a.2 e u))
theorem exists_automorphism_of_frames (p : productCoeff s E 0 y) (p' : productCoeff s E' 0 y) : ∃ q, Lie.isAutomorphismMatrix s.H.L q ∧ isWeightTriangular s.H s.μ q ∧ E' = q * E := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := productCoeff_zero_iff2.1 p
  obtain ⟨-, ⟨S', h'⟩, u'⟩ := productCoeff_zero_iff2.1 p'
  have k : ∀ v, E' *ᵥ S *ᵥ E *ᵥ v = E' *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, h'.ker, ← h.ker, mulVec_sub, h.e_mul_s_mul, sub_self]
  have e : E' * S * (E * S') = 1 := ext_iff_mulVec.2 fun z => by simp only [← mulVec_mulVec, k, h'.e_mul_s_mul, one_mulVec]
  have a : harm s.H.L (E' * S) := fun z => ext_iff_mulVec.2 fun v => by simp only [← mulVec_mulVec, ← h'.ad_intertwine3, h.as, h.e_mul_s_mul]
  have w := a.up e u
  rw [mulVec_sub, ← mulVec_mulVec (E *ᵥ _), k] at w
  exact ⟨_, ⟨IsUnit.of_mul_eq_one _ e, a⟩, (weightTriangular_iff_upper a e).2 (by
    simpa only [sub_sub_sub_cancel_right] using u'.sub2 ((u'.target_matches projector_scaling_spec.1 (h'.finalCost m) _).2
      ((w.target_matches (a.finalCost e projector_scaling_spec.1) (h'.finalCost m) _).1 w))), ext_iff_mulVec.2 fun v =>
        (k v).symm.trans ((mulVec_mulVec _ _ _).trans (mulVec_mulVec _ _ _))⟩
theorem homogeneous_criterion_and_translate {d α} (h : IsBoundedIsogeny D D d α) : harm D.L (ratMatrixToComplex α) ∧ ∀ y, permutationTags (translateWitt α y) = ratMatrixToComplex α *ᵥ permutationTags y := by
  rw [← show (realMatrix α).map ofReal = ratMatrixToComplex α from Matrix.ext fun i j => ofReal_ratCast _]
  exact ⟨(LinearGroup.Ab.automorphism_map_of_real ⟨isUnit_det_of_right_inverse (B := realMatrix α⁻¹) (by rw [← ratMatrixToReal_mul, admissible_mul_inv h, realMatrix_one]), realMatrix_mul_ad_eq_ad_mul h.2.1⟩).2,
    complexify_mulVec2 _⟩
theorem frame_isogeny_translate {d α} (p : productCoeff s E 0 y) (k : IsBoundedIsogeny D D d α) (e : E' * ratMatrixToComplex α = E) : productCoeff s E' 0 (translateWitt α y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := productCoeff_zero_iff2.1 p
  obtain ⟨a, b⟩ := homogeneous_criterion_and_translate k
  have i : ratMatrixToComplex α * ratMatrixToComplex α⁻¹ = 1 := by rw [← K.rat_cast_int_matrix_mulVec, admissible_mul_inv k, K.rat_cast_single_one]
  have o : Function.Surjective (ratMatrixToComplex α).mulVec := fun v => ⟨ratMatrixToComplex α⁻¹ *ᵥ v, by rw [mulVec_mulVec, i, one_mulVec]⟩
  have g : ∀ v, E' *ᵥ ratMatrixToComplex α *ᵥ v = E *ᵥ v := fun v => by rw [mulVec_mulVec, e]
  refine productCoeff_zero_iff2.2 ⟨k.2.1.2 y m, ⟨ratMatrixToComplex α * S, fun z => by rw [← mulVec_mulVec, g, h.e_mul_s_mul], o.forall₂.2 fun c v => by
    rw [← a.monoElt, g, g, g, h.ad_intertwine3], o.forall.2 fun c z => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← a.monoElt, g, h.as],
    o.forall.2 fun v => ?_⟩, by rwa [b, g]⟩
  have t : ∀ x, D.complexAdjoint (translateWitt α x) *ᵥ ratMatrixToComplex α *ᵥ v = 0 ↔ D.complexAdjoint x *ᵥ v = 0 := fun x => by
    rw [Datum2.complexAdjoint, b, ← a.monoElt]
    exact map_eq_zero_iff (ratMatrixToComplex α).mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ i))
  rw [g, h.ker]
  exact ⟨fun c x n => by
    rw [← rational_action_one x, ← admissible_mul_inv k, rational_action_mul, t]; exact c _ ((admissible_inv k).2.1.2 x n), fun c x n => (t x).1 (c _ (k.2.1.2 x n))⟩

theorem frameRigidity_of_inputs (relfinrank_bounds_of_orbit_card : N.AdaptedValuationEstimates) (chartBound_scale : FunctionalTranscendence.PeriodCoordinateTopology) : FrameRigidityStatement := fun D s E y p => by
  refine ⟨fun x a => frame_point_unique2 a p, fun q => frame_mul_automorphism p, fun E' => exists_automorphism_of_frames p, fun d α E' => frame_isogeny_translate p, fun Z h3 => ?_⟩
  obtain ⟨m, ⟨S, h⟩, u⟩ := productCoeff_zero_iff2.1 p
  obtain ⟨Φ, f1, -, f2⟩ := relfinrank_bounds_of_orbit_card D _ (mem_connectedComponentIn D.mem) y m
  have hAnalytic2 : AnalyticAt ℂ (fun (z : ℂ) i j => lift E S (ex s.H (z • Z)) i j) 0 := analyticAt_pi_iff.2 fun i =>
    analyticAt_pi_iff.2 fun j => by
      simp only [lift, ex, ad_smul, smul_pow, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
  have hLiftZero : lift E S (ex s.H ((0 : ℂ) • Z)) = 1 := by rw [zero_smul, exp_zero2, lift_one]
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ x, productCoeff s E (z • Z) x ∧ D.co D.y₀ x = Φ (lift E S (ex s.H (z • Z))) :=
    (hAnalytic2.continuousAt.tendsto.eventually ((congrArg 𝓝 hLiftZero).le (f2 _ univ_mem))).mono fun z k => by
      obtain ⟨a, e⟩ := exp_homogeneous_and_mul_neg_eq_one (scheme_bound_of_valuation_and_height h3 z)
      obtain ⟨x, -, b, c⟩ := k ⟨isUnit_det_of_right_inverse (h.lift_mul4.trans (by rw [e, lift_one])), h.lift_isAutomorphism a⟩
      exact ⟨x, (h.frame_iff_lift_rel u m a e).2 b, c⟩
  refine ⟨ev.choice.imp fun w k => ⟨h3, k.mono fun z => And.left⟩, fun w k => ?_⟩
  have a : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 := (f1.comp_of_eq hAnalytic2 hLiftZero).congr ((ev.and k.2).mono
    fun z ⟨⟨x, b, c⟩, d⟩ => (frame_point_unique2 b d ▸ c :).symm)
  obtain ⟨c, -⟩ := chartBound_scale D
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, l (D.co D.y₀ x) = c.cd x := fun x n =>
    (congrArg l (c.bij.2 x n).2.2.symm).trans (LinearMap.congr_fun hl _)
  obtain rfl : w 0 = y := frame_point_unique2 (zero_smul ℂ Z ▸ k.2.self_of_nhds) p
  have b : AnalyticAt ℝ w 0 := ((c.hAnalytic2.1 _ (c.bij.2 _ m).1).comp_of_eq
    (((LinearMap.toContinuousLinearMap l).analyticAt _).comp a).restrictScalars (e _ m)).congr
      (k.2.mono fun z n => (congrArg c.pt (e _ n.1)).trans (c.bij.2 _ n.1).2.1)
  exact ⟨a, by simpa only [sub_zero] using b.differentiableAt.isBigO_sub⟩

def Poly2 {N : ℕ} {ι : Type} (F : Vec2 N ℂ → ι → ℂ) : Prop := ∀ i, (F · i) ∈ (MvPolynomial.aeval (R := ℂ) fun j (Z : Vec2 N ℂ) => Z j).range
section
variable {N : ℕ} {ι κ : Type} {F G : Vec2 N ℂ → ι → ℂ}
theorem Poly2.ev (h : Poly2 F) (i : ι) : ∃ P, ∀ Z, MvPolynomial.eval Z P = F Z i := (h i).imp fun P e Z =>
  (MvPolynomial.comp_aeval_apply (fun j (Z : Vec2 N ℂ) => Z j) (Pi.evalAlgHom ℂ _ Z) P).symm.trans (congrFun e Z)
theorem Poly2.const (v : ι → ℂ) : Poly2 fun _ : Vec2 N ℂ => v := fun i => Subalgebra.algebraMap_mem _ (v i)
theorem Poly2.poly_id : Poly2 fun Z : Vec2 N ℂ => Z := fun i => ⟨.X i, MvPolynomial.aeval_X _ i⟩
theorem Poly2.add (h : Poly2 F) (k : Poly2 G) : Poly2 fun Z => F Z + G Z := fun i => add_mem (h i) (k i)
theorem Poly2.sub2 (h : Poly2 F) (k : Poly2 G) : Poly2 fun Z => F Z - G Z := fun i => sub_mem (h i) (k i)
theorem Poly2.smul (h : Poly2 F) (c : ℂ) : Poly2 fun Z => c • F Z := fun i => Subalgebra.smul_mem _ (h i) c
theorem Poly2.modularAction [Fintype ι] {M : Vec2 N ℂ → Matrix κ ι ℂ} (k : ∀ a, Poly2 (M · a)) (h : Poly2 F) : Poly2 fun Z => M Z *ᵥ F Z := fun a =>
  (congrArg (· ∈ _) (funext fun Z => Finset.sum_apply Z _ _)).mp (sum_mem fun i _ => mul_mem (k a i) (h i))
theorem Poly2.ratio_scalar_descends [Fintype ι] (h : Poly2 F) (M : Matrix κ ι ℂ) : Poly2 fun Z => M *ᵥ F Z := .modularAction (fun a => .const (M a)) h
theorem Poly2.ex {F G : Vec2 N ℂ → Vec2 s.s.N ℂ} (h : Poly2 F) (k : Poly2 G) : Poly2 fun Z => ex s.H (F Z) *ᵥ G Z := by
  have a : ∀ a, Poly2 fun Z => ad s.H.L ℂ (F Z) a := fun a b => (congrArg (· ∈ _) (funext fun Z => (dotProduct_comm _ _).trans
    (ad_apply_eq_sum (F Z) a b).symm)).mp (h.ratio_scalar_descends (of fun (_ : Unit) c => (s.H.L.c c a b : ℂ)) ())
  simpa only [LatticeModel.ex, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] using
    (k.add (.modularAction a k)).add ((Poly2.modularAction a (.modularAction a k)).smul _)
theorem Poly2.lift {F : Vec2 N ℂ → Vec2 s.s.N ℂ} {G : Vec2 N ℂ → Vec2 D.n ℂ} (h : Poly2 F) (k : Poly2 G) :
    Poly2 fun Z => lift E S (LatticeModel.ex s.H (F Z)) *ᵥ G Z := by
  simpa only [lift_mulVec] using ((h.ex (k.ratio_scalar_descends E)).ratio_scalar_descends S).add (k.sub2 ((k.ratio_scalar_descends E).ratio_scalar_descends S))
end
theorem proj {V : RationalSubspace D.n} (o : D.TorsionMatrixCompatibility V y) : ∃ π : SquareMatrix D.n ℝ, (∀ w, π *ᵥ w = 0 ↔ w ∈ project2 V) ∧
    ∀ t, (∀ z ∈ project2 V, ad D.L ℝ t *ᵥ z ∈ project2 V) → Commute (π.map ofReal) (ad D.L ℂ (permutationTags t)) := by
  obtain ⟨N, v, p⟩ := exists_cell_projection2 o
  have P : H.GradingEigenBounds.HasIntegralGrading D (project2 V) N _ := ⟨LinearGroup.EffectiveHeightBounds4.weight_polynomial_matrix_bound p, fun a _ m => LinearGroup.EffectiveHeightBounds4.two_pow_mono p a m, killing_nondegenerate_on_real_span o⟩
  refine ⟨(N : ℝ) • 1 - _, fun w => ?_, fun t k => (congrArg (Commute _) (ad_complexify t)).mpr
    ((((Commute.one_left _).smul_left _).sub_left (P.genericFiberMap k)).map ofRealHom.mapMatrix)⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact ⟨fun e => ((project2 V).smul_mem_iff (LinearGroup.EffectiveHeightBounds4.projection_zero_of_neg_eigenvector p).ne').1 (e ▸ P.mem w), fun m => (P.perm_apply_eq_of_fixes_torsion m).symm⟩

theorem exists_poly_translation_family (p : productCoeff s E 0 y) : ∃ g : Vec2 s.s.N ℂ → SquareMatrix D.n ℂ, (∀ (c : ℂ) F, Poly2 F → Poly2 fun Z => g (c • Z) *ᵥ F Z) ∧
    ∀ Z x, ActiveKeysBounded s.H s.μ ⊤ Z → productCoeff s E Z x → (∀ v, g Z *ᵥ g (-Z) *ᵥ v = v ∧ g (-Z) *ᵥ g Z *ᵥ v = v ∧
      (Upper D.L (permutationTags x) v ↔ Upper D.L (permutationTags y) (g (-Z) *ᵥ v))) ∧ Upper D.L (permutationTags x) (permutationTags x - g Z *ᵥ permutationTags y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := productCoeff_zero_iff2.1 p
  refine ⟨fun Z => lift E S (ex s.H Z), fun c F => (Poly2.poly_id.smul c).lift, fun Z x l k => ?_⟩
  obtain ⟨a, e⟩ := exp_homogeneous_and_mul_neg_eq_one (ad_cube_eq_zero_of_activeKeys l)
  have b := ((h.frame_iff_lift_rel u m a e).1 k).2
  rw [upperProj_eq] at b
  have e1 := h.lift_mul4.trans ((congrArg _ e).trans lift_one)
  have e2 := mul_eq_one_comm.1 e1
  have g := h.lift_isAutomorphism a
  refine ⟨fun v => ⟨by rw [mulVec_mulVec, e1, one_mulVec], by rw [mulVec_mulVec, e2, one_mulVec], (Upper.target_matches
    (tripotent_of_mem_period (connectedComponentIn_subset _ _ k.1)) (g.finalCost e1 (tripotent_of_mem_period (connectedComponentIn_subset _ _ m))) b v).trans
      ⟨fun c => ?_, fun c => ?_⟩⟩, b⟩
  · have := (g.inv2 e1).up e2 c
    rwa [mulVec_mulVec (permutationTags y), e2, one_mulVec] at this
  · have := g.up e1 c
    rwa [mulVec_mulVec v, e1, one_mulVec] at this
theorem translation_projection_theorem : SpecialLocusAlgebraicity := fun D s E y p V y₁ o => by
  obtain ⟨π, p1, p2⟩ := proj o
  obtain ⟨g, hgSpec, t⟩ := exists_poly_translation_family p
  have hPolyOne := hgSpec 1
  have hPolyNegOne := hgSpec (-1)
  simp only [neg_smul, one_smul] at hPolyOne hPolyNegOne
  have cs : ∀ x, permutationTags (π *ᵥ (x - y₁)) = π.map ofReal *ᵥ (permutationTags x - permutationTags y₁) := fun x =>
    (complexify_mulVec2 _ _).trans (congrArg _ (funext fun _ => ofReal_sub _ _))
  have hPreserves : ∀ x ∈ D.subspaceSlice V y₁, ∀ v, Upper D.L (permutationTags x) v → Upper D.L (permutationTags x) (π.map ofReal *ᵥ v) := fun x n v c => by
    have := (p2 x (ad_mulVec_mem_of_generators (compatible_of_mem_slice o n).2.2)).smul_right I
    rw [Upper, mulVec_mulVec, negProj, iSmulAd, ← (((this.mul_right this).sub_right this).smul_right _).eq, ← mulVec_mulVec]
    exact congrArg _ c
  generalize π.map ofReal = ϖ at cs hPreserves
  refine ⟨{P | ∀ Z x, ActiveKeysBounded s.H s.μ ⊤ Z → productCoeff s E Z x → x ∈ D.subspaceSlice V y₁ → MvPolynomial.eval Z P = 0}, fun Z x l k =>
    ⟨fun n P a => a Z x l k n, fun a => ⟨k.1, (p1 _).1 (eq_zero_of_real_neg_eigen (Upper.wt (tripotent_of_mem_period (connectedComponentIn_subset _ _ k.1)) ?_))⟩⟩⟩
  have us : ∀ F, Poly2 F → (∀ Z x, ActiveKeysBounded s.H s.μ ⊤ Z → productCoeff s E Z x → x ∈ D.subspaceSlice V y₁ → Upper D.L (permutationTags x) (F Z)) → Upper D.L (permutationTags x) (F Z) :=
    fun F f b => ((t Z x l k).1 _).2.2.2 (sub_eq_zero.1 (funext fun i => by
      obtain ⟨P, e⟩ := (((hPolyNegOne F f).ratio_scalar_descends (negProj (iSmulAd D.L (permutationTags y)))).sub2 (hPolyNegOne F f)).ev i
      exact (e Z).symm.trans (a P fun Z x l k n => (e Z).trans (congrFun (sub_eq_zero.2
        (((t Z x l k).1 _).2.2.1 (b Z x l k n))) i))))
  have u1 := us _ (((hPolyOne _ (.const (permutationTags y))).sub2 (.const (permutationTags y₁))).ratio_scalar_descends ϖ) fun Z x l k n => by
    have := Upper.sub2 (v := permutationTags (π *ᵥ (x - y₁))) (by rw [(p1 _).2 n.2]; exact mulVec_zero _) (hPreserves x n _ (t Z x l k).2)
    rwa [cs, ← mulVec_sub, sub_sub_sub_cancel_left] at this
  have hUs := us _ ((hPolyOne _ (.const (g (-Z) *ᵥ (permutationTags x - g Z *ᵥ permutationTags y)))).ratio_scalar_descends ϖ) fun Z' x' l' k' n => hPreserves x' n _
    (((t Z' x' l' k').1 _).2.2.2 (by rw [((t Z' x' l' k').1 _).2.1]; exact ((t Z x l k).1 _).2.2.1 (t Z x l k).2))
  have hAddMem := hUs.add u1
  rwa [((t Z x l k).1 _).1, ← mulVec_add, sub_add_sub_cancel, ← cs] at hAddMem

theorem compatible_family_of_fiber_data (ln : FrameRigidityStatement) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) : EquivariantFiberLiftExists := fun D s E y p Λ M U y₀ o g => by
  classical
  have k := fun γ : D.level2 M => map_arithmeticAction2 D D _ U y₀ (hom_of_projective_height (height_of_mem_congruence γ.2)) o
  simp only [show ∀ γ : IntGL D.n, (realMatrix (castMap2 γ)).mulVec = act2 γ from fun γ => funext (mulVec_castInt_eq γ)] at k
  choose T hT using fun γ : D.level2 M => translation_projection_theorem D s E y p _ _ (k γ).1
  obtain ⟨A, a1, a2⟩ : ∃ A : Vec2 s.s.N ℂ →ₗ[ℂ] Vec2 s.s.N ℂ, (∀ v, ActiveKeysBounded s.H s.μ Λ (A v)) ∧ ∀ v, ActiveKeysBounded s.H s.μ Λ v → A v = v :=
    ⟨(diagonal fun i => if s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ then 1 else 0).mulVecLin, fun v i e => by_contra fun n =>
      e ((mulVec_diagonal _ _ i).trans (by rw [if_neg n, zero_mul])), fun v l => funext fun i =>
        (mulVec_diagonal _ _ i).trans (by
          split_ifs with n
          exacts [one_mul _, (zero_mul _).trans (by_contra fun e => n (l i (Ne.symm e)))])⟩
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (IntGL D.n) := Units.val_injective.countable
  have hAnalytic2 := fun (c : ℂ) => AnalyticOnNhd.eval_linearMap (c • A)
  obtain ⟨⟨γ, n⟩, v, hOpen⟩ := nonempty_interior_of_iUnion_of_closed (f := fun a : D.level2 M × ℕ => ⋂ P ∈ T a.1,
    {v | MvPolynomial.eval (((1 / ((a.2 : ℂ) + 1)) • A) v) P = 0}) (fun a => isClosed_biInter fun P _ =>
      isClosed_eq (hAnalytic2 _ P).continuous continuous_const) (Set.eq_univ_of_forall fun v => by
      obtain ⟨w, l⟩ := ((ln D s E y p).2.2.2.2 _ (ad_cube_eq_zero_of_activeKeys (a1 v))).1
      obtain ⟨n, b, γ, c, x, d, e⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (l.2.and (g _ w (a1 v) l))).exists
      exact Set.mem_iUnion.2 ⟨(⟨γ, c⟩, n), Set.mem_iInter₂.2 ((hT ⟨γ, c⟩ _ _ (activeKeys_top (activeKeys_smul (a1 v) _)) b).1
        ((k ⟨γ, c⟩).2.1.le ⟨x, d, e.symm⟩))⟩)
  refine ⟨γ, γ.2, fun x ⟨Z, l, b⟩ => (k γ).2.1.ge ((hT γ Z x (activeKeys_top l) b).2 fun P a => ?_)⟩
  have := congrFun ((hAnalytic2 _ P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (mem_interior_iff_mem_nhds.1 hOpen)
    fun v c => Set.mem_iInter₂.1 c P a)) (((n : ℂ) + 1) • Z)
  rwa [LinearMap.smul_apply, map_smul, a2 Z l, one_div, inv_smul_smul₀ n.cast_add_one_ne_zero] at this

theorem leadingCoefficientSpace (a : isLatticeAutomorphism s.H Λ q) (u : IsUnit (liftToGenericFiber s.H s.μ q)) (p : productCoeff s (q * E) 0 x) : x ∈ TriBits s Λ E := by
  obtain ⟨Z, ⟨l, f⟩, -⟩ := (hRelation3 s).hundred_le_lam a u
  have b := bounded_mul4 a ((hRelation3 s).exp_isLatticeAutomorphism l)
  have := frame_mul_automorphism p (nonsing_inv b).1 (inv10 f (bounded_det2 b))
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det2 a), inv_eq_right_inv (exp_homogeneous_and_mul_neg_eq_one (ad_cube_eq_zero_of_activeKeys l)).2]
    at this
  exact ⟨Z, l, productCoeff_exp_neg_mul_iff.1 this⟩
theorem eventually_isUnit_det {A : Type} [TopologicalSpace A] {a : A} {g : A → SquareMatrix s.s.N ℂ} {B : Set A} (c : ContinuousWithinAt g B a)
    (u : IsUnit (liftToGenericFiber s.H s.μ (g a))) : ∀ᶠ z in 𝓝[B] a, IsUnit (liftToGenericFiber s.H s.μ (g z)) :=
  (((show Continuous fun g : SquareMatrix s.s.N ℂ => (liftToGenericFiber s.H s.μ g).det by unfold liftToGenericFiber; fun_prop).continuousAt.comp_continuousWithinAt
    c).eventually_ne ((isUnit_iff_isUnit_det _).1 u).ne_zero).mono fun _ h => (isUnit_iff_isUnit_det _).2 h.isUnit
theorem continuous_adExp : Continuous fun Z : Vec2 s.s.N ℂ => ex s.H Z := by
  have : Continuous (ad s.H.L ℂ) := (adLinear s.H.L ℂ).continuous_of_finiteDimensional
  unfold ex; fun_prop
theorem controlAssignment_mul (a : isLatticeAutomorphism s.H Λ q) (f : isWeightTriangular s.H s.μ q) : ControlAssignment s Λ (q * E) (TriBits s Λ E) := fun Z w l k =>
  (k.2.and (nhdsWithin_univ (0 : ℂ) ▸ eventually_isUnit_det (g := fun z : ℂ => ex s.H (-(z • Z)) * q)
    ((continuous_adExp.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
      simpa only [zero_smul, neg_zero, exp_zero2, one_mul] using (hRelation3 s).isUnit_lift_of_lowerTriangular a f))).mono fun z b =>
    leadingCoefficientSpace (bounded_mul4 ((hRelation3 s).exp_isLatticeAutomorphism (neg_smul z Z ▸ activeKeys_smul l (-z))) a) b.2 (by rw [Matrix.mul_assoc]; exact productCoeff_exp_neg_mul_iff.2 b.1)
theorem isLatticeAutomorphism_of_mem_group {A : Subring ℂ} (h : q ∈ FiniteGrowthAlgebra.G s.H Λ A) : isLatticeAutomorphism s.H Λ q := by
  have one : isLatticeAutomorphism s.H Λ (1 : SquareMatrix s.s.N ℂ) := isLatticeAutomorphism_one
  let M : Submonoid (SquareMatrix s.s.N ℂ) := ⟨⟨{g | SubFamily s.H Λ g}, fun a b => SubFamily.mul a b fun _ s _ t => Λ.add_mem s t⟩, one.2⟩
  refine ⟨(exists_constant_bound s.hH.1 ℂ).mem_lieAut_of_mem_G h, (sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun _ _ _ _ => diagonal_weightSupported Λ.zero_mem _) (FiniteGrowthAlgebra.unipotentSubmonoid_le fun i _ b _ _ => ?_) : _ ≤ M) h⟩
  have k : SubFamily s.H Λ (ad s.H.L ℂ (Pi.single i 1)) := IsIrreducibleClosed.ad fun j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact b
  exact (SubFamily.add one.2 (k.smul _)).add (SubFamily.smul (M.pow_mem k 2) _)
theorem groupTranslatesControlled_proof : GroupTranslatesControlled := fun _ _ _ _ _ _ _ h => controlAssignment_mul (isLatticeAutomorphism_of_mem_group h)

end PureShimura2.TangentSymplecticCorrespondence.Q
