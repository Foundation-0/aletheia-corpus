/- Reading edition
Constructs, for a symmetric domain with a chart, the ring of restricted growth functions
with coordinate derivations, the arithmetic automorphism group, and Jacobian factors,
packaging them as automorphic function data.
-/

import P.PureShimura.C.ChartJacobianCocycle
import P.PureShimura.D.DifferentialBasisChangeAndAlgebraicity
import P.PureShimura.I.IntegerCastAdjointCompatibility
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.FrobeniusNorm.G
open Matrix Complex Filter Topology PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P
open scoped Classical
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex queryKey)
variable {D D' : Datum2} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {y : Vec2 D.n ℝ} {M N : ℕ}

structure PointCountHypotheses : Prop where
  (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness)
  (theta_congruence_up_to_sign : ∀ (D : Datum2), ∀ γ ∈ D.level2 3, ∀ y ∈ D.X, act2 γ y = y → γ = 1) (a2 : Siegel2.F.GaloisTransitivity) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : LinearGroup.WronskianNonvanishing) (disjoint_center : LinearGroup.WronskianGaloisEquivariance)
  (sl : automorphicFormsClosure) (du : F.IndependentFormCountBound) (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) (pc : LinearGroup.hasSizeBound) (hk : LinearGroup.ProjectiveHeightLaws)
def scaledDerivative (D D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (β : Matrix (Fin D.n) (Fin D'.n) ℚ) : Prop :=
  D.Hom D' α ∧ D'.Hom D β ∧ β * α = 1 ∧ α * β = 1
theorem scaledDerivative.symm (h : scaledDerivative D D' α β) : scaledDerivative D' D β α := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem scaledDerivative.first_joint_of_inputs (h : scaledDerivative D D' α β) : D.EquivariantBasisChanges D' α := by
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [h.2.2.1, rank_one, Fintype.card_fin] at e
  rw [h.2.2.2, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.1⟩
theorem scaledDerivative.height_properties_of_number_field_eq (h : scaledDerivative D D' α β) : ∃ d, IsBoundedIsogeny D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := LinearGroup.exists_common_denominator_matrix α βᵀ
  ⟨d, p, h.1, β, h.2.1, h.2.2.1, h.2.2.2, fun i j => ⟨by rw [show d * α i j = A i j from (congrFun₂ e i j).symm, Rat.den_intCast],
    by rw [show d * β j i = B i j from (congrFun₂ e' i j).symm, Rat.den_intCast]⟩⟩
theorem scaledDerivative.scaledBoxBudget (h : scaledDerivative D D' α β) (y) : translateWitt β (translateWitt α y) = y := by rw [← translateWitt_mul, h.2.2.1, rational_action_one]
theorem hom_mul {E : Datum2} {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨LinearGroup.SubmoduleModel.mul_comp3 h.1 h'.1, fun y m => (translateWitt_mul (y := y) β).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem special_point_map_of_isomorphism (Y : PointCountHypotheses) (h : D.EquivariantBasisChanges D' α) (c : D.IsSpecialPoint y) : D'.IsSpecialPoint (translateWitt α y) := by
  obtain ⟨-, -, a, b, -⟩ := Y.map_arithmeticAction2 D D' α _ y h (L.compatible_of_admissible (Y.overflow_le_bucket_capacity D ⊤ y ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩).2.2.2.2.1)
  exact ((Y.frameworkInput D').2.1 _ (h.2.2.2 y c.1)).2 ((congrArg (D'.hFinMod · _) b).trans (a.trans (((Y.frameworkInput D).2.1 y c.1).1 c)))
variable (D) in
def selfHomUnits : Subgroup (SquareMatrix D.n ℚ)ˣ := ⟨⟨⟨{u | D.Hom D u.1 ∧ D.Hom D u.2}, fun a b => ⟨hom_mul b.1 a.1, hom_mul a.2 b.2⟩⟩, hom_one, hom_one⟩,
  And.symm⟩
theorem autGroup_isInversePair (g : selfHomUnits D) : scaledDerivative D D g.1.1 g⁻¹.1.1 := ⟨g.2.1, g.2.2, g.1.4, g.1.3⟩
instance : MulAction (selfHomUnits D) D.X where
  smul g y := ⟨translateWitt g.1.1 y.1, g.2.1.2 _ y.2⟩
  one_smul _ := Subtype.ext rational_action_one
  mul_smul _ _ _ := Subtype.ext (translateWitt_mul _)
theorem intMatrixToRat_mul {n : ℕ} (γ δ : IntGL n) : queryKey (γ * δ).1 = queryKey γ.1 * queryKey δ.1 := L.cast_integral_matrix_mul γ δ
theorem equivariant_of_mem_congruence3 {γ : IntGL D.n} (h : γ ∈ D.level2 M) : D.EquivariantBasisChanges D (queryKey γ.1) := (L.canonical_heights_holds3 D M).2 γ (((L.canonical_heights_holds3 D M).1 γ).1 h).1
theorem conj_mul_conj3 (h : α * β = 1) (γ δ : IntGL D'.n) : β * (queryKey γ.1 * α) * (β * (queryKey δ.1 * α)) = β * (queryKey (γ * δ).1 * α) := by
  rw [intMatrixToRat_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc α, h, Matrix.one_mul]
theorem conj_one_eq_one (h : β * α = 1) : β * (queryKey (1 : IntGL D'.n).1 * α) = 1 := by rw [show queryKey (1 : IntGL D'.n).1 = 1 from L.cast_integral_matrix_one, Matrix.one_mul, h]
def scaledDerivative.lam (h : scaledDerivative D D' α β) : D'.level2 1 →* selfHomUnits D := .mk' (fun γ => ⟨⟨β * (queryKey γ.1.1 * α), β * (queryKey γ.1⁻¹.1 * α), by
  rw [conj_mul_conj3 h.2.2.2, mul_inv_cancel, conj_one_eq_one h.2.2.1], by rw [conj_mul_conj3 h.2.2.2, inv_mul_cancel, conj_one_eq_one h.2.2.1]⟩, hom_mul (hom_mul h.1 (equivariant_of_mem_congruence3 γ.2).2.2)
    h.2.1, hom_mul (hom_mul h.1 (equivariant_of_mem_congruence3 γ⁻¹.2).2.2) h.2.1⟩) fun _ _ => Subtype.ext (Units.ext (conj_mul_conj3 h.2.2.2 _ _).symm)
theorem scaledDerivative.lam_eq_iff (h : scaledDerivative D D' α β) {γ g} : h.lam γ = g ↔ α * g.1.1 = queryKey γ.1.1 * α :=
  ⟨fun e => e ▸ (Matrix.mul_assoc _ _ _).symm.trans (by rw [h.2.2.2, Matrix.one_mul]), fun e => Subtype.ext (Units.ext
    ((congrArg (β * ·) e.symm).trans (by rw [← Matrix.mul_assoc, h.2.2.1, Matrix.one_mul])))⟩
theorem scaledDerivative.lam_smul_map (h : scaledDerivative D D' α β) (γ) (y : D.X) : translateWitt α (h.lam γ • y).1 = act2 γ.1 (translateWitt α y.1) :=
  (translateWitt_mul α).symm.trans ((congrArg (translateWitt · y.1) (h.lam_eq_iff.1 rfl)).trans ((translateWitt_mul _).trans (congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ.1) _)))
def scaledDerivative.logT (h : scaledDerivative D D' α β) (N : ℕ) : Subgroup (selfHomUnits D) := ((D'.level2 N).subgroupOf (D'.level2 1)).map h.lam
theorem scaledDerivative.mem_hom_iff_intertwines (h : scaledDerivative D D' α β) {g} : g ∈ h.logT N ↔ ∃ γ ∈ D'.level2 N, α * g.1.1 = queryKey γ.1 * α :=
  ⟨fun ⟨γ, a, b⟩ => ⟨γ, a, h.lam_eq_iff.1 b⟩, fun ⟨γ, a, b⟩ => ⟨⟨γ, LinearGroup.roundedWeight_le_scaled (one_dvd N) a⟩, a, h.lam_eq_iff.2 b⟩⟩
theorem scaledDerivative.le (h : scaledDerivative D D' α β) (d : M ∣ N) : h.logT N ≤ h.logT M := Subgroup.map_mono (Subgroup.comap_mono (LinearGroup.roundedWeight_le_scaled d))
theorem isInversePair_id : scaledDerivative D D 1 1 := autGroup_isInversePair 1
theorem scaledDerivative.exists_level_comparison {E : Datum2} {α' β'} (h : scaledDerivative D D' α β) (h' : scaledDerivative D E α' β') (p : 0 < M) : ∃ N, 0 < N ∧ h.logT N ≤ h'.logT M := by
  obtain ⟨N, q, -, k⟩ := (LinearGroup.SubmoduleModel.mul_eq_smul_one_of_reverse D' E (α' * β) (scaledDerivative.first_joint_of_inputs (β := α * β') ⟨hom_mul h.2.1 h'.1, hom_mul h'.2.1 h.1, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', h'.2.2.1, Matrix.one_mul, h.2.2.2], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, h.2.2.1, Matrix.one_mul, h'.2.2.2]⟩)).2 M p
  refine ⟨N, q, ?_⟩
  rintro _ ⟨γ, a, rfl⟩
  refine h'.mem_hom_iff_intertwines.2 ((k γ a).imp fun δ b => ⟨b.1, ?_⟩)
  have := congrArg (· * α) b.2
  simp only [Matrix.mul_assoc, h.2.2.1, Matrix.mul_one] at this
  exact this.symm

def guardedPhi (f : D.X → ℂ) (y : Vec2 D.n ℝ) : ℂ := if h : y ∈ D.X then f ⟨y, h⟩ else 0
theorem extend_apply_of_mem (f : D.X → ℂ) (h : y ∈ D.X) : guardedPhi f y = f ⟨y, h⟩ := dif_pos h
variable (D) in
def restrictedFunctionAlgebra : Subalgebra ℂ (D.X → ℂ) := (relMatrix D).map (Pi.algHom _ _ fun y : D.X => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1)
def mk {f : Vec2 D.n ℝ → ℂ} (h : f ∈ D.polynomialGrowthFunctions) : restrictedFunctionAlgebra D := ⟨fun y => f y, f, h, rfl⟩
theorem mem_span_image2 (F : restrictedFunctionAlgebra D) : guardedPhi F.1 ∈ D.polynomialGrowthFunctions := F.2.elim fun _ h => mem_polynomialGrowth_of_eqOn h.1 fun _ m => (extend_apply_of_mem _ m).trans (congrFun h.2 _).symm
def ev (y : D.X) : restrictedFunctionAlgebra D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (restrictedFunctionAlgebra D).val
variable (c : ThetaCoordinateChange D) (Y : PointCountHypotheses)
theorem differentiableAt_chart_pullback (F : restrictedFunctionAlgebra D) (y : D.X) : DifferentiableAt ℂ (fun v => guardedPhi F.1 (c.pt v)) (c.cd y) :=
  ((holomorphic_iff_chart c).1 (mem_span_image2 F).1).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ y.2).1)
theorem fderiv_congr_on_domain {f g : Vec2 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) (y : D.X) :
    fderiv ℂ (fun v => f (c.pt v)) (c.cd y) = fderiv ℂ (fun v => g (c.pt v)) (c.cd y) :=
  EventuallyEq.fderiv_eq ((c.op.1.eventually_mem (c.bij.2 _ y.2).1).mono fun v m => e _ (c.bij.1 v m).1)
theorem exists_root_of_pow_eq {P : Polynomial ℂ} (m : P.Monic) {a b : ℂ} (h : (P.scaleRoots b).eval a = 0) :
    ‖a‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + 1) * ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | n
  · rw [Polynomial.scaleRoots_zero, m.leadingCoeff, one_smul, Polynomial.eval_pow, Polynomial.eval_X] at h
    simp [eq_zero_of_pow_eq_zero h]
  obtain ⟨r, rfl⟩ := mul_left_surjective₀ n a
  have := Polynomial.IsRoot.norm_lt_cauchyBound m.ne_zero ((mul_eq_zero_iff_left (pow_ne_zero _ n)).1
    ((P.scaleRoots_eval_mul r b).symm.trans h))
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa using NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i k => Finset.single_le_sum
    (f := fun i => ‖P.coeff i‖₊) (fun _ _ => zero_le) k) le_rfl))
include Y
theorem hermitianDomain2 : IsDomain (restrictedFunctionAlgebra D) :=
  have : Nontrivial (restrictedFunctionAlgebra D) := (ev ⟨_, base_point_mem_domain⟩).toRingHom.domain_nontrivial
  have : NoZeroDivisors (restrictedFunctionAlgebra D) := ⟨fun {F G} e => (heightSubmodule.P.eq_zero_or_eq_zero_of_mul_eq_zero_on_X Y.overflow_le_bucket_capacity _ (mem_span_image2 F) _ (mem_span_image2 G) fun x m => by
    rw [extend_apply_of_mem _ m, extend_apply_of_mem _ m]; exact congrFun (congrArg Subtype.val e) _).imp (fun z => Subtype.ext (funext fun y =>
      (extend_apply_of_mem _ y.2).symm.trans (z _ y.2))) fun z => Subtype.ext (funext fun y => (extend_apply_of_mem _ y.2).symm.trans (z _ y.2))⟩
  NoZeroDivisors.to_isDomain _
include c in
theorem norm2 (integralInput2 : analyticDivisionProperty) : IsIntegrallyClosed (restrictedFunctionAlgebra D) := by
  have := hermitianDomain2 Y (D := D)
  refine (isIntegrallyClosed_iff (FractionRing (restrictedFunctionAlgebra D))).2 fun {x} ⟨P, m, e⟩ => ?_
  obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective (A := restrictedFunctionAlgebra D) x
  have e := Polynomial.scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero (IsFractionRing.injective _ _) e n
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, IsFractionRing.to_map_eq_zero_iff] at e
  have hSpec := fun F : restrictedFunctionAlgebra D => ((Y.hFinMod D c).choose_spec.2.2.2 _).1 (mem_span_image2 F).1
  obtain ⟨K, hCont, hBound, hLower⟩ : ∃ K : Vec2 D.n ℝ → ℝ, (∀ v ∈ c.Ω, ContinuousAt (fun v => K (c.pt v)) v) ∧
      (∀ y ∈ D.X, ‖guardedPhi a.1 y‖ ≤ K y * ‖guardedPhi b.1 y‖) ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, K y ≤ C * (1 + ‖y‖) ^ k := by
    choose C k h using fun i => (mem_span_image2 (P.coeff i)).2
    refine ⟨fun y => ∑ i ∈ Finset.range P.natDegree, ‖guardedPhi (P.coeff i).1 y‖ + 1, fun v u => (tendsto_finsetSum _ fun i _ =>
      (hSpec _ v u).continuousAt.norm).add_const 1, fun y u => ?_, ∑ i ∈ Finset.range P.natDegree, |C i| + 1,
        ∑ i ∈ Finset.range P.natDegree, k i, fun y u => ?_⟩
    · have := exists_root_of_pow_eq (m.map (ev ⟨y, u⟩).toRingHom) (a := (ev ⟨y, u⟩).toRingHom a) (b := (ev ⟨y, u⟩).toRingHom b) (by
        rw [← Polynomial.map_scaleRoots _ _ _ (by simp [m.leadingCoeff]), Polynomial.eval_map_apply, e, map_zero])
      simp only [m.natDegree_map, Polynomial.coeff_map] at this
      simp only [extend_apply_of_mem _ u]
      exact this
    rw [add_mul, Finset.sum_mul, one_mul]
    exact add_le_add (Finset.sum_le_sum fun i l => (h i y u).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (one_le_one_add_norm3 y)
      (Finset.single_le_sum (fun _ _ => zero_le) l)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (one_le_one_add_norm3 y))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 (nonZeroDivisors.ne_zero n))
  rw [← extend_apply_of_mem b.1 z.2, ← (c.bij.2 _ z.2).2.1] at hz
  obtain ⟨h, h1, h2⟩ := integralInput2 _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected (hSpec a) (hSpec b) ⟨_, (c.bij.2 _ z.2).1, hz⟩ fun v u => ⟨K (c.pt v) + 1,
    (((hCont v u).eventually_lt_const (lt_add_one _)).and (c.op.1.eventually_mem u)).mono fun w l => (hBound _ (c.bij.1 w l.2).1).trans
      (mul_le_mul_of_nonneg_right l.1.le (norm_nonneg _))⟩
  have l : ∀ v ∈ c.Ω, ‖h v‖ ≤ K (c.pt v) := fun v u => le_of_tendsto_of_tendsto_of_frequently (h1 v u).continuousAt.norm (hCont v u)
    (((not_eventually.1 fun z' => hz ((hSpec b).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected u z'
      (c.bij.2 _ z.2).1)).and_eventually (c.op.1.eventually_mem u)).mono fun w q => le_of_mul_le_mul_right (by
        rw [← norm_mul, mul_comm, ← h2 w q.2]; exact hBound _ (c.bij.1 w q.2).1) (norm_pos_iff.2 q.1))
  refine ⟨mk (f := fun y => h (c.cd y)) ⟨(holomorphic_iff_chart c).2 (h1.differentiableOn.congr fun v u => congrArg h (c.bij.1 v u).2), hLower.imp fun C =>
    .imp fun k q y u => ((l _ (c.bij.2 y u).1).trans_eq (congrArg K (c.bij.2 y u).2.1)).trans (q y u)⟩, eq_div_of_mul_eq
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors n) ((map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext (funext fun y => ?_))))⟩
  have := h2 _ (c.bij.2 _ y.2).1
  simp only [(c.bij.2 _ y.2).2.1, extend_apply_of_mem _ y.2] at this
  exact (mul_comm _ _).trans this.symm
theorem fderiv_mem_growth (F : restrictedFunctionAlgebra D) (w) : (fun y => fderiv ℂ (fun v => guardedPhi F.1 (c.pt v)) (c.cd y) w) ∈ D.polynomialGrowthFunctions :=
  let ⟨_, h1, h2, _⟩ := Y.hFinMod D c
  (h1 _).1 (h2 (fun v => guardedPhi F.1 (c.pt v)) ((h1 _).2 (mem_polynomialGrowth_of_eqOn (mem_span_image2 F) fun y h => by rw [(c.bij.2 y h).2.1])) w)
def coordWeight (p : Fin c.N) : Derivation ℂ (restrictedFunctionAlgebra D) (restrictedFunctionAlgebra D) := .mk' ⟨⟨fun F => mk (fderiv_mem_growth c Y F (Pi.single p 1)), fun F G => Subtype.ext
  (funext fun y => DFunLike.congr_fun ((fderiv_congr_on_domain c (g := fun x => guardedPhi F.1 x + guardedPhi G.1 x) (fun x m => by simp only [extend_apply_of_mem _ m]; rfl)
    y).trans (fderiv_fun_add (differentiableAt_chart_pullback c F y) (differentiableAt_chart_pullback c G y))) _)⟩, fun a F => Subtype.ext (funext fun y => DFunLike.congr_fun
      ((fderiv_congr_on_domain c (g := fun x => a * guardedPhi F.1 x) (fun x m => by simp only [extend_apply_of_mem _ m]; rfl) y).trans (fderiv_const_mul (differentiableAt_chart_pullback c F y) a)) _)⟩
  fun F G => Subtype.ext (funext fun y => (DFunLike.congr_fun ((fderiv_congr_on_domain c (g := fun x => guardedPhi F.1 x * guardedPhi G.1 x) (fun x m => by
    simp only [extend_apply_of_mem _ m]; rfl) y).trans (fderiv_fun_mul (differentiableAt_chart_pullback c F y) (differentiableAt_chart_pullback c G y))) _).trans (by
      rw [(c.bij.2 _ y.2).2.1, extend_apply_of_mem _ y.2, extend_apply_of_mem _ y.2]; rfl))
def translationAlgHom (g : selfHomUnits D) : restrictedFunctionAlgebra D →ₐ[ℂ] restrictedFunctionAlgebra D := (Pi.algHom _ _ fun y => ev (g • y)).codRestrict _ fun F =>
  ⟨_, growth_comp_hom c c Y.hc Y.ce g.2.1 (mem_span_image2 F), funext fun y => extend_apply_of_mem _ (g • y).2⟩
def cVar (g : selfHomUnits D) : Matrix (Fin c.N) (Fin c.N) (restrictedFunctionAlgebra D) := of fun p q => mk (chartJacobian_entry_mem c c Y.hc Y.ce Y.hFinMod g⁻¹.2.1 q p)
theorem det_jacobian_eq_factor (g : selfHomUnits D) (y : D.X) : ev (g • y) (cVar c Y g).det = D.idx5 (ratMatrixToComplex g.1.1) y := by
  have := chartJacobian_comp c c Y.hc Y.ce c g.2.1 g⁻¹.2.1 y.2
  rw [(autGroup_isInversePair g).2.2.1, chartJacobian_self_eq_one c y.2] at this
  rw [eq_inv_of_mul_eq_one_left (factor_mul_jacobianDet_eq_one c Y.hc Y.ce (autGroup_isInversePair g).first_joint_of_inputs y.2), squareDet_eq_det, AlgHom.map_det, ← det_transpose]
  exact eq_inv_of_mul_eq_one_left ((det_mul _ _).symm.trans ((congrArg det this.symm).trans det_one))
def chartData2 (integralInput2 : analyticDivisionProperty) : gramBoundConstant where
  Y := D.X
  H := restrictedFunctionAlgebra D
  dom := hermitianDomain2 Y
  norm2 := norm2 c Y integralInput2
  ev := ev
  cm := {y | D.IsSpecialPoint y.1}
  den F h := Subtype.ext (funext fun y => (extend_apply_of_mem _ y.2).symm.trans (heightSubmodule.P.den c Y.overflow_le_bucket_capacity Y.frameworkInput (mem_span_image2 F) (one_mem _) base_point_mem_domain one_ne_zero
    (fun p q _ => (extend_apply_of_mem _ q.1).trans (h ⟨p, q.1⟩ q)) _ y.2))
  n := c.N
  d := coordWeight c Y
  G := selfHomUnits D
  π := .mk' (fun g => .ofAlgHom (translationAlgHom c Y g⁻¹) (translationAlgHom c Y g) (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (smul_inv_smul g y)))
    (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (inv_smul_smul g y)))) fun g h => AlgEquiv.ext fun F =>
      Subtype.ext (funext fun y => congrArg F.1 ((congrArg (· • y) (_root_.mul_inv_rev g h)).trans (mul_smul _ _ y)))
  hPiCompat g F y := congrArg F.1 (inv_smul_smul g y)
  hInvariant10 g _ := special_point_map_of_isomorphism Y (autGroup_isInversePair g).first_joint_of_inputs
  j g := (cVar c Y g).det
  ch g := ⟨_, rfl, fun F p => Subtype.ext (funext fun y => by
    refine (DFunLike.congr_fun ((fderiv_congr_on_domain c (g := fun x => guardedPhi F.1 (translateWitt g⁻¹.1.1 x)) (fun x m => (extend_apply_of_mem _ m).trans
      (extend_apply_of_mem _ (g⁻¹ • (⟨x, m⟩ : D.X)).2).symm) y).trans (chain_of_normal c c Y.hc Y.ce g⁻¹.2.1 y.2 (differentiableAt_chart_pullback c F (g⁻¹ • y)))) _).trans
        (.trans ?_ (map_sum (ev y) _ _).symm)
    rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _)⟩
  Op := {A | ∃ M, 0 < M ∧ isInversePair_id.logT M ≤ A}
  up := fun A ⟨M, p, l⟩ => ⟨fun B k => ⟨M, p, l.trans k⟩, fun B ⟨N, q, k⟩ => ⟨M * N, mul_pos p q, le_inf ((isInversePair_id.le
    (dvd_mul_right M N)).trans l) ((isInversePair_id.le (dvd_mul_left N M)).trans k)⟩, fun g => (isInversePair_id.exists_level_comparison (autGroup_isInversePair g).symm p).imp fun N k =>
      ⟨k.1, fun h m => Subgroup.mem_map_equiv.2 (l (isInversePair_id.mem_hom_iff_intertwines.2 (((autGroup_isInversePair g).symm.mem_hom_iff_intertwines.1 (k.2 m)).imp fun γ e => ⟨e.1, (one_mul _).trans
        ((congrArg (· * g.1.1) e.2).trans ((mul_assoc _ _ _).trans (congrArg _ (autGroup_isInversePair g).2.2.1)))⟩)))⟩⟩

end PureShimura2.FrobeniusNorm.G
