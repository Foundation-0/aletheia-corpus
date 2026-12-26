/- Reading edition
Transports weighted invariant functions along an isomorphism of domains using a
nonvanishing automorphy factor, matching modular weight conditions, Wronskians, and level
subgroups on both sides.
-/

import P.PureShimura.D.DomainFunctionRingAutomorphicData
import P.PureShimura.H.HomogeneousPolynomialFunctionCounts
import P.PureShimura.S.SpecialPointsInProductDomains

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.FrobeniusNorm.G
open Matrix Complex MvPolynomial PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P
open Siegel2 (NonzeroScalarProportional)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex queryKey)
variable {D D' : Datum2} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {M N w : ℕ} {j : Vec2 D.n ℝ → ℂ}
  {f : Vec2 D'.n ℝ → ℂ} {F : restrictedFunctionAlgebra D}

structure truncated (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (j : Vec2 D.n ℝ → ℂ) : Prop where
  (m : j ∈ D.polynomialGrowthFunctions) (inv_mem_polynomialGrowth : j⁻¹ ∈ D.polynomialGrowthFunctions) (nz : ∀ y ∈ D.X, j y ≠ 0)
  spliceComm : ∀ g g', D.EquivariantBasisChanges D g → D'.EquivariantBasisChanges D' g' → α * g = g' * α → ∀ y ∈ D.X, D'.idx5 (ratMatrixToComplex g') (translateWitt α y) * j y = j (translateWitt g y) * D.idx5 (ratMatrixToComplex g) y
  wr : ∀ (c : ThetaCoordinateChange D) (c' : ThetaCoordinateChange D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ), s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.polynomialGrowthFunctions) → ∀ y ∈ D.X,
    LinearGroup.chartJetDet c (fun i x => f i (translateWitt α x)) y * j y = s * LinearGroup.chartJetDet c' (f ∘ Fin.cast e) (translateWitt α y)
variable (α j) in
def Place2 (w : ℕ) (f : Vec2 D'.n ℝ → ℂ) (F : restrictedFunctionAlgebra D) : Prop := ∀ y : D.X, F.1 y = f (translateWitt α y.1) * (j y)⁻¹ ^ w
theorem ext {F G : restrictedFunctionAlgebra D} (h : ∀ y, ev y F = ev y G) : F = G := Subtype.ext (funext h)
theorem proportional_mul_const {κ : Type} {a b : κ → ℂ} (h : NonzeroScalarProportional a b) {s t : ℂ} (s0 : s ≠ 0) (t0 : t ≠ 0) : NonzeroScalarProportional (fun i => a i * s) fun i => b i * t := by
  obtain ⟨r, hrNe, rfl⟩ := h
  exact ⟨r * t / s, div_ne_zero (mul_ne_zero hrNe t0) s0, funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
theorem curve_valuation_ratio_cases {W E s t a l : ℂ} {n : ℕ} (k : W ^ w = a * E) (e : s = t ^ w * a) :
    E * (s * l ^ w) ^ (n * w + 1) = ((s * l ^ w) ^ n * (t * W * l)) ^ w := by
  rw [mul_pow _ (t * W * l), mul_pow _ l, mul_pow t, k, ← mul_assoc _ a, ← e, pow_succ, pow_mul]
  ring
theorem exists_perm_nonzero_wronskian_lead (a : gramBoundConstant) {y : a.Y} {f : Fin (a.n + 1) → a.H} (h : a.ev y (a.firstJetDet f) ≠ 0) :
    ∃ σ : Fin (a.n + 1) → Fin (a.n + 1), a.ev y (f (σ 0) * a.firstJetDet (f ∘ σ)) ≠ 0 := by
  obtain ⟨i, k⟩ := not_forall.1 fun z : ∀ i, a.ev y (f i) = 0 => h (((a.ev y).map_det _).trans (det_eq_zero_of_column_eq_zero 0 z))
  refine ⟨Equiv.swap 0 i, ?_⟩
  rw [Equiv.swap_apply_left, show a.firstJetDet (f ∘ Equiv.swap 0 i) = _ * a.firstJetDet f from det_permute (Equiv.swap 0 i)
    (of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H), map_mul, map_mul, map_intCast]
  exact mul_ne_zero k (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h)
variable (c : ThetaCoordinateChange D) (Y : PointCountHypotheses) (integralInput2 : analyticDivisionProperty) (h : scaledDerivative D D' α β) (J : truncated α j)
theorem weight_invariant_iff_transform (g : selfHomUnits D) : (chartData2 c Y integralInput2).j g ^ w * (chartData2 c Y integralInput2).π g F = F ↔ ∀ y : D.X, F.1 (g • y) = D.idx5 (ratMatrixToComplex g.1.1) y ^ w * F.1 y := by
  have : ∀ y : D.X, ev (g • y) ((cVar c Y g).det ^ w * translationAlgHom c Y g⁻¹ F) = D.idx5 (ratMatrixToComplex g.1.1) y ^ w * F.1 y := fun y => by
    rw [map_mul, map_pow, det_jacobian_eq_factor]; exact congrArg (_ * F.1 ·) (inv_smul_smul g y)
  exact ⟨fun e y => (congrArg (ev (g • y)) e).symm.trans (this y), fun e => ext ((MulAction.surjective g).forall.2 fun y =>
    (this y).trans (e y).symm)⟩
theorem ev_wronskian_eq (f : Fin (c.N + 1) → restrictedFunctionAlgebra D) (y : D.X) : ev y ((chartData2 c Y integralInput2).firstJetDet f) = LinearGroup.chartJetDet c (fun i => guardedPhi (f i).1) y :=
  ((ev y).map_det _).trans (congrArg det (Matrix.ext fun i => Fin.cases (extend_apply_of_mem (f i).1 y.2).symm fun _ => rfl))
include h
theorem exists_preimage_translate {x} (m : x ∈ D'.X) : ∃ y : D.X, translateWitt α y.1 = x := ⟨⟨translateWitt β x, h.2.1.2 x m⟩, h.symm.scaledBoxBudget x⟩
theorem inj {y y' : D.X} (e : translateWitt α y.1 = translateWitt α y'.1) : y = y' := Subtype.ext ((h.scaledBoxBudget _).symm.trans ((congrArg _ e).trans (h.scaledBoxBudget _)))
theorem level_subgroup_mem_open (p : 0 < M) : h.logT M ∈ (chartData2 c Y integralInput2).Op := isInversePair_id.exists_level_comparison h p
theorem exists_level_le_open {A} (o : A ∈ (chartData2 c Y integralInput2).Op) (M : ℕ) : ∃ N, 0 < N ∧ h.logT (M * N) ≤ A :=
  let ⟨_, p, l⟩ := o; (h.exists_level_comparison isInversePair_id p).imp fun N k => ⟨k.1, (h.le (dvd_mul_left N M)).trans (k.2.trans l)⟩
include Y J
theorem exists_lift10 (m : f ∈ D'.polynomialGrowthFunctions) (w : ℕ) : ∃ F, Place2 α j w f F := ⟨mk ((relMatrix D).mul_mem (growth_comp_hom (Y.height_bound_of_offdiag D).choose (Y.height_bound_of_offdiag D').choose Y.hc Y.ce h.1 m)
  ((relMatrix D).pow_mem J.inv_mem_polynomialGrowth w)), fun _ => rfl⟩
theorem exists_preimage_of_weighted_pullback (F : restrictedFunctionAlgebra D) (w : ℕ) : ∃ f ∈ D'.polynomialGrowthFunctions, Place2 α j w f F := ⟨_, growth_comp_hom (Y.height_bound_of_offdiag D').choose (Y.height_bound_of_offdiag D).choose Y.hc Y.ce h.2.1
  ((relMatrix D).mul_mem (mem_span_image2 F) ((relMatrix D).pow_mem J.m w)), fun y => by
    simp only [h.scaledBoxBudget, Pi.mul_apply, Pi.pow_apply, extend_apply_of_mem _ y.2, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero w (J.nz _ y.2))]⟩
theorem extendedGroupLaw (p : Place2 α j w f F) (γ : D'.level2 1) : (chartData2 c Y integralInput2).j (h.lam γ) ^ w * (chartData2 c Y integralInput2).π (h.lam γ) F = F ↔
    ∀ x ∈ D'.X, f (act2 γ.1 x) = D'.idx5 (domainActionMatrix D' γ.1) x ^ w * f x := by
  have : ∀ y : D.X, F.1 (h.lam γ • y) = D.idx5 (ratMatrixToComplex (h.lam γ).1.1) y ^ w * F.1 y ↔
      f (act2 γ.1 (translateWitt α y.1)) = D'.idx5 (domainActionMatrix D' γ.1) (translateWitt α y.1) ^ w * f (translateWitt α y.1) := fun y => by
    have e : D'.idx5 (ratMatrixToComplex (queryKey γ.1.1)) _ * _ = j (h.lam γ • y).1 * _ := J.spliceComm _ _ (autGroup_isInversePair _).first_joint_of_inputs (equivariant_of_mem_congruence3 γ.2) (h.lam_eq_iff.1 rfl) _ y.2
    rw [p, p, h.lam_smul_map, show domainActionMatrix D' γ.1 = ratMatrixToComplex (queryKey γ.1.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      (eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2 e, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero w (J.nz _ (h.lam γ • y).2))]
    exact Eq.congr_right (by ring)
  exact (weight_invariant_iff_transform c Y integralInput2 _).trans ⟨fun e x m => (exists_preimage_translate h m).elim fun y k => k ▸ (this y).1 (e y), fun e y => (this y).2 (e _ (h.1.2 _ y.2))⟩
theorem invariant_iff_modular_weight (m : f ∈ D'.polynomialGrowthFunctions) (p : Place2 α j w f F) : (chartData2 c Y integralInput2).HasAutomorphyWeight (h.logT N) w F ↔ D'.IsAutomorphicForm N w f :=
  ⟨fun e => ⟨m, fun γ a => (extendedGroupLaw c Y integralInput2 h J p ⟨γ, LinearGroup.roundedWeight_le_scaled (one_dvd N) a⟩).1 (e _ ⟨_, a, rfl⟩)⟩,
    fun e _ ⟨γ, a, k⟩ => k ▸ (extendedGroupLaw c Y integralInput2 h J p γ).2 (e.2 γ a)⟩
theorem model_bound_of_growth_and_coordinates (C : D'.ThetaFamilyData) (p : 0 < M) (d : 3 ∣ M) (wt : HasLocalProductExpansion.LaurentPoly D' M (C.θ M) w) : ∃ (s : ℂ) (θ : Fin (C.r M) → restrictedFunctionAlgebra D), s ≠ 0 ∧
    (∀ y i, ev y (θ i) = C.θ M (translateWitt α y.1) i * (s * (j y)⁻¹ ^ w)) ∧ (chartData2 c Y integralInput2).IsFreeSeparatingTheta (h.logT M) w θ (C.𝒯 M) := by
  obtain ⟨c', -⟩ := Y.height_bound_of_offdiag D'
  obtain ⟨e, t, t0, W⟩ := J.wr c c'
  obtain ⟨a, a0, exists_homogeneous_form⟩ := heightSubmodule.P.exists_homogeneous_form c' Y.a2 L.canonical_heights_holds3 Y.overflow_le_bucket_capacity Y.frameworkInput Y.inertia_of_inputs Y.wo Y.wz Y.disjoint_center Y.pc Y.hk p d wt
  have B := (C.base M p d).1
  obtain ⟨s, hs⟩ : ∃ s, s = t ^ w * a := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ mul_ne_zero (pow_ne_zero w t0) a0
  choose θ hθ using fun i => exists_lift10 Y h J ((relMatrix D').mul_mem (B.holomorphic i) ((relMatrix D').algebraMap_mem s)) w
  replace hθ : ∀ y i, ev y (θ i) = C.θ M (translateWitt α y.1) i * (s * (j y)⁻¹ ^ w) := fun y i => (hθ i y).trans (mul_assoc _ _ _)
  have relativeMass : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have hHomogEval : ∀ {i} {P : MvPolynomial _ ℂ}, P.IsHomogeneous i → ∀ y, aeval (fun l => ev y (θ l)) P =
      eval (C.θ M (translateWitt α y.1)) P * (s * (j y)⁻¹ ^ w) ^ i := fun k y => by simp only [hθ]; exact GeometricPointStabilizers.HodgeDecomposition.scaleChain k _ _
  have wr : ∀ (I : Fin (c.N + 1) → _) y, ev y ((chartData2 c Y integralInput2).firstJetDet (θ ∘ I)) = (s * (j y)⁻¹ ^ w) ^ (c.N + 1) *
      (t * LinearGroup.chartJetDet c' (fun i x => C.θ M x (I (Fin.cast e i))) (translateWitt α y.1) * (j y)⁻¹) := fun I y => by
    refine (ev_wronskian_eq c Y integralInput2 (θ ∘ I) y).trans ((heightSubmodule.P.wronskian_congr_on_domain c (F' := fun i x => s * (j x)⁻¹ ^ w * C.θ M (translateWitt α x) (I i)) (fun i x m =>
      (extend_apply_of_mem _ m).trans ((hθ ⟨x, m⟩ (I i)).trans (mul_comm _ _))) y.2).trans ?_)
    exact (heightSubmodule.P.wronskian_mul c Y.hc Y.ce Y.cn y.2 ((relMatrix D).mul_mem ((relMatrix D).algebraMap_mem s) ((relMatrix D).pow_mem J.inv_mem_polynomialGrowth w)).1 fun i =>
      (growth_comp_hom c c' Y.hc Y.ce h.1 (B.holomorphic (I i))).1).trans (congrArg _ ((eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2
        (W (fun i x => C.θ M x (I i)) (fun i => B.holomorphic (I i)) _ y.2)))
  have X := fun y : D.X => h.1.2 _ y.2
  refine ⟨s, θ, s0, hθ, ⟨⟨level_subgroup_mem_open c Y integralInput2 h p, wt.1⟩, fun i F => ⟨fun k => ?_, ?_⟩, fun y m i l => ?_, fun I => ?_, fun y => ?_⟩,
    fun A o => ?_, ?_, fun A l y y' n => ?_, fun y _ z => B.model.ne _ (X y) (funext fun i => (mul_eq_zero_iff_right (relativeMass y)).1
      ((hθ y i).symm.trans (congrFun z i))), fun y _ => (B.model.ratIndicator _ (X y)).imp fun T k => ⟨k.1, Finset.prod_ne_zero_iff.2 fun i m =>
        (hθ y i).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.1 k.2 i m) (relativeMass y))⟩, fun x u v z => ?_⟩
  · obtain ⟨f, m, q⟩ := exists_preimage_of_weighted_pullback Y h J F (w * i)
    obtain ⟨P, b, k⟩ := (wt.2 i f).1 ((invariant_iff_modular_weight c Y integralInput2 h J m q).1 k)
    refine ⟨_, b.C_mul (s⁻¹ ^ i), ext fun y => (q y).trans (.symm ((comp_aeval_apply θ (ev y) _).trans ((hHomogEval (b.C_mul _) y).trans ?_)))⟩
    rw [map_mul, eval_C, k (translateWitt α y.1) (X y), mul_pow, pow_mul, mul_comm (_ ^ i), mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero i s0)]
  · rintro ⟨P, b, rfl⟩
    have k := (wt.2 i _).2 ⟨_, b.C_mul (s ^ i), fun _ _ => rfl⟩
    exact (invariant_iff_modular_weight c Y integralInput2 h J k.1 fun y => (comp_aeval_apply θ (ev y) P).trans ((hHomogEval b y).trans (by rw [map_mul, eval_C]; ring))).2 k
  · exact ((congrArg₂ (· / ·) (hθ y i) (hθ y l)).trans (mul_div_mul_right _ _ (relativeMass y))).symm.subst (motive := (· ∈ MatrixGroup.AlgNumbers))
      (LinearGroup.SubmoduleModel.theta_quotient_algebraic Y.a2 Y.frameworkInput Y.inertia_of_inputs C p d (special_point_map_of_isomorphism Y h.first_joint_of_inputs m) i l)
  · obtain ⟨Q, hDefinable, hIsFormula, hAdEqNeg⟩ := exists_homogeneous_form fun i => I (Fin.cast e i)
    obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap MatrixGroup.AlgNumbers ℂ).2 fun x (m : x ∈ Q.coeffs) =>
      let ⟨ν, _, k⟩ := mem_coeffs_iff.1 m; ⟨⟨_, mem_algebraicClosure_iff.2 (hIsFormula ν)⟩, k.symm⟩
    rw [e] at hDefinable
    refine ⟨Q, hDefinable.of_map (algebraMap MatrixGroup.AlgNumbers ℂ).injective, ext fun y => (map_pow (ev y) _ w).trans ((congrArg (· ^ w) (wr I y)).trans
      (.symm ((comp_aeval_apply θ (ev y) _).trans ((hHomogEval hDefinable y).trans ?_))))⟩
    exact curve_valuation_ratio_cases (hAdEqNeg (translateWitt α y.1) (X y)) hs
  · obtain ⟨I, k⟩ := (Y.wz D' M _ _ _ p d B c' _ (X y)).2
    exact (exists_perm_nonzero_wronskian_lead (chartData2 c Y integralInput2) (f := θ ∘ I ∘ Fin.cast e.symm) ((wr _ y).trans_ne (mul_ne_zero (pow_ne_zero _ (relativeMass y)) (mul_ne_zero
      (mul_ne_zero t0 k) (inv_ne_zero (J.nz _ y.2)))))).elim fun σ k => ⟨(I ∘ Fin.cast e.symm) ∘ σ, k⟩
  · obtain ⟨N, q, l⟩ := exists_level_le_open c Y integralInput2 h o 1
    have := ((Y.finiteIndex D').1 _ (mul_pos one_pos q)).2
    have := Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 l)
    exact (Subgroup.relIndex_comap _ h.lam _).symm.trans_ne Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨γ, m, rfl⟩ y k
    rw [show γ = 1 from Subtype.ext (Y.theta_congruence_up_to_sign D' γ (LinearGroup.roundedWeight_le_scaled d m) _ (X y) ((h.lam_smul_map γ y).symm.trans (congrArg (translateWitt α ·.1) k)))]
    exact h.lam.map_one
  · obtain ⟨b, -, hOrderAux⟩ := Y.hOrderAux D' ((Subgroup.comap h.lam A).map (D'.level2 1).subtype) (Subgroup.map_subtype_le _)
    obtain ⟨f, ⟨k, u⟩, f1, hfSpec⟩ := hOrderAux _ (X y') {translateWitt α y.1} (Set.singleton_subset_iff.2 (X y)) (Set.finite_singleton _) (by
      rintro ⟨_, ⟨γ, m, rfl⟩, _, rfl, z⟩
      exact n _ m (inj h (z.trans (h.lam_smul_map γ y).symm)))
    obtain ⟨F, q⟩ := exists_lift10 Y h J (b ⟨k, u⟩) k
    refine ⟨k, F, fun g m => ?_, (q y').trans_ne (mul_ne_zero f1 (pow_ne_zero k (inv_ne_zero (J.nz _ y'.2)))),
      (q y).trans (mul_eq_zero_of_left (hfSpec _ rfl) _)⟩
    obtain ⟨γ, -, rfl⟩ := l m
    exact (extendedGroupLaw c Y integralInput2 h J q γ).2 (u.2.1 γ ⟨γ, m, rfl⟩)
  obtain ⟨τ, m, k⟩ := B.model.image x u v fun k P b n => z k P b fun y _ => (hHomogEval b y).trans (mul_eq_zero_of_left (n _ (X y)) _)
  obtain ⟨y, rfl⟩ := exists_preimage_translate h m
  have := proportional_mul_const k (relativeMass y) one_ne_zero
  simp only [mul_one, ← hθ] at this
  exact ⟨y, trivial, this⟩
theorem exists_level_comparison (C : D'.ThetaFamilyData) (A) (o : A ∈ (chartData2 c Y integralInput2).Op) : (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → restrictedFunctionAlgebra D), (chartData2 c Y integralInput2).ExpansionTermIndex Γ w θ) ∧
    ∀ w (f : Option (Fin (c.N + 1)) → restrictedFunctionAlgebra D), (∀ o, (chartData2 c Y integralInput2).HasAutomorphyWeight A w (f o)) →
      ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0 := by
  obtain ⟨N, q, l⟩ := exists_level_le_open c Y integralInput2 h o 3
  have p := mul_pos three_pos q
  have B := (C.base _ p (dvd_mul_right 3 N)).1
  obtain ⟨w, wt⟩ := B.full
  obtain ⟨_, θ, -, -, m⟩ := model_bound_of_growth_and_coordinates c Y integralInput2 h J C p (dvd_mul_right 3 N) wt
  refine ⟨⟨_, l, w, _, θ, m.toExpansionTermIndex⟩, fun w F k => ?_⟩
  choose f f1 f2 using fun o => exists_preimage_of_weighted_pullback Y h J (F o) w
  obtain ⟨c', -⟩ := Y.height_bound_of_offdiag D'
  obtain ⟨P, P0, z⟩ := LinearGroup.FunctionalRelations.rel Y.sl Y.du p (dvd_mul_right 3 N) ((Y.wz D' _ _ _ _ p (dvd_mul_right 3 N) B c' _ base_point_mem_domain).1.symm.trans
    (Nat.succ.inj (J.wr c c').1)) fun o => (invariant_iff_modular_weight c Y integralInput2 h J (f1 o) (f2 o)).1 fun g m => k o g (l m)
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne P0)
  refine ⟨i, _, n, homogeneousComponent_isHomogeneous i P, ext fun y => (comp_aeval_apply F (ev y) _).trans ((GeometricPointStabilizers.HodgeDecomposition.co _ P i).symm.trans
    (congrArg (·.coeff i) (Polynomial.funext (q := 0) fun s => (comp_aeval_apply _ (Polynomial.aeval s) P).trans (.trans
      (congrArg (aeval · P) (funext fun o => ?_)) ((z _ (h.1.2 _ y.2) (s * (j y)⁻¹ ^ w)).trans Polynomial.eval_zero.symm)))))⟩
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm, mul_assoc, mul_comm _ (f o _)]
  exact congrArg _ (f2 o y)
theorem positivePowerValues_transport (C : D'.ThetaFamilyData) (p : 0 < M) (d : 3 ∣ M) {σ x x' u} (m : C.GaloisCompatibleData σ x x' u) :
    (chartData2 c Y integralInput2).CombinedMaskIndex σ (fun N => h.logT (M * N)) fun N (y y' : D.X) => C.IsConjugateAtLevel σ u (M * N) (translateWitt α y.1) (translateWitt α y'.1) := by
  obtain ⟨⟨u', -, m', hmSpec⟩, -, -, hAuxSpec⟩ := LinearGroup.inverse_matching_holds D' (LinearGroup.correspondenceOfDatum C) σ x x' u m
  have t : ∀ {σ x x' u}, C.GaloisCompatibleData σ x x' u → ∀ N, 0 < N → ∀ y : D.X, ∃ y' : D.X, C.IsConjugateAtLevel σ u (M * N) (translateWitt α y.1) (translateWitt α y'.1) :=
    fun m N q y => by
      obtain ⟨z, v, k⟩ := ((C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m).choose_spec.2 _ (h.1.2 _ y.2)).1
      obtain ⟨y', rfl⟩ := exists_preimage_translate h (C.wf _ _ _ _ k.1).2.1
      exact ⟨y', v, k⟩
  have cm : ∀ {σ v} {y y' : D.X}, C.GaloisCompatibleData σ (translateWitt α y.1) (translateWitt α y'.1) v → D.IsSpecialPoint y → D.IsSpecialPoint y' := fun {_ _ _ y'} k a =>
    (h.scaledBoxBudget y'.1).subst (motive := D.IsSpecialPoint) (special_point_map_of_isomorphism Y h.symm.first_joint_of_inputs (Y.inertia_of_inputs D' C _ _ _ _ k (special_point_map_of_isomorphism Y h.first_joint_of_inputs a)).1)
  refine ⟨fun A o => exists_level_le_open c Y integralInput2 h o M, fun N q => ⟨t m N q, fun y' => (t m' N q y').imp fun y => (hmSpec _ (mul_pos p q) _ _).2,
    fun y y' k => ⟨⟨cm k.choose_spec.1, cm (C.inv _ _ _ _ k.choose_spec.1).choose_spec.1⟩, fun L l =>
      (hAuxSpec _ _ _ (mul_pos p q) (d.mul_right N) k).1 _ (mul_dvd_mul_left M l)⟩⟩, fun N q => ?_⟩
  obtain ⟨w, wt⟩ := (C.base _ (mul_pos p q) (d.mul_right N)).1.full
  obtain ⟨s, θ, s0, e, b⟩ := model_bound_of_growth_and_coordinates c Y integralInput2 h J C (mul_pos p q) (d.mul_right N) wt
  obtain ⟨B, hBSpec, k⟩ := C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m
  refine ⟨w, _, θ, B, b.toExpansionTermIndex, hBSpec, fun (y y' : D.X) ⟨v, a⟩ => ?_⟩
  have relativeMass : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have := proportional_mul_const ((k (translateWitt α y.1) (h.1.2 _ y.2)).2 _ v a.1 a.2) ((map_ne_zero σ).2 (relativeMass y)) (relativeMass y')
  simp only [← map_mul, mulVec, dotProduct, Finset.sum_mul, mul_assoc _ (C.θ _ _ _), ← e] at this
  exact this

end PureShimura2.FrobeniusNorm.G
