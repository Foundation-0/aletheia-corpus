/- Reading edition
Transfers points, arithmetic lifts and automorphic forms between an abstract graded model
and a symmetric domain, proving equivariance, surjectivity, injectivity of lifts and a
correspondence of homogeneous forms up to a factor.
-/

import P.PureShimura.R.ResidueCongruenceAndInvariantForms
import P.PureShimura.M.ModelProjectionAndGaloisLift
import P.PureShimura.Z.ZariskiClosureOfThetaImages
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusNorm.B
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel MvPolynomial PureShimura2.isBoundedMeasurable2
open PureShimura2.DerivationTools (exists_product_expansion aeval_mul_const_of_homogeneous hVertical)
open normProduct (IsBoundedIsogeny translateWitt queryKey ratMatrixToComplex)
open EntrywiseAnalyticAt.P (relMatrix)
variable {T : AuxiliaryBounds} {D D' : Datum2} {o : TorsionExponents T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.ThetaFamilyData} {m : T.termModel} {x x' : T.X} {g : T.G}
  {γ : IntGL D'.n} {d M N a : ℕ} {A : Subgroup T.G} {κ : Type}

def IsPowerProductForm (ξ : (Fin (a + 1) → κ) → ℂ) (θ : κ → ℂ) : Prop := ∃ s ≠ 0, ∀ I, ξ I = s * ∏ l, θ (I l)
theorem IsPowerProductForm.discriminant_ne_zero_of_adjoint {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : IsPowerProductForm ξ θ) (i) : ξ (fun _ => i) ≠ 0 ↔ θ i ≠ 0 := by
  obtain ⟨s, n, e⟩ := h; simp [e, n]
theorem IsPowerProductForm.eq {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : IsPowerProductForm ξ θ) {i} (n : θ i ≠ 0) (I) : ξ I = ξ (fun _ => i) * ∏ l, θ (I l) / θ i := by
  obtain ⟨s, -, e⟩ := h
  rw [e, e, mul_assoc, ← Finset.prod_mul_distrib]; simp only [mul_div_cancel₀ _ n]
theorem packed_of_product_form {e : m.κ ≃ (Fin (a + 1) → κ)} {θ : κ → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) :
    IsPowerProductForm (fun I => T.ev x (m.z (e.symm I))) θ :=
  h.imp fun _ q => ⟨fun z => let ⟨i, n⟩ := m.exists_ev_ne_zero x; n (by rw [q, z, zero_mul]), fun I => (q _).trans (by rw [e.apply_symm_apply])⟩
theorem proj_mem2 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem pointToModel_equivariant (h : α * o.mat g = queryKey γ.1 * α) (x : T.X) : point2 o α (g • x) = act2 γ (point2 o α x) := (pointToModel_smul_of_intertwine h x).trans (mulVec_castInt_eq _ _)
theorem exists_factor_vanishing3 (overflow_le_bucket_capacity : F.SpecialLieStructure) {ι : Type} (s : Finset ι) (f : ι → Vec2 D.n ℝ → ℂ) (h : ∀ i, f i ∈ relMatrix D) (z : ∀ y ∈ D.X, ∏ i ∈ s, f i y = 0) :
    ∃ i, ∀ y ∈ D.X, f i y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z _ EntrywiseAnalyticAt.P.base_point_mem_domain
  | insert i s n ih =>
    exact ((LinearGroup.ThetaProductConstruction.orbit_top_eq_domain D.y₀ ▸ (overflow_le_bucket_capacity D ⊤ _ (LinearGroup.ThetaProductConstruction.top_normal_of_mem EntrywiseAnalyticAt.P.base_point_mem_domain)).2.2.2.2.2.2.2.1) _ _ (h i).1 (prod_mem fun i (_ : i ∈ s) => h i).1
      fun y k => by rw [← z y k, Finset.prod_insert n, Finset.prod_apply]).elim (⟨i, ·⟩) fun q => ih fun y k => by rw [← q y k, Finset.prod_apply]
theorem vanish_of_special_vanishing (frameworkInput : F.SpecialPointCountabilityAndDensity) (hx : HasLocalProductExpansion.HolomorphicFunctionAxioms) {f} (h : f ∈ relMatrix D) (z : ∀ y, D.IsSpecialPoint y → f y = 0) : ∀ y ∈ D.X, f y = 0 := fun y k =>
  isClosed_singleton.closure_subset_iff.2 (Set.forall_mem_image.2 fun _ q => z _ q.2) (((((hx D).2.1 f h.1).1 y k).mono fun _ q =>
    q.2.1).mem_closure_image ((frameworkInput D).2.2 ⊤ y ⟨k, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩))
variable (h : IsBoundedIsogeny D D' d α)
include h
theorem pointToModel_mem2 (x : T.X) : point2 o α x ∈ D'.X := h.2.1.2 _ (proj_mem2 x)
theorem pointToModel_surjective (o : TorsionExponents T D) {y} (k : y ∈ D'.X) : ∃ x, point2 o α x = y := by
  obtain ⟨β, hb, -, b⟩ := exists_inverse_denomIso h
  exact (o.im.1.ge (hb.2.1.2 y k)).imp fun x q => (congrArg (translateWitt α) q).trans ((rational_action_mul α β y).symm.trans (by rw [b, rational_action_one]))
theorem exists_unit_smul_of_pointToModel_eq (q : point2 o α x = point2 o α x') : ∃ s : ℂˣ, x' = s • x := by
  obtain ⟨β, -, b, -⟩ := exists_inverse_denomIso h
  exact (o.im.2 _ _).1 (by simpa only [point2, ← rational_action_mul, b, rational_action_one] using congrArg (translateWitt β) q)
theorem lift (o : TorsionExponents T D) (k : γ ∈ D'.level2 M) : ∃ g, α * o.mat g = queryKey γ.1 * α := by
  obtain ⟨β, hb, -, b⟩ := exists_inverse_denomIso h
  exact ((o.inj.2 _).2 (isogeny_trans (isogeny_trans h (exists_denomIso_of_mem_congruence k).choose_spec).choose_spec hb)).imp fun g q => by
    rw [q, ← Matrix.mul_assoc, b, Matrix.one_mul]
theorem arith_lift_injective {γ' : IntGL D'.n} (e : queryKey γ.1 * α = queryKey γ'.1 * α) : γ = γ' := by
  obtain ⟨β, -, -, b⟩ := exists_inverse_denomIso h
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by simpa only [Matrix.mul_assoc, b, Matrix.mul_one] using congrArg (· * β) e))
theorem mem_op_of_lift (p : 0 < N) (l : GradingRep o α N A) : A ∈ T.Op :=
  let ⟨M, a, _, b⟩ := (LinearGroup.SubmoduleModel.mul_eq_smul_one_of_reverse D D' α (equivariantBasisChange_of_height h)).2 N p
  (o.op A).2 ⟨M, a, fun g γ k q => (l g).2 ((b γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩)⟩
theorem exists_preimage_algebraic (p : 0 < M) (t : 3 ∣ M) (is : Is o α C M m) {y} (k : y ∈ D'.X) (r : ∀ i j, C.θ M y i / C.θ M y j ∈ AlgNumbers) :
    ∃ x, point2 o α x = y ∧ m.CoordinatesIn AlgNumbers x := by
  obtain ⟨x, rfl⟩ := pointToModel_surjective h o k
  obtain ⟨a, e, v, -⟩ := is.hVertical
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne _ k)
  have n' := ((packed_of_product_form (v x)).discriminant_ne_zero_of_adjoint j).2 n
  refine ⟨(Units.mk0 _ n')⁻¹ • x, pointToModel_units_smul _ _, e.symm.surjective.forall.2 fun I => ?_⟩
  rw [ev_smul_z, (packed_of_product_form (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']
  exact prod_mem fun k _ => r _ _
theorem exists_form_correspondence (component_bounds_assembly : ComponentBoundsAssembly) (m : T.termModel) (p : 0 < M) (l : GradingRep o α M A) : ∃ μ : T.X → ℂ, (∀ x, μ x ≠ 0) ∧ ∀ n,
    (∀ f ∈ T.fixedPoints A, T.extendedDegree n f → ∃ G, D'.IsAutomorphicForm M (T.k * n) G ∧ ∀ x, T.ev x f = μ x ^ n * G (point2 o α x)) ∧ ∀ G, D'.IsAutomorphicForm M (T.k * n) G →
      ∀ Λ : ℂ →ₗ[AlgNumbers] AlgNumbers, ∃ f ∈ T.fixedPoints A, T.extendedDegree n f ∧ ∀ x, m.CoordinatesIn AlgNumbers x → T.ev x f = Λ (μ x ^ n * G (point2 o α x)) := by
  obtain ⟨β, hb, b1, -⟩ := exists_inverse_denomIso h
  obtain ⟨j, hFirstCond, hSum, hCubic, -, hEstimate, hMulAux, -⟩ := component_bounds_assembly D D' d α h
  obtain ⟨-, -, -, -, -, hEstimate2, -⟩ := component_bounds_assembly D' D d β hb
  obtain ⟨N, p', q⟩ := (o.op A).1 (mem_op_of_lift h p l)
  choose τ e using fun x => (o.im.2 _ x).1 (o.sc _ (proj_mem2 x)).1
  have ev : ∀ {n f}, T.extendedDegree n f → ∀ x, T.ev x f = (τ x).1 ^ n * T.ev (o.sec (o.pr x)) f := fun k x => (congrArg (T.ev · _) (e x)).trans (k _ _)
  have zc : ∀ {n} (γ : IntGL n), ratMatrixToComplex (queryKey γ.1) = γ.1.map Int.cast := fun γ => Matrix.ext fun _ _ => Rat.cast_intCast _
  replace hMulAux := fun g γ (k : γ ∈ D'.level2 M) => hMulAux (o.mat g) (queryKey γ.1) (equivariantBasisChange_of_height ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec) (equivariantBasisChange_of_height (exists_denomIso_of_mem_congruence k).choose_spec)
  have mu : ∀ g, ∀ γ ∈ D'.level2 M, α * o.mat g = queryKey γ.1 * α → ∀ x, τ x / j (o.pr x) ^ T.k =
      τ (g • x) / j (o.pr (g • x)) ^ T.k * D'.idx5 (γ.1.map Int.cast) (point2 o α x) ^ T.k := fun g γ k r x => by
    obtain ⟨s, s1, s2⟩ := (o.sc _ (proj_mem2 x)).2 g
    have : (τ x)⁻¹ * (τ (g • x) * s) = 1 := unit_eq_one_of_coords_fixed (m := m) (x := g • o.sec (o.pr x)) fun i => by
      rw [mul_smul, mul_smul, ← s1, ← o.eqv, ← e, ← T.stabilizer_proj_eq_of_cond_indep, ← eq_inv_smul_iff.2 (e x).symm]
    rw [inv_mul_eq_one.1 this, Units.val_mul, s2, ← zc, point2, eq_div_of_mul_eq (hCubic _ (proj_mem2 x)) (hMulAux g γ k r _ (proj_mem2 x)), ← o.eqv]
    have := hCubic _ (proj_mem2 (o := o) (g • x))
    rw [div_pow, mul_pow]; field_simp
  have n0 : ∀ x, τ x / j (o.pr x) ^ T.k ≠ 0 := fun x => div_ne_zero (τ x).ne_zero (pow_ne_zero _ (hCubic _ (proj_mem2 x)))
  refine ⟨_, n0, fun n => ⟨fun f k dg => ?_, fun G k Λ => ?_⟩⟩
  · have e : ∀ x, T.ev x f = (τ x / j (o.pr x) ^ T.k) ^ n * (T.ev (o.sec (translateWitt β (point2 o α x))) f * j (translateWitt β (point2 o α x)) ^ (T.k * n)) := fun x => by
      have := hCubic _ (proj_mem2 (o := o) x)
      rw [point2, ← rational_action_mul, b1, rational_action_one, ev dg x, div_pow, pow_mul]; field_simp
    refine ⟨_, ⟨hEstimate2 _ ((relMatrix D).mul_mem ((o.coordForm N n (fun y => T.ev (o.sec y) f) p').2 ⟨1, fun _ => 1, fun _ => f, fun _ =>
      ⟨dg, fun a γ s t => k a (q a γ s t)⟩, by simp⟩).1 ((relMatrix D).pow_mem hFirstCond (T.k * n))), fun γ s y t => ?_⟩, e⟩
    obtain ⟨x, rfl⟩ := pointToModel_surjective h o t
    obtain ⟨g, r⟩ := lift h o s
    refine mul_left_cancel₀ (pow_ne_zero n (n0 (g • x))) ?_
    rw [← pointToModel_equivariant r, ← mul_assoc _ (_ ^ _), pow_mul (D'.idx5 _ _), ← mul_pow, ← mu g γ s r]
    exact (e _).symm.trans ((ev_smul_of_invariant2 k ((l g).2 ⟨γ, s, r⟩) x).trans (e x))
  · obtain ⟨r, c, g, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := (o.coordForm N n _ p').1 ⟨(relMatrix D).mul_mem (hEstimate G k.1) ((relMatrix D).pow_mem hSum (T.k * n)), fun γ s y t => by
      obtain ⟨g, r⟩ := (o.inj.2 _).2 (exists_denomIso_of_mem_congruence s)
      obtain ⟨γ', s', r'⟩ := (l g).1 (q g γ s r)
      obtain ⟨x, rfl⟩ := o.im.1.ge t
      have a := hMulAux g γ' s' r' _ t
      have b := k.2 γ' s' _ (pointToModel_mem2 (o := o) h x)
      have c := hCubic _ (proj_mem2 (o := o) (g • x))
      rw [← pointToModel_equivariant r', ← zc, point2, point2, eq_div_of_mul_eq (hCubic _ t) a] at b
      rw [← zc, ← mulVec_castInt_eq, show queryKey γ.1 = o.mat g from r.symm, show LinearGroup.queryKey γ.1 = o.mat g from r.symm]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, ← o.eqv, b, div_pow, mul_pow, inv_pow]; field_simp⟩
    have e : ∀ x, (τ x / j (o.pr x) ^ T.k) ^ n * G (point2 o α x) = ∑ i, c i * T.ev x (g i) := fun x => by
      simp only [fun i => ev (one_le_I_two i).1 x, mul_left_comm (c _), ← Finset.mul_sum, ← alpha_add_three_le_two_pow_I_two _ (proj_mem2 x), Pi.mul_apply, Pi.pow_apply,
        Pi.inv_apply, point2, pow_mul]; ring
    refine ⟨_, projected_combination_invariant e (fun a s x => ?_) Λ, homogeneous_sum_smul _ fun i => (one_le_I_two i).1, fun x t => ?_⟩
    · obtain ⟨γ, s, r⟩ := (l a).1 s
      rw [pointToModel_equivariant r, k.2 γ s _ (pointToModel_mem2 h x), mu a γ s r x, mul_pow, pow_mul, mul_assoc]
    · rw [e, map_sum, map_sum, AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, mul_comm (c i)]
      exact (mul_comm _ _).trans (congrArg Subtype.val (Λ.map_smul ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_ev t (g i))⟩ (c i))).symm
omit h
theorem frobenius_norm_assembly (idealUnit : Siegel2.F.GaloisTransitivity) (overflow_le_bucket_capacity : F.SpecialLieStructure) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (hx : HasLocalProductExpansion.HolomorphicFunctionAxioms) (component_bounds_assembly : ComponentBoundsAssembly) : ModularFormStatement := by
  classical
  rintro T D D' o α C M₀ m M w ⟨d, h⟩ p₀ t₀ is p t wt A l
  obtain ⟨μ, hMuProp, mu⟩ := exists_form_correspondence h component_bounds_assembly m p l
  let v : Vec2 D'.n ℝ → (Fin T.k → Fin (C.r M)) → ℂ := fun y I => ∏ i, C.θ M y (I i)
  have coordForm : ∀ I, D'.IsAutomorphicForm M (T.k * w) (v · I) := fun I => mul_comm w _ ▸ (wt.2 _ _).2 ⟨_, isHomogeneous_prod_X2 ℂ I, fun y _ => by simp [v]⟩
  have v0 : ∀ y ∈ D'.X, ∃ J, v y J ≠ 0 ∧ (D'.IsSpecialPoint y → ∀ I, v y I / v y J ∈ AlgNumbers) := fun y k =>
    let ⟨i, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne y k)
    ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => n, fun c I => Finset.prod_div_distrib (G := ℂ) _ _ ▸
      prod_mem fun _ _ => LinearGroup.SubmoduleModel.theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C p t c _ _⟩
  have hRootBound := fun y (c : D'.IsSpecialPoint y) => exists_preimage_algebraic h p₀ t₀ is c.1 (LinearGroup.SubmoduleModel.theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C p₀ t₀ c)
  obtain ⟨y₀, c₀⟩ : ∃ y, D'.IsSpecialPoint y := by_contra fun n =>
    one_ne_zero (vanish_of_special_vanishing frameworkInput hx (one_mem (relMatrix D')) (fun y c => (n ⟨y, c⟩).elim) _ EntrywiseAnalyticAt.P.base_point_mem_domain)
  obtain ⟨x₀, rfl, r₀⟩ := hRootBound y₀ c₀
  obtain ⟨I₀, n₀, -⟩ := v0 _ c₀.1
  obtain ⟨Λ, n₁⟩ := Module.Projective.exists_dual_ne_zero AlgNumbers (mul_ne_zero (pow_ne_zero w (hMuProp x₀)) n₀)
  choose b b1 b2 first_index_card_le_two_pow_T using fun I => (mu w).2 _ (coordForm I) Λ
  choose G hOneLe11 G2 using fun I => (mu w).1 _ (b1 I) (b2 I)
  have par : ∀ I J, ∀ y ∈ D'.X, G I y * v y J - G J y * v y I = 0 := fun I J => vanish_of_special_vanishing frameworkInput hx
    (sub_mem ((relMatrix D').mul_mem (hOneLe11 I).1 (coordForm J).1) ((relMatrix D').mul_mem (hOneLe11 J).1 (coordForm I).1)) fun y c => by
      obtain ⟨x, rfl, r⟩ := hRootBound y c
      obtain ⟨K, n, q⟩ := v0 _ c.1
      have e : ∀ I, μ x ^ w * G I (point2 o α x) = v (point2 o α x) I / v (point2 o α x) K * Λ (μ x ^ w * v (point2 o α x) K) := fun I => by
        rw [← G2, first_index_card_le_two_pow_T I x r]
        refine (congrArg (fun s => (Λ s).1) ?_).trans (congrArg Subtype.val (Λ.map_smul ⟨_, q c I⟩ _))
        change _ = _ / _ * _
        field_simp
      refine mul_left_cancel₀ (pow_ne_zero w (hMuProp x)) ?_
      simp only [Pi.sub_apply, Pi.mul_apply, mul_sub, ← mul_assoc, e]; ring
  choose a ha using fun I => show ∃ a : _ → ℂ, ∀ y ∈ D'.X, a ⬝ᵥ v y = G I y by
    obtain ⟨P, k, e⟩ := (wt.2 _ _).1 (mul_comm w _ ▸ hOneLe11 I)
    obtain ⟨ι, _, c, J, rfl⟩ := exists_product_expansion k
    exact ⟨∑ i, Pi.single (J i) (c i), fun y q => by simp [e y q, sum_dotProduct, v]⟩
  obtain ⟨s, hs⟩ : ∃ s, ∀ I, ∀ y ∈ D'.X, G I y - s * v y I = 0 := by_contra fun n => by
    choose I hI using fun s => not_forall.1 (not_exists.1 n s)
    obtain ⟨s, q⟩ := exists_factor_vanishing3 overflow_le_bucket_capacity (Module.End.finite_hasEigenvalue (Matrix.of a).mulVecLin).toFinset _ (fun s =>
      sub_mem (hOneLe11 (I s)).1 ((relMatrix D').smul_mem (coordForm (I s)).1 s)) fun y k => by
        obtain ⟨J, n, -⟩ := v0 y k
        have e : ∀ I, G I y = G J y / v y J * v y I := fun I => by rw [div_mul_eq_mul_div, eq_div_iff n, ← sub_eq_zero, par I J y k]
        exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
          (_root_.funext fun I => (ha I y k).trans (e I)), fun z => n (congrFun z J)⟩)) (sub_eq_zero.2 (e _))
    exact hI s q
  have e : ∀ x I, T.ev x (b I) = v (point2 o α x) I * (s * μ x ^ w) := fun x I => by
    rw [G2, sub_eq_zero.1 (hs I _ (pointToModel_mem2 h x))]; ring
  have s0 : s ≠ 0 := fun z => n₁ (Subtype.ext ((first_index_card_le_two_pow_T I₀ x₀ r₀).symm.trans (by simp [e, z])))
  refine ⟨b, fun x => s * μ x ^ w, fun I => ⟨b2 I, b1 I, fun x => ⟨mul_ne_zero s0 (pow_ne_zero _ (hMuProp x)), (e x I).trans (mul_comm _ _)⟩⟩,
    fun j f k dg => ?_⟩
  obtain ⟨G, g1, g2⟩ := (mu _).1 f k dg
  obtain ⟨P, k, q⟩ := (wt.2 (j * T.k) G).1 (by rwa [← mul_assoc, mul_comm])
  obtain ⟨Q, k', q'⟩ := hVertical k
  have : (T.ev · f) = (s ^ j)⁻¹ • aeval (fun I x => T.ev x (b I)) Q := _root_.funext fun x => by
    simp only [Pi.smul_apply, aeval_apply_pointwise, e, aeval_mul_const_of_homogeneous k', g2, q _ (pointToModel_mem2 h x), v, q', smul_eq_mul, mul_pow, pow_mul, coe_aeval_eq_eval, aeval_eq_eval]
    field_simp
  obtain ⟨ι, _, c, J, rfl⟩ := exists_product_expansion k'
  obtain ⟨P, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := (Submodule.span_eq ((homogeneousSubmodule _ AlgNumbers j).map (aeval b).toLinearMap)).le (mem_span_algebraic_of_eval_span (f := f) (by
    rw [this, map_sum]
    refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, isHomogeneous_prod_X2 AlgNumbers (J i), rfl⟩, by ext x; simp⟩)))
  exact ⟨P, one_le_I_two, alpha_add_three_le_two_pow_I_two.symm⟩

end PureShimura2.FrobeniusNorm.B
