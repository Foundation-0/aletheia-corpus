/- Reading edition
Characterizes membership in unipotent slices, shows theta coordinates separate points up
to the orbit criterion, and combines these to prove the coordinate comparison statement.
-/

import P.Shimura.S.SegreCoordinatesAndFieldDefinedLoci
import P.Shimura.M.ModularActionOrbitBasics
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions
import P.PureShimura.P.PolynomialGrowthAutomorphicForms
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.M
open MvPolynomial PureShimura2 MixedShimura3.T MixedShimura3.L MixedDatum
open Finsupp (degree mapDomain)
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (Closed2 formsOver coordForm)
open MixedShimura2 (Over over_iff_exists_map over_X over_C eval_bind kerFixedField co)
open MixedShimura2.C (over_rename2 over_monomial_one normExponent eval_monomial_eq_mul weightCharacter co_ne_zero)
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}

theorem mem_unipotent_slice_iff (a : OptimalSubvarietyInputs) (hyPolar : ∀ S ∈ 𝔲, S.IsSymm) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x ↔ z.1 ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  obtain ⟨S, -, e⟩ := (MixedShimura2.C.generated_lie_orbit_eq_grid_translates a.l hyPolar h.1).le w
  have hTauEq : MixedShimura2.tau2 z.1 = MixedShimura2.tau2 x.1 := by rw [e]; ext i j; simp [MixedShimura2.tau2, MixedShimura2.idempotent_combination_mul]
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (paired_vector_apply_right i).symm.trans ((congrFun (sub_eq_zero.1 (real_span_bot.le u.2)) _).trans (paired_vector_apply_right i))
  · rw [show B.flipFirstBlock z = B.flipFirstBlock x from congrArg₂ (LinearGroup.prob B.e) (congrArg B.π hTauEq) e]; exact ⟨paired_point_mem_domain h, by simp⟩
theorem product_model_criterion (a : OptimalSubvarietyInputs) : ProductModelAndOrbitCriterion := fun _ => ⟨1, one_pos, fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(stateAt _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := proportional_of_segre_proportional p (tensor_ne_zero4 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (mem_unipotent_slice_iff a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    tensor_proportional2 ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (act2 δ) ((mem_unipotent_slice_iff a D.symm u).1 t).2)⟩)⟩⟩⟩

theorem closed_theta_of_closed_coordinates {A ι : Type} {X W : Set A} {K : Subfield ℂ} (a : OptimalSubvarietyInputs) (D : MixedShimura2.AsympMonotone g r M 𝔲) (t : A → CoordinateFamily (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ MixedShimura2.siegelBlockMatrices g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : Closed2 X (formsOver (fun p => htPos2 (co M (t p)) (ψ p)) K) W) :
    Closed2 X (formsOver (fun p => htPos2 (D.θ (t p)) (ψ p)) K) W := by
  classical
  obtain ⟨s, c⟩ := closed_iff_common_zero_locus.1 c
  refine segre_closed_of_scaled_vanishing (fun p m => ⟨D.model.ne _ (ht p m).1, (ht p m).2⟩) s fun p m u v u0 v0 h => c p m ?_
  rintro _ ⟨n, P, hP, o, rfl⟩ z
  refine (eval_eq_sum_coeff_mul_monomial _ _).trans ((Finset.sum_fiberwise_of_maps_to (fun d => Finset.mem_image_of_mem fun d =>
    weightCharacter 𝔲 (mapDomain Prod.fst d)) _).symm.trans (Finset.sum_eq_zero fun f hFMem => ?_))
  obtain ⟨δ, e, n0, hj⟩ := D.gen _ (ht p m).1 ((P.support.filter fun d => weightCharacter 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => MixedShimura2.C.isWeightCompatible_of_energy_eq (by rw [degree_map_domain, degree_map_domain, degree_eq_of_mem_support2 hP u.1, degree_eq_of_mem_support2 hP u'.1]) (u.2.trans u'.2.symm))
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 (D.model.ne _ (ht p m).1)).nonempty
  choose! j hj using hj
  have e1 : ∀ q (u v : ℂ), eval (Sum.elim (u • D.θ (t q)) (v • ψ q)) (∑ d ∈ P.support with weightCharacter 𝔲 (mapDomain Prod.fst d) = f,
      C (P.coeff d) * (∏ i, .X (.inl (j (mapDomain Prod.fst d) i))) * rename Sum.inr (monomial (mapDomain Prod.snd d) 1)) =
      u ^ e * v ^ n * normExponent (co M (t q)) δ * ∑ d ∈ P.support with weightCharacter 𝔲 (mapDomain Prod.fst d) = f,
        P.coeff d * normExponent (htPos2 (co M (t q)) (ψ q)) d := fun q u v => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d w => ?_
    have : ∏ i, D.θ (t q) (j (mapDomain Prod.fst d) i) = normExponent (co M (t q)) (mapDomain Prod.fst d) * normExponent (co M (t q)) δ := by
      rw [← MixedShimura2.C.monomial_add3, hj _ (Finset.mem_image_of_mem _ w), MixedShimura2.C.monomial_finset_sum]; rfl
    rw [map_mul, map_mul, eval_C, map_prod, eval_rename, eval_monomial_eq_mul, Sum.elim_comp_inr, MixedShimura2.C.monomial_smul_eq_pow_degree, degree_map_domain,
      degree_eq_of_mem_support2 hP (Finset.mem_filter.1 w).1, monomial_tensor]
    simp only [eval_X, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const, this]
    ring
  refine (mul_eq_zero.1 ((e1 p u v).symm.trans (h _ (over_finset_sum fun d _ => ((over_C (o d)).mul (over_finset_prod fun _ _ => over_X _ _)).mul
    (over_rename2 (over_monomial_one K _) _)) fun q w u v _ _ => (e1 q u v).trans (mul_eq_zero_of_right _ (MixedShimura2.C.sum_coeffs_eq_zero_of_character_relation _ _ _ (fun S => ?_) f hFMem))))).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ v0)) (MixedShimura2.C.monomial_ne_zero_iff.2 n0))
  have m := (ht q (s w)).1
  obtain ⟨q', w', e1, e2⟩ := st q w _ ((MixedShimura2.C.generated_lie_orbit_eq_grid_translates a.l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
  refine .trans ?_ ((eval_eq_sum_coeff_mul_monomial _ _).symm.trans (z q' w'))
  beta_reduce
  rw [e1, e2]
  exact Finset.sum_congr rfl fun d _ => by
    rw [monomial_tensor, monomial_tensor, MixedShimura2.C.monomial_translate_eq_exp_mul a.l a.b.hB1 m (MixedShimura2.C.isSymm_of_mem_span2 D.symm S.toAdd.2), mul_assoc, mul_assoc (Siegel2.ex _), mul_comm (_ * _)]; rfl

theorem ratio_scalar_descends (x : LieAndAnalyticInputs) {D : Datum2} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) {δ : IntGL D.n} (d : δ ∈ D.level2 1) :
    ∃ G : κ → MvPolynomial κ ℂ, (∀ j, (G j).IsHomogeneous 1) ∧ ∀ y ∈ D.X, NonzeroScalarProportional (θ y) fun j => eval (θ (act2 δ y)) (G j) := by
  obtain ⟨k, -, hFull⟩ := b.full
  choose G g1 g2 using fun j => (hFull 1 _).1 (((EntrywiseAnalyticAt.P.automorphic_forms_closure_holds x.cone x.chartBound_scale x.lv D).2.2 _ _ _ (HasLocalProductExpansion.isAut_unipotent_real x.lv (inv_mem d))).2.1 M
    ((hFull 1 fun y => θ y j).2 ⟨.X j, isHomogeneous_X ℂ j, fun _ _ => (eval_X j).symm⟩))
  exact ⟨G, g1, fun y u => ⟨_, inv_ne_zero (pow_ne_zero (k * 1) (((HasLocalProductExpansion.discriminant_estimates_le_bound x.lv x.cone x.height_condition_of_subgroup_vanishing D).2 _ le_rfl).automorphyFactor_ne_zero ⟨_, inv_mem d⟩
    (HasLocalProductExpansion.arithmeticAction_mem_of_terms x.lv d u))), funext fun j => by rw [← g2 j _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms x.lv d u), EntrywiseAnalyticAt.certificateBoxes, HasLocalProductExpansion.arithmetic_action_inv_apply2]; exact div_eq_inv_mul _ _⟩⟩
theorem mono (a : OptimalSubvarietyInputs) {𝒯} (b : MixedShimura2.ThetaFamilyStructure g r M 𝒯) (D : MixedShimura2.AsympMonotone g r M 𝔲) {γ : Siegel2.SubFamily (g + r)} (h : MixedShimura2.FixesLowVectors γ) :
    ∃ (c : Fin D.n → ℂ) (ι : Fin D.n → Fin D.n), ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, NonzeroScalarProportional (D.θ T) fun i => c i * D.θ (Siegel2.act2 γ.1 T) (ι i) := by
  obtain ⟨N, hN⟩ := MixedShimura2.C.exists_common_monomial_degree D
  obtain ⟨e, e0, m⟩ := b.mono
  obtain ⟨π, ζ, h1, h2, h3⟩ := m γ h
  choose ι hι using D.perm (π none)
  refine ⟨fun i => (normExponent ζ (D.α i))⁻¹, ι, fun T hT => ?_⟩
  obtain ⟨s, -, hs⟩ := h3 T hT
  refine ⟨s ^ N, pow_ne_zero _ fun z => co_ne_zero b (MixedShimura2.arithmeticAction_mem_of_terms a.G a.l h hT) (funext fun i => by
    simpa [z] using hs (i.1, (π i.1).symm i.2)), funext fun i => ?_⟩
  rw [inv_mul_eq_iff_eq_mul₀ (MixedShimura2.C.monomial_ne_zero_iff.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
  change normExponent _ _ = _ * (_ * normExponent _ _)
  rw [hι, MixedShimura2.C.monomial_mapDomain, ← hN i, ← MixedShimura2.C.monomial_smul_eq_pow_degree, ← MixedShimura2.C.monomial_mul_pointwise]
  congr 1
  funext k
  rw [← h2 k.1]
  exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)

theorem coordinate_comparison_holds (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) : CoordinateComparisonAndActionGraphs := fun g => MixedShimura2.EventuallyOnPositiveMultiples.mono (a.b.frobBase g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have hBoundAux := a.b.hMLeB2 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.hDefMatrix g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := MixedShimura2.C.exists_common_monomial_degree D
  have mm : ∀ {γ δ}, MixedShimura2.FixesLowVectors γ → δ ∈ B.D.level2 3 → ∀ p ∈ B.X r, modularAction γ δ p ∈ B.X r := fun u v p h =>
    ⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l u h.1, HasLocalProductExpansion.arithmeticAction_mem_of_terms x.lv v h.2⟩
  have fwd : ∀ {γ δ}, MixedShimura2.FixesLowVectors γ → δ ∈ B.D.level2 3 → ∀ f ∈ coordForm (MixedDatum.stateAt D.θ θ), ∃ f' ∈ coordForm (MixedDatum.stateAt D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (modularAction γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a hBoundAux D u
    obtain ⟨G, g1, g2⟩ := ratio_scalar_descends x b (HasLocalProductExpansion.mem_level_one_of_isAut x.lv (HasLocalProductExpansion.isAut_unipotent_real x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (homogeneous_zero_iff_of_proportional hP (tensor_proportional2 (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((eval_bind _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, htPos2, mul_assoc]
    exact congrArg _ ((eval_segre_rename_right (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(stateAt _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨segre_closed_of_polynomial_maps (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => over_monomial_one K _) (over_X K)
      (fun p w => ⟨⟨co_ne_zero hBoundAux w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, proportional_eval_scaled_variables _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      closed_theta_of_closed_coordinates a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((mem_unipotent_slice_iff a D.symm ((closed_iff_common_zero_locus.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (MixedShimura2.fixes_low_inv a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (action_inv_cancel4 a (MixedShimura2.fixes_low_inv a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (MixedShimura2.fixes_low_inv a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), action_inv_cancel4 a u δ h.1]⟩⟩⟩
  · simp only [eval_monomial_eq_mul, one_mul]
    exact MixedShimura2.C.proportional_homogeneous_monomials hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := closed_iff_common_zero_locus.1 h
    obtain ⟨u1, hU1Eq⟩ := (mem_unipotent_slice_iff a D.symm (s w)).1 u
    exact h z ⟨u1.1, hU1Eq ▸ (s w).2⟩ fun f y e => (MixedShimura2.eq_zero_iff_of_proportional y (tensor_proportional2 ((D.sep _ (s w).1 _ u1.1).2 (MixedShimura2.mem_orbit_hull _ u1))
      ⟨1, one_ne_zero, by rw [hU1Eq, one_smul]⟩)).2 (e p w)
  · have e1 : MixedShimura2.growthRate K (MixedDatum.stateAt D.θ θ p) = _ := segre_growth_rate_add a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : MixedShimura2.growthRate K (MixedDatum.stateAt (co M) θ p) = _ := segre_growth_rate_add a.k.hRK (co_ne_zero hBoundAux w.1) (b.model.ne _ w.2)
    obtain ⟨bounded_preds_definable, exists_scalars_is_formula, -, hDefinable⟩ := ((a.b.hBoundInput3 g r M c 𝒮 hg 𝔲 D).2.1 (kerFixedField K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left bounded_preds_definable _, Nat.add_le_add_left exists_scalars_is_formula _, fun s => congrArg _ (hDefinable fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact vanishing_on_fixed_second_fiber (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((mem_unipotent_slice_iff a D.symm w).2 ⟨u, rfl⟩)) rfl
      (tensor_ne_zero4 (co_ne_zero hBoundAux u.1) (b.model.ne _ w.2)) hP o
end MixedShimura3.M
