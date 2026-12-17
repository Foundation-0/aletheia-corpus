/- Reading edition
Develops the saturation of real point sets under arithmetic subgroup actions, showing it
is idempotent for nested subgroups, commutes with actions normalizing the subgroup, and
reduces special sets to saturations of smaller-level ones.
-/

import P.PureShimura.I.IntegralityAndDimensionTransfer
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.HasLocalProductExpansion
open Matrix Complex Set Filter Topology HermitianTransfer.B HermitianTransfer.FrameTransport
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix Control)
open Siegel4.FiniteIndexZilberPink (closed_iff2 PeriodRepresentation)
variable {D : Datum2} {Λ Γ : Subgroup (IntGL D.n)} {W : Set (Vec2 D.n ℝ)}

theorem subset_arithmetic_saturation {n : ℕ} (Γ : Subgroup (IntGL n)) (W : Set (Vec2 n ℝ)) : W ⊆ orbitSet Γ W := fun x u =>
  ⟨1, one_mem _, x, u, (arithmeticAction_one_apply x).symm⟩
theorem orbit_is_invariant_family (le : Λ ≤ Γ) (W : Set (Vec2 D.n ℝ)) : orbitSet Γ (orbitSet Λ W) = orbitSet Γ W :=
  Subset.antisymm (fun _ ⟨γ, u, _, ⟨δ, v, x, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u (le v), x, w, by rw [arithmeticAction_mul_apply, ← e, e']⟩)
    fun _ ⟨γ, u, x, w, e⟩ => ⟨γ, u, x, subset_arithmetic_saturation _ _ w, e⟩

theorem height_bound_of_coordinate_selection : HomogeneousComparisonImplication := fun lv overflow_le_bucket_capacity nu hOrderAux cn D M κ _ θ 𝒯 m0 hBoundAlt B Λ U y f N => by
  have le : Λ ≤ D.level2 1 := fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv (f.1 u))
  obtain ⟨s, c, sp⟩ := hOrderAux D Λ le
  have K := (nu D).2 Λ le
  refine ⟨(c _).2 ⟨closed_iff2.2 ⟨fun _ ⟨γ, g, x, v, e⟩ => e ▸ arithmeticAction_mem_of_terms lv (le g) v.1, fun q hq n => by_contra fun z => n ?_⟩,
    orbit_is_invariant_family le_rfl _⟩, ⟨y, subset_arithmetic_saturation _ _ (mem_own_lie_domain N)⟩, fun Y Z y' z' u => ?_⟩
  · have := f.2
    obtain ⟨k, w⟩ := B.full
    obtain ⟨g, g1, g2, hgSpec⟩ := sp q hq ((range fun a : D.level2 M ⧸ Λ.subgroupOf (D.level2 M) => act2 a.out⁻¹.1 q) ∩
      {t | q ∉ orbitSet Λ {t}}) (fun _ ⟨⟨a, e⟩, _⟩ => e ▸ arithmeticAction_mem_of_terms lv a.out⁻¹.2 hq) ((finite_range _).inter_of_left _)
      fun ⟨γ, a, t, v, e⟩ => v.2 ⟨γ, a, t, rfl, e⟩
    obtain ⟨j, -, l, -⟩ := id g1
    have hPowMem := (hFinMod D).pow_mem (s g1) k
    obtain ⟨r, hRelZero, x, hx, e⟩ := cn D M κ θ 𝒯 m0 hBoundAlt B k j Λ U y _ hPowMem w f (pow_automorphy l k) N
      (Sum.elim (θ q) fun _ => (g ^ k) q) (fun R hR => by_contra fun ne => z ⟨_, eval_poly_mem_holomorphic_growth
        (θ := fun x => Sum.elim (θ x) fun _ : Unit => (g ^ k) x) (Sum.rec B.holomorphic fun _ => hPowMem) R, ne,
        fun _ ⟨γ, a, t, v, e⟩ => hR _ ⟨_, pow_ne_zero k (K.automorphyFactor_ne_zero ⟨γ, a⟩ v.1), t, v,
          e ▸ automorphy_sum_elim w f.1 (pow_automorphy l k) a v.1⟩⟩) (B.model.ne q hq) (B.model.ratIndicator q hq)
    have hgxNe : g x ≠ 0 := fun v => pow_ne_zero k g2 ((e (.inr ())).trans (by simp [v, w.1.ne']))
    obtain ⟨γ, a, rfl⟩ := (B.sep x hx.1 q hq).1 ⟨r, hRelZero, funext fun i => by simpa using e (.inl i)⟩
    obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.level2 M)) ⟨γ, a⟩
    have i : ρ.1.1⁻¹ ∈ Λ := Λ.inv_mem ρ.2
    by_contra n
    refine mul_ne_zero (pow_ne_zero j (K.automorphyFactor_ne_zero ⟨_, i⟩ hx.1)) hgxNe ((l _ i x hx.1).symm.trans (hgSpec _ ⟨⟨(⟨γ, a⟩ : D.level2 M), ?_⟩,
      fun ⟨δ, d, _, rfl, e⟩ => n ⟨_, mul_mem d i, x, hx, e.trans (arithmeticAction_mul_apply _ _ x).symm⟩⟩))
    simp only [hρ, _root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, arithmeticAction_mul_apply, arithmetic_action_inv_apply2]
  · have k : ∀ Y, Siegel2.F.Closed2 D.X (adjugateTracePairing D Λ) Y → ¬ orbitSet Λ (D.subspaceSlice U y) ⊆ Y → ∃ f, D.IsHolomorphicAtIdentity f ∧
        (∃ x ∈ D.subspaceSlice U y, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y a n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, hCombined3⟩ := (closed_iff2.1 a).2 x t.1 fun b => n (orbit_eq_saturation.1 ((c Y).1 a).2 γ v x b)
      exact ⟨f, f1.1, ⟨x, t, f2⟩, hCombined3⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, hCombined3⟩ := k Y y' fun c => n (.inl c)
    obtain ⟨f', hfPrime, ⟨x', t', hxSpec⟩, hRest⟩ := k Z z' fun c => n (.inr c)
    exact ((overflow_le_bucket_capacity D U y N).2.2.2.2.2.2.2.1 f f' f1 hfPrime fun x v => mul_eq_zero.2
      ((u (subset_arithmetic_saturation _ _ v)).imp (hCombined3 _) (hRest _))).elim (fun v => f2 (v x t)) fun v => hxSpec (v x' t')

theorem realSpan_le_iff {a b : ℕ} {U : RationalSubspace a} {V : Submodule ℝ (Vec2 b ℝ)} (A : Matrix (Fin b) (Fin a) ℝ) (h : ∀ x ∈ U, A *ᵥ countable_algebraicClosure_rat x ∈ V)
    {y} (u : y ∈ project2 U) : A *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap A.mulVecLin)).2 (forall_mem_image.2 h) u
theorem admissible_compatible_and_domain_eq {U y} (h : D.IsAdmissibleExtension U y) : D.TorsionMatrixCompatibility U y ∧ domain2 D.L D.y₀ U = D.subspaceSlice U y :=
  ⟨L.compatible_of_admissible h, Set.ext fun _ => and_congr_right fun _ => ((project2 U).sub_mem_iff_left h.2.2).symm⟩
theorem exists_sub_image_domain (lv : F.CanonicalHeights2) {γ} (g : γ ∈ D.level2 1) {U} (h : D.Sub U) :
    ∃ U', D.Sub U' ∧ act2 γ '' domain2 D.L D.y₀ U = domain2 D.L D.y₀ U' := by
  have e : realMatrix (hgZero2 ℚ γ) = hgZero2 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ project2 (U.map (hgZero2 ℚ γ).mulVecLin) ↔ ∃ y ∈ project2 U, act2 γ y = x := fun x => by
    rw [L.map_real_span_mem, e]
    rfl
  refine ⟨U.map (hgZero2 ℚ γ).mulVecLin, ?_, Subset.antisymm (forall_mem_image.2 fun y u =>
    ⟨arithmeticAction_mem_of_terms lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, cast_matrix_intertwines_ad (isAut_unipotent_real lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (arithmetic_action_inv_apply2 γ y)).mp (arithmeticAction_mem_of_terms lv (inv_mem g) u.1), v⟩, rfl⟩
theorem action_image_saturation_of_normal {γ} (n : ∀ γ ∈ D.level2 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) (g : γ ∈ D.level2 1) (W : Set (Vec2 D.n ℝ)) :
    act2 γ '' orbitSet Λ W = orbitSet Λ (act2 γ '' W) := Subset.antisymm (by
  rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
  exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [arithmeticAction_mul_apply, arithmeticAction_mul_apply, arithmetic_action_inv_apply2]⟩) (by
  rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [arithmeticAction_mul_apply, arithmeticAction_mul_apply, inv_inv]; exact arithmetic_action_inv_apply2 γ⁻¹ _⟩)
theorem special_iff_saturation_of_subgroup (le : Λ ≤ Γ) (S : Set (Vec2 D.n ℝ)) : IsSpecialSet D.L D.y₀ Γ S ↔ ∃ S', IsSpecialSet D.L D.y₀ Λ S' ∧ S = orbitSet Γ S' :=
  ⟨fun ⟨U, a, b, e⟩ => ⟨_, ⟨U, a, b, rfl⟩, e.trans (orbit_is_invariant_family le _).symm⟩,
    fun ⟨_, ⟨U, a, b, e⟩, e'⟩ => ⟨U, a, b, (e'.trans (congrArg _ e)).trans (orbit_is_invariant_family le _)⟩⟩

theorem saturation_eq_orbitSet (G : Subgroup (IntGL D.n)) (W : Set (Vec2 D.n ℝ)) : Siegel2.F.hom_isSaturated (fun γ : G => act2 γ.1) ⊤ W = orbitSet G W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, u⟩ => ⟨γ.1, γ.2, u⟩, fun ⟨γ, g, u⟩ => ⟨⟨γ, g⟩, trivial, u⟩⟩
structure AuxiliaryLevelData (D : Datum2) {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (Γ Λ : Subgroup (IntGL D.n)) : Prop where
  g1 : Γ ≤ D.level2 1
  exists_singleton_norm_lower_bound : D.level2 3 ≤ D.level2 1
  le : Λ ≤ Γ
  hLeLevel : Λ ≤ D.level2 3
  nm : ∀ γ ∈ D.level2 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
  c : PeriodRepresentation (fun γ : D.level2 3 => act2 γ.1) (Λ.subgroupOf _) D.X (adjugateTracePairing D Λ) (Siegel2.F.coordForm θ)
  c' : PeriodRepresentation (fun γ : Γ => act2 γ.1) (Λ.subgroupOf _) D.X (adjugateTracePairing D Λ) (adjugateTracePairing D Γ)
  n0 : Siegel2.F.NoetherianClosedSystem D.X (Siegel2.F.coordForm θ)
  n : Siegel2.F.NoetherianClosedSystem D.X (adjugateTracePairing D Λ)
  gen : Siegel4.FiniteIndexZilberPink.GeneralPosition2 D.X (adjugateTracePairing D Λ)
  sp : ∀ U y, D.TorsionMatrixCompatibility U y → Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Λ) (orbitSet Λ (D.subspaceSlice U y))
  e : Closed2 D.L D.y₀ Γ = Siegel2.F.Closed2 D.X (adjugateTracePairing D Γ)
theorem exists_auxiliaryLevel (n1 : Siegel2.F.hNPos4) (tensor2 : Siegel2.F.ModelDimensionFormula) (p2 : Siegel2.F.BinaryPolynomial2) (lv : F.CanonicalHeights2) (algRoot : CharacterizationStatement) (finiteIndex : ComponentBoundsTransfer) (ho : HolomorphicFunctionAxioms) (hOrderAux : AutomorphicClosedSetCriterion) (coordForm : AnalyticFrameCoordinates)
    (sp : HomogeneousHeightComparison) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (ar : IsArithmeticSubgroup D.L D.y₀ Γ) :
    ∃ Λ, AuxiliaryLevelData D θ Γ Λ := by
  obtain ⟨g1, Λ, le, f1, hCombined3, nm⟩ := (finiteIndex D).2 Γ ar
  have exists_singleton_norm_lower_bound := ((finiteIndex D).1 3 three_pos).1
  have cl := (hOrderAux D Λ f1.1).2.1
  have up : ∀ {G}, Λ ≤ G → ∀ W, Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W ∧ orbitSet G W = W ↔
      Siegel2.F.Closed2 D.X (adjugateTracePairing D Λ) W ∧ Siegel2.F.hom_isSaturated (fun γ : G => act2 γ.1) ⊤ W = W := fun {G} l W => by
    rw [saturation_eq_orbitSet]
    exact and_congr_left fun e => ((cl W).trans (and_iff_left (orbit_eq_saturation.2 fun γ u => orbit_eq_saturation.1 e γ (l u)))).symm
  have hClosedTransfer : ∀ {G 𝓕}, G ≤ D.level2 1 → Λ ≤ G → (∀ W, Siegel2.F.Closed2 D.X 𝓕 W ↔ Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W ∧ orbitSet G W = W) →
      PeriodRepresentation (fun γ : G => act2 γ.1) (Λ.subgroupOf G) D.X (adjugateTracePairing D Λ) 𝓕 := fun {G 𝓕} a l e =>
    ⟨fun x u => ⟨arithmeticAction_one_apply x, fun γ _ => ⟨arithmeticAction_mem_of_terms lv (a γ.2) u, fun δ _ => arithmeticAction_mul_apply _ _ x⟩⟩,
      ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩,
      closed_iff2.2 ⟨empty_subset _, fun _ _ _ => ⟨_, const_mem_forms 1, one_ne_zero, nofun⟩⟩, fun Y Z y z =>
      closed_iff2.2 ⟨union_subset (closed_iff2.1 y).1 (closed_iff2.1 z).1, fun x u n =>
        let ⟨_, b1, b2, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, finiteness_branch_of_auxiliary_results⟩ := (closed_iff2.1 z).2 x u fun v => n (.inr v)
        ⟨_, mul_mem_forms2 b1 c1, mul_ne_zero b2 c2, fun σ v => mul_eq_zero.2 (v.imp (first_index_card_le_two_pow_T σ) (finiteness_branch_of_auxiliary_results σ))⟩⟩, fun W h γ => by
      obtain ⟨h1, h2⟩ := closed_iff2.1 ((cl W).1 h).1
      refine (cl _).2 ⟨closed_iff2.2 ⟨forall_mem_image.2 fun x u => arithmeticAction_mem_of_terms lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (action_image_saturation_of_normal nm (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, b1, b2, first_index_card_le_two_pow_T⟩ := h2 _ (arithmeticAction_mem_of_terms lv (a γ⁻¹.2) u) fun v => n ⟨_, v, arithmetic_action_inv_apply2 γ.1⁻¹ x⟩
      exact ⟨_, comp_aut_mem_holomorphic_growth ho (isAut_unipotent_real lv (a γ⁻¹.2)) b1, b2, forall_mem_image.2 fun y v =>
        (congrArg f (arithmetic_action_inv_apply2 γ.1 y)).trans (first_index_card_le_two_pow_T y v)⟩,
      fun W h s u => orbit_eq_saturation.1 ((cl W).1 h).2 s.1 u, fun W => (e W).trans (up l W)⟩
  have c := hClosedTransfer exists_singleton_norm_lower_bound hCombined3.1 (algRoot D 3 _ θ 𝒯 three_pos dvd_rfl B)
  have n0 := (tensor2 _ _ _ θ 𝒯 B.model).1
  have n := c.closed_set_dimension_axioms n0.wf n0.bdd
  exact ⟨Λ, g1, exists_singleton_norm_lower_bound, le, hCombined3.1, nm, c, hClosedTransfer g1 le (hOrderAux D Γ g1).2.1, n0, n, c.gen n1 n (Siegel4.FiniteIndexZilberPink.generalPosition_of_model p2 B.model),
    fun U y => sp D 3 _ θ 𝒯 three_pos dvd_rfl B Λ U y hCombined3, funext fun W => propext (coordForm D Γ g1 W)⟩

theorem intStep : mixedShimuraReduction := fun n1 hISupMax hShiftedPowLe tensor2 p2 lv overflow_le_bucket_capacity _ al algRoot finiteIndex ho hOrderAux coordForm sp => by
  suffices h : ∀ (D : Datum2) r (θ : Vec2 D.n ℝ → Fin r → ℂ) 𝒯 Γ, D.Base 3 θ 𝒯 → IsArithmeticSubgroup D.L D.y₀ Γ → FinitenessConditions D.L D.y₀ Γ ∧
      (Siegel2.F.OptFinite2 D.X (Siegel2.F.coordForm θ) D.SpecialSet2 → (∀ V, Subvariety2 D.L D.y₀ Γ V → {W | Optimal2 D.L D.y₀ Γ V W}.Finite) ∧
        AtypFinite2 D.L D.y₀ Γ) from
    ⟨fun b n L J Γ m a => let ⟨r, θ, 𝒯, B⟩ := b ⟨n, L, J, m⟩ 3 three_pos dvd_rfl; (h _ r θ 𝒯 Γ B a).1,
      fun b n L J Γ m a => let ⟨r, θ, 𝒯, B, o⟩ := b ⟨n, L, J, m⟩; (h _ r θ 𝒯 Γ B a).imp_right fun u => u o⟩
  intro D r θ 𝒯 Γ B ar
  obtain ⟨Λ, g1, exists_singleton_norm_lower_bound, le, hLeLevel, nm, c, c', n0, n, gen, sp, e⟩ := exists_auxiliaryLevel n1 tensor2 p2 lv algRoot finiteIndex ho hOrderAux coordForm sp B ar
  have mv : ∀ S, IsSpecialSet D.L D.y₀ Λ S → ∀ γ ∈ D.level2 1, IsSpecialSet D.L D.y₀ Λ (act2 γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := exists_sub_image_domain lv g a
    exact ⟨U', a', e ▸ b.image _, (action_image_saturation_of_normal nm g _).trans (congrArg _ e)⟩
  have nb : ∀ p ∈ D.X, D.TorsionMatrixCompatibility ⊥ p := fun p u => ⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl,
    fun x v => by
      rw [(Submodule.mem_bot ℚ).1 v, show countable_algebraicClosure_rat 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
      exact zero_mem _⟩
  have : Countable (RationalSubspace D.n) := Function.Surjective.countable
    (f := fun s : Finset (Vec2 D.n ℚ) => Submodule.span ℚ (s : Set (Vec2 D.n ℚ))) fun U => IsNoetherian.noetherian U
  have hClosedAdj : Siegel2.F.hasSpecialClosure D.X (adjugateTracePairing D Λ) (IsSpecialSet D.L D.y₀ Λ) := Siegel4.FiniteIndexZilberPink.exists_local_minimal_denominator gen
    ((countable_range fun U => orbitSet Λ (domain2 D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
      obtain ⟨pairVal, hPairEq⟩ := admissible_compatible_and_domain_eq ⟨b.1, a, b.2⟩
      rw [hPairEq]
      exact sp U x pairVal) fun p u => by
      obtain ⟨-, a, b⟩ := (overflow_le_bucket_capacity D ⊥ p (nb p u)).2.2.2.2.1
      refine ⟨orbitSet Λ (domain2 D.L D.y₀ (D.partner p)), ⟨⟨_, a, ⟨p, u, b⟩, rfl⟩, subset_arithmetic_saturation _ _ ⟨u, b⟩⟩, ?_⟩
      rintro _ ⟨⟨U, a, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨U', a', e'⟩ := exists_sub_image_domain lv (g1 (le v)) a
      obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono
        (show D.partner p ≤ U' from sInf_le ⟨a', (e'.le ⟨x, t, e.symm⟩).2⟩)) t'.2⟩
      exact ⟨δ * γ, mul_mem v' v, z, w, (arithmeticAction_mul_apply _ _ z).symm⟩
  obtain ⟨hBoundedDefinable, hScalarsFormula, hEvalAdNeg, fourCoordinateTensor, hJacobianDefinable⟩ := hShiftedPowLe _ _ (fun γ : Γ => act2 γ.1) ⊤ D.X (adjugateTracePairing D Λ) (adjugateTracePairing D Γ) _ (IsSpecialSet D.L D.y₀ Γ) n c'.act c'.finite_top
    c'.cl (fun S h γ _ => mv S h _ (g1 γ.2)) (fun S => by simpa only [saturation_eq_orbitSet] using special_iff_saturation_of_subgroup le S) hClosedAdj
  have op := fun o => hJacobianDefinable (c.opt n1 n (fun S h γ _ => mv S h _ (exists_singleton_norm_lower_bound γ.2)) (fun S => by simpa only [saturation_eq_orbitSet] using special_iff_saturation_of_subgroup hLeLevel S) hClosedAdj o)
  unfold FinitenessConditions AtypFinite2 Atypical2 Optimal2 sectionMassDefect dim chains2 Subvariety2
  rw [e]
  refine ⟨⟨fun y u => ?_, fourCoordinateTensor.1, ?_, fourCoordinateTensor.2⟩, fun o => ⟨op o, hISupMax _ _ _ _ hBoundedDefinable fourCoordinateTensor (op o)⟩⟩
  · have := hScalarsFormula _ (sp ⊥ y (nb y u))
    rw [saturation_eq_orbitSet, orbit_is_invariant_family le, show orbitSet Γ (D.subspaceSlice ⊥ y) = {x | ∃ γ ∈ Γ, x = act2 γ y} from Set.ext fun _ =>
      ⟨fun ⟨γ, g, x, v, w⟩ => ⟨γ, g, sub_eq_zero.1 ((one_mulVec _).symm.trans (realSpan_le_iff (V := ⊥) 1 (fun _ t => by
        rw [(Submodule.mem_bot ℚ).1 t, one_mulVec]; exact funext fun _ => Rat.cast_zero) v.2)) ▸ w⟩,
        fun ⟨γ, g, w⟩ => ⟨γ, g, y, mem_own_lie_domain (nb y u), w⟩⟩] at this
    exact this
  · have t : project2 (⊤ : RationalSubspace D.n) = ⊤ := eq_top_iff.2 ((Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_mono
      (range_subset_iff.2 fun i => ⟨Pi.single i 1, trivial, funext fun j => by
        simp [countable_algebraicClosure_rat, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)))
    obtain ⟨a, b⟩ := al D 3 _ θ 𝒯 three_pos dvd_rfl B ⊤ _ ⟨base_proof D, fun _ _ _ _ => trivial, fun _ _ => t.ge trivial⟩
    rw [show D.subspaceSlice ⊤ D.y₀ = D.X from sep_eq_self_iff_mem_true.2 fun _ _ => t.ge trivial,
      orbit_eq_saturation.2 fun γ g x => arithmeticAction_mem_of_terms lv g] at a b
    have := ((n1 _ _ _ n0).2.2.2.2 _ a).1
    rw [b, Datum2.hFinMod, t, top_inf_eq, Siegel4.FiniteIndexZilberPink.chains_eq_of_saturated c.cl n1 n c.act c.finite_top (Siegel4.FiniteIndexZilberPink.saturate_subset c.act subset_rfl), ← hEvalAdNeg] at this
    exact this

end PureShimura2.HasLocalProductExpansion
