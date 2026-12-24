/- Reading edition
Bounds dimension using homogeneous coordinate relations, transports polynomial bounds
through coordinate changes and combines these estimates to obtain uniform coordinate
bounds.
-/

import P.SpecialPoints.Z.ZilberPinkSpecialClosureStatements
import P.SpecialSubvarieties.O.OptimalCountingOverBaseField
import P.PureShimura.A.ArithmeticSaturationUnderSubgroups
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.AdditionalResults.F.FieldsOfDefinitionAndOrbitComplexity
import P.AdditionalResults.G.GroupSaturationOfClosedSystems
import P.AdditionalResults.E.ExplicitNaturalNumberTowerBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.F
open PureShimura2 PureShimura2.HasLocalProductExpansion Matrix MvPolynomial
open Siegel2.F (coordForm)
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
open GrowthBounds.negStep.K (IsTrivialOn)
open Siegel4.FiniteIndexZilberPink (closed_iff2 PeriodRepresentation)
variable {D : Datum2} {M : ℕ} {Γ : Subgroup (IntGL D.n)}

theorem dim_le_of_homogeneous_relations (f : IsTrivialOn) {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯} (m : Siegel2.F.ImportedModel X θ 𝒯) (h : Siegel2.F.Subvariety2 X (coordForm θ) Y)
    {w : ℕ} (k : ∀ c : Fin (w + 2) → κ, ∃ P e, P ≠ 0 ∧ IsHomogeneous P e ∧ ∀ τ ∈ Y, eval (θ τ ∘ c) P = 0) : Siegel2.F.dim X (coordForm θ) Y ≤ w := by
  obtain ⟨τ, hτ⟩ := h.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (m.ne τ (GrowthBounds.FixedField.subset_of_closed3 h.1 hτ))
  rw [(f.hFieldInput A κ X θ 𝒯 m).2 Y c h ⟨τ, hτ, hc⟩]
  by_contra! l
  obtain ⟨j, hj⟩ := ((f.hAdjointPairs κ _ (((f.hAnticommutators A κ X θ 𝒯 m).2 c).1 Y h ⟨τ, hτ, hc⟩).1).1 (w + 1)).1 l
  obtain ⟨P, e, p0, p1, p2⟩ := k (Fin.cons c j)
  have t : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → aeval (fun i : Fin (w + 1) => x i.succ / x 0)
      (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ e * eval x P := fun x z => by
    rw [comp_aeval_apply, ← GrowthBounds.PrimeFiltrationFamily.eval_smul_homogeneous3 p1, aeval_eq_eval]
    exact congrArg (eval · P) (funext (Fin.cases (by simp [z]) fun i => by simp [div_eq_inv_mul]))
  rw [hj (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (mem_vanishingIdeal_iff.2 (by
    rintro _ ⟨σ, s, rfl⟩
    rw [aeval_rename]
    exact (t (θ σ ∘ Fin.cons c j) s.2).trans (by rw [p2 σ s.1, mul_zero])))] at t
  refine mul_ne_zero p0 (X_ne_zero 0) (MvPolynomial.funext fun x => ?_)
  by_cases z : x 0 = 0
  · simp [z]
  · simpa [z] using t x z
theorem norm2 (lv : PureShimura2.F.CanonicalHeights2) : ∀ γ ∈ D.level2 1, ∀ s ∈ D.level2 M, γ * s * γ⁻¹ ∈ D.level2 M := fun γ g s h => by
  obtain ⟨a, c⟩ := ((lv D M).1 s).1 h
  refine ((lv D M).1 _).2 ⟨isAut_unipotent_real lv (mul_mem (mul_mem g (((lv D 1).1 s).2 ⟨a, fun _ _ => one_dvd _⟩)) (inv_mem g)), fun i j => ?_⟩
  rw [show (γ * s * γ⁻¹).1 - 1 = γ.1 * (s.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
  refine Finset.dvd_sum fun _ _ => Dvd.dvd.mul_right ?_ _
  rw [mul_apply]; exact Finset.dvd_sum fun _ _ => (c _ _).mul_left _
theorem cast_val_of_dvd (lv : PureShimura2.F.CanonicalHeights2) (finiteIndex : ComponentBoundsTransfer) (ho : HolomorphicFunctionAxioms) (hOrderAux : AutomorphicClosedSetCriterion) (M0 : 0 < M) {𝓕} (n : Siegel2.F.NoetherianClosedSystem D.X 𝓕)
    (cl : ∀ W, Siegel2.F.Closed2 D.X 𝓕 W ↔ Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W ∧ orbitSet (D.level2 M) W = W) (l : D.level2 M ≤ Γ) (a : Γ ≤ D.level2 1) :
    PeriodRepresentation (fun γ : Γ => act2 γ.1) ((D.level2 M).subgroupOf Γ) D.X 𝓕 (adjugateTracePairing D Γ) :=
  ⟨fun x u => ⟨PrimeFiltrationFamily.arithmeticAction_one_apply x, fun γ _ => ⟨arithmeticAction_mem_of_terms lv (a γ.2) u, fun _ _ => PrimeFiltrationFamily.arithmeticAction_mul_apply _ _ x⟩⟩,
    ⟨fun z => ((finiteIndex D).1 M M0).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩, n.empty, n.union, fun W h γ => by
      obtain ⟨h1, h2⟩ := closed_iff2.1 ((cl W).1 h).1
      refine (cl _).2 ⟨closed_iff2.2 ⟨Set.forall_mem_image.2 fun x u => arithmeticAction_mem_of_terms lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (action_image_saturation_of_normal (norm2 lv) (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, hScaledNOneLe, b2, first_index_card_le_two_pow_T⟩ := h2 _ (arithmeticAction_mem_of_terms lv (a γ⁻¹.2) u) fun v => n ⟨_, v, arithmetic_action_inv_apply2 γ.1⁻¹ x⟩
      exact ⟨_, comp_aut_mem_holomorphic_growth ho (isAut_unipotent_real lv (a γ⁻¹.2)) hScaledNOneLe, b2, Set.forall_mem_image.2 fun y v =>
        (congrArg f (arithmetic_action_inv_apply2 γ.1 y)).trans (first_index_card_le_two_pow_T y v)⟩,
    fun W h s u => orbit_eq_saturation.1 ((cl W).1 h).2 s.1 u, fun W => ((hOrderAux D Γ a).2.1 W).trans (by
      rw [saturation_eq_orbitSet]
      exact and_congr_left fun e => ((cl W).trans (and_iff_left (orbit_eq_saturation.2 fun γ u => orbit_eq_saturation.1 e γ (l u)))).symm)⟩
theorem orbit_bound_of_canonical_heights (lv : PureShimura2.F.CanonicalHeights2) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (l : D.level2 M ≤ Γ) {PP c} {b ω : ℝ} (re : fundamentalDomainReach D M PP c) (hReps2 : ∀ P ∈ PP, projectionEntryBound D P c b)
    {S N} (h : hasComplexity D M S N) (o : b * N ^ 2 ≤ ω) : ComplexityAtMost2 D.L D.y₀ Γ ω (orbitSet Γ S) := by
  obtain ⟨U, y, a, d, rfl⟩ := h
  obtain ⟨γ, g, P, hP, r⟩ := re y a.1
  obtain ⟨n, e, -⟩ := PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 (isAut_unipotent_real lv g) (PrimeFiltrationFamily.compatible_of_admissible a)
  obtain ⟨v, v1, v2⟩ := hReps2 P hP _ _ N r n (PrimeFiltrationFamily.projection_level_map_aut (isAut_unipotent_real lv g) d)
  rw [← (admissible_compatible_and_domain_eq ⟨n.1, n.2.1, PrimeFiltrationFamily.arithmetic_action_mem_mapped_span a.2.2⟩).2] at e
  generalize U.map (castMap2 γ).mulVecLin = U' at n e v2
  have s : ∀ j, matrixCentralizer (Pi.single j 1 : Vec2 D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [matrixCentralizer, Pi.single_apply]
  have : Submodule.span ℚ (matrixCentralizer '' Set.range fun j => v *ᵥ Pi.single j 1) = U' := by
    have le : Submodule.span ℚ (matrixCentralizer '' Set.range fun j => v *ᵥ Pi.single j 1) ≤ U' := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact (v2 _).1)
    refine le.antisymm fun x m => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d.1.ne' : (N : ℚ) ≠ 0)).1 ?_
    have t : ∑ j, x j • matrixCentralizer (v *ᵥ Pi.single j 1) ∈ Submodule.span ℚ (matrixCentralizer '' Set.range fun j => v *ᵥ Pi.single j 1) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 (PrimeFiltrationFamily.trace_form_nondegenerate n (sub_mem (U'.smul_mem _ m) (le t)) fun z u => ?_)) t
    rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • matrixCentralizer (Pi.single j 1) by
      simp only [s, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (v2 _).2 z u, smul_zero]
  subst this
  refine ⟨_, ?_, n.2.1, (orbit_is_invariant_family l _).trans (.trans (Set.Subset.antisymm ?_ ?_) (congrArg (orbitSet Γ) e))⟩
  · rintro _ ⟨j, rfl⟩ i
    simpa using (v1 i j).trans o
  · rintro _ ⟨δ, h, x, b, rfl⟩
    exact ⟨δ * γ⁻¹, mul_mem h (inv_mem (l g)), _, ⟨x, b, rfl⟩, by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right]⟩
  · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem h (l g), x, b, (PrimeFiltrationFamily.arithmeticAction_mul_apply _ _ _).symm⟩
open IntermediateField in
theorem extend_field_by_algebraic_element {d : ℕ} {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree2 d K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ d' K', FinitelyGeneratedOfDegree2 d' K' ∧ ζ ∈ K' ∧ K ≤ K' := by
  obtain ⟨m, t, K₀, a1, a2, -, rfl⟩ := h
  have := adjoin.finiteDimensional (a.isIntegral.tower_top (A := adjoin ℚ (Set.range t)))
  exact ⟨_, _, ⟨m, t, K₀ ⊔ adjoin _ {ζ}, a1, finiteDimensional_sup _ _, le_rfl, rfl⟩,
    (le_sup_right : _ ≤ K₀ ⊔ _) (mem_adjoin_simple_self _ ζ), fun _ u => (le_sup_left : K₀ ≤ _) u⟩
theorem polynomial_bound_rename2 {κ ι : Type} {K : Subfield ℂ} {δ : ℕ} {P : MvPolynomial ι ℂ} (h : CoordDual K δ P) (c : ι → κ) : CoordDual K δ (rename c P) := by
  obtain ⟨⟨k, a, b⟩, e⟩ := h
  obtain ⟨Q, rfl⟩ : P ∈ (map K.subtype).range := mem_range_map_iff_coeffs_subset.2 fun x u => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
    exact ⟨⟨_, e m⟩, rfl⟩
  exact ⟨⟨k, a, b.rename_isHomogeneous⟩, fun m => by rw [← map_rename, coeff_map]; exact Subtype.property _⟩

open GrowthBounds.HeightBounds13 GrowthBounds.FixedField GrowthBounds.negStep.K in
theorem optimal_finiteness_of_theta_inputs (f : IsTrivialOn) (lv : PureShimura2.F.CanonicalHeights2) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (algRoot : CharacterizationStatement) (finiteIndex : ComponentBoundsTransfer) (ho : HolomorphicFunctionAxioms) (hOrderAux : AutomorphicClosedSetCriterion) (fr : AnalyticFrameCoordinates) (hbMem : GaussianFiltrationComplexityBound) : OptimalFinitenessFromThetaBounds := by
  intro D M κ _ θ 𝒯 M0 hCubeMul B ζ b C hBasisCond hHomogSpan hThirdCond hX hb hm Γ l g V hV
  classical
  have hModel := B.model
  have hno := (f.hFieldInput _ _ _ _ _ hModel).1
  have c := cast_val_of_dvd lv finiteIndex ho hOrderAux M0 hno (algRoot D M κ θ 𝒯 M0 hCubeMul B) l g
  have e : Closed2 D.L D.y₀ Γ = Siegel2.F.Closed2 D.X (adjugateTracePairing D Γ) := funext fun W => propext (fr D Γ g W)
  have hSubvarEq : Subvariety2 D.L D.y₀ Γ = Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Γ) := by unfold Subvariety2; rw [e]; rfl
  have hImageEq : Optimal2 D.L D.y₀ Γ = Siegel2.F.Optimal2 D.X (adjugateTracePairing D Γ) (IsSpecialSet D.L D.y₀ Γ) := by
    unfold Optimal2 sectionMassDefect dim chains2; rw [hSubvarEq]; rfl
  rw [e] at hV
  rw [hImageEq]
  refine ⟨?_, fun δ d e K he hK hζ hCond => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := GrowthBounds.exists_field_of_definition hno ((c.cl V).1 hV).1
    obtain ⟨d', K', k', z, le⟩ := extend_field_by_algebraic_element k hBasisCond
    exact ⟨δ, d', K', k', z, 𝒢, fun P u => ⟨(a P u).1, fun m => le ((a P u).2 m)⟩, h⟩
  have hK' : GrowthBounds.negStep.HasBoundedFieldPresentation d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, hLeMul, hMonodromyZero, u4, hComparison, hSix⟩ := exists_common_bound_sq_le_slot_degree (M := 1) hb (by omega) hm
  have hBPos : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => exists_bounded_power_thresholds (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) hBPos he hK'.scaled_adjoint_product_nonneg
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hLeMul hLeMul) (Nat.le_succ _)) (by omega) u4 hComparison
  have hO := fun e (he : 0 < e) => hbMem D M κ θ 𝒯 M0 hCubeMul B b C (δ + 1) (8 * e * b) hThirdCond (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, hIterAckFour, hAckFiveSucc⟩ := hnum e he
  obtain ⟨d₁, -, -, b2, first_index_card_le_two_pow_T, -⟩ := hnum 1 one_pos
  have hApplied := optimal_family_card_le f hModel hHomogSpan one_pos hζ hK' hCond hBPos hX (hO e he) a3 a1 hIterAckFour
  have hfin : {W | Siegel2.F.Optimal2 D.X (coordForm θ) (isSpecialSet D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := hApplied s fun W hW => h1 hW
    omega
  have hq := fun W' => exists_optimal_lift_of_saturated (W' := W') c.cl f.hNSucc hno c.act c.finite_top (SpecialSet2 := isSpecialSet D M) (isSpecial := IsSpecialSet D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := exists_sub_image_domain lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (action_image_saturation_of_normal (norm2 lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [saturation_eq_orbitSet] using special_iff_saturation_of_subgroup l S) (f.hDyadicTheta _ _ _ _ _ _ _ _ _ hModel hHomogSpan).1 hV
  have hsub : {W | Siegel2.F.Optimal2 D.X (adjugateTracePairing D Γ) (IsSpecialSet D.L D.y₀ Γ) V W} ⊆ _ '' {W | Siegel2.F.Optimal2 D.X (coordForm θ) (isSpecialSet D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, real_le_of_pow_le he (hAckFiveSucc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (pow_sixteen_mul_pow_five_le hSix (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (hApplied _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (Vec2 D.n ℝ)), ∀ W, W ∈ s ↔ Siegel2.F.Optimal2 D.X (coordForm θ) (isSpecialSet D M) V W ∧
        Siegel2.F.dim D.X (coordForm θ) W = Siegel2.F.dim D.X (adjugateTracePairing D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q cartanForm_map_one complement_mul_add theta_structure_properties using fun j : Fin (Siegel2.F.dim D.X (adjugateTracePairing D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ CoordDual K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 hStep16 using fun W hW => (optimal_relations_and_special_bound f hModel hHomogSpan one_pos hζ hK' hCond hBPos hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k k1_2 k2 using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ k1_2).trans (Nat.mul_le_mul_right _
        (hApplied s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k k2⟩,
        GrowthBounds.PrimeFiltrationFamily.coeff_prod_mem (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (hStep16 W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ⟨Set.range fun j => rename j (Q j), Set.forall_mem_range.2 fun j => polynomial_bound_rename2 (complement_mul_add j) j, rfl⟩, ?_⟩
    rw [Comp2, hSubvarEq]
    refine ⟨⟨hW'.1, fun τ h => ⟨subset_of_closed3 hW'.1.1 h, Set.forall_mem_range.2 fun j => (eval_rename _ _ _).trans (theta_structure_properties j τ h)⟩⟩,
      fun Y' ⟨hYMem, y2⟩ le => by_contra fun z => ?_⟩
    have := dim_lt_of_ssubset c.cl f.hNSucc hno c.act c.finite_top hW'.1 hYMem ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := exists_preimage_optimal c.cl f.hNSucc hno c.act c.finite_top hYMem
    have d1 := chains_eq_of_saturated c.cl f.hNSucc hno c.act c.finite_top ((c.cl W').1 hW'.1.1).2.le
    have hYSubset : Y ⊆ Siegel2.F.hom_isSaturated (fun γ : Γ => act2 γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (PrimeFiltrationFamily.arithmeticAction_one_apply τ).symm⟩
    have d2 := dim_saturation c.cl f.hNSucc hno c.act c.finite_top y
    rw [Siegel2.F.dim, chains_eq_of_saturated c.cl f.hNSucc hno c.act c.finite_top ((c.cl _).1 hYMem.1).2.le] at d2
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (dim_le_of_homogeneous_relations (w := Siegel2.F.dim D.X (adjugateTracePairing D Γ) W') f hModel y fun j => let ⟨k, _, h⟩ := (complement_mul_add j).1; ⟨_, k, cartanForm_map_one j, h, fun τ h =>
      (eval_rename _ _ _).symm.trans ((y2 (hYSubset h)).2 _ ⟨j, rfl⟩)⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, hLast⟩ := (optimal_relations_and_special_bound f hModel hHomogSpan one_pos hζ hK' hCond hBPos hX (hO 1 one_pos) first_index_card_le_two_pow_T h1 rfl).2
    obtain ⟨-, PP, c, -, re, hReps2⟩ := hThirdCond
    refine ⟨_, saturation_eq_orbitSet Γ _ ▸ h3 _ h4, orbit_bound_of_canonical_heights lv map_arithmeticAction2 l re (fun P h => (hReps2 P h).1) hLast ?_⟩
    exact_mod_cast (bound_mul_sq_le_pow hBPos hK'.scaled_adjoint_product_nonneg (Nat.succ_pos _) hLeMul (by omega) b2 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (pow_sixteen_mul_pow_five_le hSix (Nat.succ_pos _))) _)

theorem uniform_bounds_of_coordinate_transfer {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} {r a k : ℕ} {θ' : Fin r → Frame2 D.L D.y₀ → ℂ} {ζ C C'} (t : AuxiliaryBounds D θ θ' ζ a)
    (h : optimalFinitenessBound D M θ ζ C k) (le : ∀ δ e, (a + 1) * C (a * δ) e ≤ C' δ e) : UniformCoordinateBounds D.L D.y₀ θ' M ζ C' k := fun Γ l g V hV => by
  obtain ⟨⟨δ, d, K, a1, a2, a3⟩, h⟩ := h Γ l g V hV
  refine ⟨⟨_, d, K, a1, a2, (t K a2 δ V).2 a3⟩, fun δ d e K e0 k z c => ?_⟩
  obtain ⟨hHead, ω, o, n, h⟩ := h _ d e K e0 k z ((t K z δ V).1 c)
  have o' : (((a + 1) * ω : ℕ) : ℝ) ≤ C' δ e * (d : ℝ) ^ (1 / (e : ℝ)) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left o (by positivity)).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le δ e)) (by positivity)
  refine ⟨hHead, (Nat.cast_le.2 (n.trans (Nat.le_mul_of_pos_left _ a.succ_pos))).trans o', fun W u => ?_⟩
  obtain ⟨⟨Z, hTraceOrthBounds, hTopGram⟩, S, s, A, s1, s2⟩ := h W u
  obtain ⟨𝒢, g1, g2⟩ := (t K z ω Z).2 hTraceOrthBounds
  refine ⟨⟨Z, ⟨𝒢, fun P u => ⟨(g1 P u).1.trans ((Nat.cast_le.2 (Nat.mul_le_mul_right _ a.le_succ)).trans o'), (g1 P u).2⟩, g2⟩, hTopGram⟩,
    S, s, A, fun x u i => (s1 x u i).trans ?_, s2⟩
  exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ a.succ_pos).trans (le δ 1))) _
theorem uniform_of_explicit_tower_bounds (fr : OptimalFinitenessFromThetaBounds) (re : FundamentalDomainCoverExists) (hReps2 : QuadraticProjectionBound) (sp : SpecialStructureSpec) (hcLe2 : sourceTorsionLevel) (cn : CountingYieldsCurveStatement) (hFinMod : PeriodCoordinatesSatisfyDomain) {S : Scheme2} (h : torsionLevelFromThreeBounds S) :
    Uniform3 := fun n L J M _ m _ M0 hCubeMul _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 hCubeMul
  have s₀ := sp S D M M0 hCubeMul _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', hZSpec, t⟩ := hFinMod D M _ _ _ M0 hCubeMul B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨c, PP, c0, re⟩ := re D M M0
  choose l hReps2 using fun P => hReps2 D P c c0
  choose C cn using fun P => cn D M _ _ _ M0 hCubeMul B P c c0
  obtain ⟨b₀, hcLe2⟩ := hcLe2 S h D M M0 hCubeMul
  obtain ⟨b, hb⟩ : ∃ b, 16 + PP.card + ∑ P ∈ PP, ⌈l P⌉₊ + b₀ + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  refine ⟨R, r, θ, ζ, _, _, hZSpec, uniform_bounds_of_coordinate_transfer t (fr D M _ _ _ M0 hCubeMul B ζ b (fun δ e => ∑ P ∈ PP, C P δ e) ?_ (sp S D M M0 hCubeMul ζ z')
    ⟨by omega, PP, c, by omega, re, fun P u => ⟨fun U y N a1 a2 a3 => (hReps2 P U y N a1 a2 a3).imp fun v k => ⟨fun i j => (k.1 i j).trans
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.2 ?_)) (by positivity)), k.2⟩,
      fun δ e V e0 v T s w t1 a1 a2 => cn P δ e V e0 v T s w t1 a1 ((mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (Finset.single_le_sum (f := fun P => C P δ e) (fun _ _ => Nat.zero_le _) u)) (by positivity)).trans_lt a2)⟩⟩
    (hcLe2 b (by omega)) (by omega) (by rw [Fintype.card_fin]; omega)) fun _ _ => le_rfl⟩
  · obtain ⟨P, p0, -, p⟩ := hZSpec.alg
    by_contra k
    exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
      fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)
  · have := Finset.single_le_sum (f := fun P => ⌈l P⌉₊) (fun _ _ => Nat.zero_le _) u
    omega

end PureShimuraBounds2.F
