/- Reading edition
Proves the level-bounded subdatum choice. It shows that conjugation transports bounded
integral spans and preserves dimension, that parabolic Lie algebras have bounded spans,
and that level bounds survive intersections.
-/

import P.SpecialSubvarieties.H.HBranchStatementInterfaces
import P.SpecialSubvarieties.P.ProductDomainOrbitBounds
import P.Shimura.P.ProductBranchHeightBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.H.LevelChoiceProof
open PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.L MixedShimura3.MixedDatum Matrix
open PureShimura2.LinearGroup.isChartPlace (hJT concatLinear exists_concat_eq cast_append)
open PureShimura2.LinearGroup.HeightBoundedSubspaces (mono indicator2)
open PureShimura2.LinearGroup.ResidueSubspaceFamily (taggedConsistencyRows exists_basis_of_siegelModel castRat_basisCombination intToRat_injective)
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound hxPolar isBoundedDatum)
open Siegel2 (MatrixFamily SymplecticIndex intToRat HasBoundedDuplicationModel)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r R : ℕ} {B : MixedDatum g} {F : ℕ → ℕ}

theorem map_inv_map_castMap2 {n : ℕ} (γ : IntGL n) (U : RationalSubspace n) : (U.map (castMap2 γ).mulVecLin).map (castMap2 γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show castMap2 γ⁻¹ * castMap2 γ = 1 from (cast_integral_matrix_inv_products (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem inj {n : ℕ} (γ : IntGL n) : Function.Injective (castMap2 γ).mulVecLin := LinearMap.ker_eq_bot.1
  ((map_inv_map_castMap2 γ _).symm.trans (by rw [LinearMap.le_ker_iff_map.1 le_rfl, Submodule.map_bot]))

theorem span_bounded_of_conjugate {G : ℕ} (γ : Siegel2.SubFamily G) {𝔩 liePrime : Siegel2.Lie G} (c : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) (h : 𝔩.toSubmodule ≤ Submodule.span ℚ
    {A ∈ 𝔩 | ∃ C : MatrixFamily G ℤ, (∀ i j, |C i j| ≤ R) ∧ intToRat C = intToRat γ.1 * A * intToRat γ⁻¹.1}) :
    liePrime.toSubmodule ≤ Submodule.span ℚ {A ∈ liePrime | ∃ C : MatrixFamily G ℤ, (∀ i j, |C i j| ≤ R) ∧ A = intToRat C} := fun A hA => by
  have e : intToRat γ.1 * intToRat γ⁻¹.1 = 1 := by
    rw [← MixedShimura2.rat_matrix_mul, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have h1 := h ((MixedShimura2.lie_conjugacy_inv γ c A).1 hA)
  rw [← MixedShimura2.rat_matrix_inv, inv_inv] at h1
  have e' : A = intToRat γ.1 * (intToRat γ⁻¹.1 * A * intToRat γ.1) * intToRat γ⁻¹.1 := by
    simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
    rw [Matrix.mul_assoc, e, Matrix.mul_one]
  rw [e']
  generalize intToRat γ⁻¹.1 * A * intToRat γ.1 = X at h1
  induction h1 using Submodule.span_induction with
  | mem X h =>
    obtain ⟨h1, C, c1, c2⟩ := h
    exact Submodule.subset_span ⟨by rw [MixedShimura2.rat_matrix_inv]; exact (c X).1 h1, C, c1, c2.symm⟩
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | smul t X _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ t hx

theorem factorial_mul_pow_le_A_9 {n : ℕ} (hContainsSL2 : ScaleAtLeast65536 R) (hg : g ≤ R) (hn : n ≤ R) : n.factorial * ((g + g) * (g + g) * (R * R)) ^ n ≤ A 9 R :=
  have a := PureShimuraBounds2.Setup6.ad (j := 0) hContainsSL2 hg hg
  PureShimuraBounds2.Setup6.up (PureShimuraBounds2.Setup6.segmentProfile (j := 4) hContainsSL2 (PureShimuraBounds2.Setup6.toPoint2 hContainsSL2 (PureShimuraBounds2.Setup6.standardProductBasis hn)) (PureShimuraBounds2.Setup6.scale2 hContainsSL2 (PureShimuraBounds2.Setup6.segmentProfile hContainsSL2 (PureShimuraBounds2.Setup6.segmentProfile hContainsSL2 a a)
    (PureShimuraBounds2.Setup6.segmentProfile hContainsSL2 (PureShimuraBounds2.Setup6.standardProductBasis le_rfl) (PureShimuraBounds2.Setup6.standardProductBasis le_rfl))) (PureShimuraBounds2.Setup6.standardProductBasis hn)))

theorem bounded_span_of_parabolic_lie (a : OptimalSubvarietyInputs) (s : IsBoundedContext B R) (l : g ≤ R) {𝔩 : Siegel2.Lie (g + r)} (p : ∀ A ∈ 𝔩, MixedShimura2.IsParabolicInfinitesimal A)
    (h : 𝔩.toSubmodule ≤ Submodule.span ℚ {A ∈ 𝔩 | ∃ C : MatrixFamily (g + r) ℤ, (∀ i j, |C i j| ≤ R) ∧ A = intToRat C}) :
    LinearGroup.SpannedByBounded (toGeometricPoint3 B 𝔩) (A 9 R) := by
  obtain ⟨b, ρ, m⟩ := exists_basis_of_siegelModel B.sum_single_mul_eq
  intro w hw
  obtain ⟨C, c1, c2⟩ := (mem_block_projection_iff a p).1 hw
  have hCSpec := h c1
  have k : MixedShimura2.castBlock C ∈ (Submodule.span ℚ {x ∈ toGeometricPoint3 B 𝔩 | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ (A 9 R : ℕ)}).map B.ρ := by
    clear c1 c2
    induction hCSpec using Submodule.span_induction with
    | mem C h =>
      obtain ⟨h1, Z, hOneLeZ2, rfl⟩ := h
      obtain ⟨u, hu⟩ := (B.sum_single_mul_eq.2.1 _).1 (projected_block_condition a (p _ h1))
      obtain ⟨t, rfl⟩ := (B.sum_single_mul_eq.2.2.1 u).2 ⟨MixedShimura2.castBlock Z, hu⟩
      refine ⟨_, Submodule.subset_span ⟨(mem_block_projection_iff a p).2 ⟨_, h1, hu.symm⟩, t, rfl, fun j => ?_⟩, hu⟩
      have e : taggedConsistencyRows ℤ b t = MixedShimura2.castBlock Z := intToRat_injective (by rw [castRat_basisCombination, ← ρ]; exact hu)
      have q (t : Vec2 B.IsDirectSumDecomposition.n ℤ) (p : SymplecticIndex g × SymplecticIndex g) : (of (fun (p : SymplecticIndex g × SymplecticIndex g) j => b j p.1 p.2) *ᵥ t) p = taggedConsistencyRows ℤ b t p.1 p.2 :=
        (Finset.sum_congr rfl fun j _ => mul_comm (b j p.1 p.2) (t j)).trans (T.taggedRows_apply_eq_sum b t p.1 p.2).symm
      refine (T.abs_coord_le_of_injective_matrix (X := R) (M := of fun (p : SymplecticIndex g × SymplecticIndex g) j => b j p.1 p.2) (fun t z => m.inj ((Matrix.ext fun p p' =>
        (q t (p, p')).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => T.abs_coeff_le_of_size_bound s ρ j p.1 p.2)
        (fun p => by rw [q, e]; exact hOneLeZ2 _ _) j).trans (Int.ofNat_le.2 ?_)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      exact factorial_mul_pow_le_A_9 s.1.1 l s.2.1.2.1.1
    | zero => exact zero_mem _
    | add X Y _ _ hx hy => exact add_mem hx hy
    | smul t X _ hx => exact Submodule.smul_mem _ t hx
  obtain ⟨w', h1, h2⟩ := k
  exact B.sum_single_mul_eq.1 (h2.trans c2) ▸ h1

theorem bounded_span_inl_embedding {D D' E : Datum2} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {V : RationalSubspace D.n} {X : ℕ} (o : 1 ≤ X) (h : LinearGroup.SpannedByBounded V X) :
    LinearGroup.SpannedByBounded (scaledBoxBudget (e ∘ .inl) V) X := fun z u => by
  obtain ⟨a, b, rfl⟩ := exists_concat_eq e z
  have m : ∀ a b, hJT e a b ∈ scaledBoxBudget (e ∘ .inl) V ↔ a ∈ V := fun a b => by
    show LinearGroup.prob e a b ∘ (e ∘ .inl) ∈ V ↔ _
    rw [paired_vector_comp_left]
  let W := (Submodule.span ℚ {x ∈ scaledBoxBudget (e ∘ .inl) V | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ X}).comap (concatLinear ℚ e)
  have k : ∀ (a : Vec2 D.n ℤ) (b : Vec2 D'.n ℤ), matrixCentralizer a ∈ V → (∀ i, |a i| ≤ X) → (∀ i, |b i| ≤ X) → (matrixCentralizer a, matrixCentralizer b) ∈ W :=
    fun a b k1_2 k2 hLower8 => Submodule.subset_span ⟨(m _ _).2 k1_2, hJT e a b, by rw [cast_append]; rfl, (T.forall_sumCombine_iff (|·| ≤ (X : ℤ))).2 ⟨k2, hLower8⟩⟩
  have z0 : ∀ n, matrixCentralizer (0 : Vec2 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
  have k1_2 : (a, 0) ∈ W := indicator2 (W := W.comap (LinearMap.inl ℚ _ _)) h (fun a p r => by
    have := k a 0 p r (by simp)
    rw [z0] at this
    exact this) ((m _ _).1 u)
  have hLower8 : (0, b) ∈ W := (Submodule.span_le (p := W.comap (LinearMap.inr ℚ _ _))).2 (by
    rintro _ ⟨i, rfl⟩
    have := k 0 (Pi.single i 1) (by simp [z0]) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o])
    rw [z0, show matrixCentralizer (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [matrixCentralizer, Pi.single_apply]] at this
    simpa using this) ((Pi.basisFun ℚ _).mem_span b)
  have := add_mem k1_2 hLower8
  simp only [Prod.mk_add_mk, add_zero, zero_add] at this
  exact this

theorem level_bound_inf (x : LieAndAnalyticInputs) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) (g : MonotoneWithAckermannLowerBound F) (re : PureShimuraBounds2.AdaptedPolynomialBasis F) {E : Datum2} (s : isBoundedDatum E R) {U V : RationalSubspace E.n} {y} (n : E.TorsionMatrixCompatibility U y)
    (n' : E.TorsionMatrixCompatibility V y) {N N' : ℕ} (d : E.PrimePowerOrbitLocalSpec U N) (d' : E.PrimePowerOrbitLocalSpec V N') (l : N ≤ F^[5] R) (l' : N' ≤ F^[5] R) :
    ∃ m ≤ F^[7 + 1] R, E.PrimePowerOrbitLocalSpec (U ⊓ V) m := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have idealUnit := (((x.lv E 3).1 γ).1 hγ).1
  have b : ScaleAtLeast65536 (F^[5] R) := le_trans s.1 (iterate_mono_count g (Nat.zero_le 5) R)
  have k : ∀ U N, E.TorsionMatrixCompatibility U y → E.PrimePowerOrbitLocalSpec U N → N ≤ F^[5] R → LinearGroup.SpannedByBounded (U.map (castMap2 γ).mulVecLin) (F^[6] R) := fun U N n d l => by
    have n' := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 idealUnit n).1
    obtain ⟨v, hVSpec⟩ := ((x.overflow_le_bucket_capacity E _ _ n').2.1 N).1 (PrimeFiltrationFamily.projection_level_map_aut idealUnit d)
    have v0 : F (F R) * N ^ 2 ≤ F^[6] R := GraphAvoidanceCharts.intStep g s.1 (j := 5) (PureShimuraBounds2.Setup6.segmentProfile b (PureShimuraBounds2.Setup6.standardProductBasis (iterate_mono_count g (m := 2) (by decide) R))
      (PureShimuraBounds2.Setup6.scale2 (j := 0) b l (PureShimuraBounds2.Setup6.constantLift b (by decide))))
    exact LinearGroup.EffectiveHeightBounds4.le_of_basis_mem hVSpec n' fun i => Submodule.subset_span ⟨(hVSpec.2 _).1, _, rfl, fun j => by
      rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
      exact ((re E _ (GraphAvoidanceCharts.isBoundedDatum_mono10 s (lt_growth_self g R).le)).2.1 _ _ N v r n' hVSpec j i).trans (by exact_mod_cast v0)⟩
  have s1 := ((GraphAvoidanceCharts.rowspan_bounds_step scaleChain g s (j := 6) (by decide) (k U N n d l)).2 _ (k V N' n' d' l')).1
  obtain ⟨m, m1, hMSpec⟩ := (GraphAvoidanceCharts.rowspan_bounds_step scaleChain g s (j := 7) (by decide) s1).1 _ (compatible_inf (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 idealUnit n).1 (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 idealUnit n').1)
  refine ⟨m, m1, ?_⟩
  have := PrimeFiltrationFamily.projection_level_map_aut (((x.lv E 3).1 _).1 (inv_mem hγ)).1 hMSpec
  rwa [← Submodule.map_inf _ (inj γ), map_inv_map_castMap2] at this

theorem dim_inf_conj_eq (a : OptimalSubvarietyInputs) (tr : frameTransportUnderBasisChange) {γ} (i : MixedShimura2.FixesLowVectors γ) {x : B.P r} (m : x ∈ B.X r) {𝔩 liePrime} (n : MixedShimura2.TorsionMatrixCompatibility 𝔩 x.1) (c : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) :
    MixedShimura2.hFinMod (liePrime ⊓ blockKernel g r) (Siegel2.act2 γ.1 x.1) = MixedShimura2.hFinMod (𝔩 ⊓ blockKernel g r) x.1 := by
  obtain ⟨η, -, -, -, h⟩ := (tr g r B).1 γ i 1 (one_mem _)
  obtain ⟨l', c', e, -, h⟩ := h (𝔩, ⊥)
  obtain ⟨n', -, -, h, -⟩ := h x ⟨n, bot_compatible (paired_point_mem_domain m)⟩
  obtain rfl : liePrime = l'.1 := LieSubalgebra.ext _ _ fun A => (MixedShimura2.lie_conjugacy_inv γ c A).trans (MixedShimura2.lie_conjugacy_inv γ c' A).symm
  have e : l'.2 = ⊥ := e.trans (Submodule.map_bot _)
  rw [mixed_dim_eq_kernel_add_projected a n'.1.2.1, mixed_dim_eq_kernel_add_projected a (l := (𝔩, ⊥)) n.2.1] at h
  simp only [ignoreExtra, e, bot_inf_eq, locus_dim_bot, add_zero] at h
  exact h

theorem flip_mem_of_admissible (a : OptimalSubvarietyInputs) (d : FormCharacterization) {l : B.L r} {x} (h : IsAdmissibleExtension l x) : B.flipFirstBlock x ∈ project2 (ignoreExtra l) := by
  refine realSpan_inf.ge ⟨h.2.2.2, mem_real_coordinate_comap_iff.2 ?_⟩
  have s : MixedShimura2.Special2.depth4 (⊥ : MixedShimura2.Sub r) := fun S u => by rw [(Submodule.mem_bot _).1 u]; exact isSymm_zero
  have k : MixedShimura2.specialHull ⊥ x.1 ≤ l.1 := sup_le (((a.l.hMatrixInput g r).2.2 _ h.1.1).2.1 _ h.1.2.2) (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot _).1 u]
    simp))
  rw [flip_inl]
  exact realSpan_le_realSpan_iff.2 ((hull_comap_eq_partner a d s h.1.1).ge.trans (projected_comap_mono k)) (admissible_minimal_subspace (mem_X h.1.1)).2.2

theorem secondary_main (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) (tr : frameTransportUnderBasisChange) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) : LevelChoiceFromAdaptedBasis := fun F graphSubgroup re g r B R l x s hSAux ad sz => by
  obtain ⟨⟨γ₀, i₀, sp⟩, N, hNSpec, N2⟩ := sz
  have n : TorsionMatrixCompatibility l x := ⟨ad.1.left_combined_of_linear_input a.l, compatible_of_admissible ad.2⟩
  have m : x ∈ B.X r := mem_domain_of_paired_point ad.1.1 ad.2.1
  obtain ⟨gamma, idealUnit, -, t1, t2⟩ := (tr g r B).1 γ₀ i₀ 1 (one_mem _)
  obtain ⟨l', c, e, -, t2⟩ := t2 l
  obtain ⟨n', hNPrimeAux, w', md', -⟩ := t2 x n
  have hInvMembership : PureShimura2.IsAut2 B.E.L B.E.y₀ gamma⁻¹ :=
    (((y.lv B.E 1).1 _).1 (inv_mem (((y.lv B.E 1).1 _).2 ⟨idealUnit, fun i j => by simp⟩))).1
  obtain ⟨f1, f2, -⟩ := mixed_projection_maps_locus_onto a d n'
  have fx : ∀ z ∈ B.X r, act2 gamma⁻¹ (B.flipFirstBlock (modularAction γ₀ 1 z)) = B.flipFirstBlock z := fun z u => by rw [(t1 z u).2, GraphAvoidanceCharts.arithmeticAction_inv_apply2]
  obtain ⟨u1, hTranslateSpec2, hTranslateAux2⟩ := PrimeFiltrationFamily.translateWitt y.lv y.map_arithmeticAction2 hInvMembership f1
  have u4 := PrimeFiltrationFamily.arithmetic_action_mem_mapped_span (γ := gamma⁻¹) (flip_mem_of_admissible a d (hNPrimeAux ad))
  rw [fx x m] at u1 hTranslateSpec2 hTranslateAux2 u4
  have ul : (ignoreExtra l').map (castMap2 gamma⁻¹).mulVecLin ≤ l.2 := (Submodule.map_mono (inf_le_left.trans e.le)).trans (map_inv_map_castMap2 gamma _).le
  have hSComponent := s.2.2.1
  have hCombinedLeft := (left_projection_preserves_bracket B.levelPowerOperator_prod).left_combined_of_linear_input n'.2.1 (V := toGeometricPoint3 B l'.1) (by rw [flip_inl]; exact (projected_comap_dim_and_locus a d n'.1).1)
  obtain ⟨N', hNPrimeSpec, M2⟩ := (GraphAvoidanceCharts.rowspan_bounds_step scaleChain graphSubgroup hSComponent le_rfl (bounded_span_inl_embedding B.e (le_trans (by decide) (le_trans hSComponent.1 (iterate_mono_count graphSubgroup (Nat.zero_le 4) R)))
    (mono (bounded_span_of_parabolic_lie a s (Nat.le_of_add_right_le hSAux) n'.1.2.1 (span_bounded_of_conjugate γ₀ c sp)) ((graphSubgroup.le R).trans (iterate_mono_count graphSubgroup (m := 1) (by decide) R))))).1 _ hCombinedLeft
  obtain ⟨k, k1_2, k2⟩ := level_bound_inf y scaleChain graphSubgroup re hSComponent n'.2 hCombinedLeft (e ▸ PrimeFiltrationFamily.projection_level_map_aut idealUnit N2) M2 (hNSpec.trans (iterate_mono_count graphSubgroup (Nat.zero_le 5) R)) hNPrimeSpec
  refine ⟨(ignoreExtra l').map (castMap2 gamma⁻¹).mulVecLin, ⟨ad.1, u1.1, u1.2.1, u4⟩, Set.ext fun z => ⟨fun h => ⟨h.1, locus_mono ul h.2⟩, fun h => ⟨h.1,
    hTranslateSpec2.le ⟨_, f2 _ (w'.le ⟨z, h, rfl⟩), fx z (mem_domain_of_paired_point h.1.1 h.2.1)⟩⟩⟩,
    ⟨k, k1_2.trans (iterate_mono_count graphSubgroup (n := 99) (by decide) R), PrimeFiltrationFamily.projection_level_map_aut hInvMembership k2⟩, fun γ i η o z hZSpec hOneLeZ2 hMembership => ?_⟩
  obtain ⟨𝔩, c₁⟩ := MixedShimura2.exists_conjugate_lie2 a.G γ l.1
  obtain ⟨p1, -, p2, -⟩ := (MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l i c₁).2.2 x.1 m.1
  obtain ⟨translatedWitness, hTranslateSpec, hTranslateAux⟩ := PrimeFiltrationFamily.translateWitt y.lv y.map_arithmeticAction2 (((y.lv B.E 3).1 η).1 o).1 u1
  rw [p2] at hOneLeZ2 ⊢
  rw [hTranslateSpec] at hMembership ⊢
  obtain ⟨r1, r2, -⟩ := (a.l.hPartitionInput g r _ _ (p1 n.1)).2.1 _ hOneLeZ2
  obtain ⟨hImageEq, hImageAux⟩ := (y.energyBounds _ _ _ translatedWitness).1 _ hMembership
  refine ⟨(𝔩, _), ⟨r1, hImageEq⟩, ?_, Set.ext fun w => ?_⟩
  · rw [mixed_dim_eq_kernel_add_projected a (l := (𝔩, _)) r1.2.1, ← md', mixed_dim_eq_kernel_add_projected a n'.1.2.1]
    exact add_le_add ((kernel_inf_dim_constant_on_locus a (p1 n.1) hOneLeZ2).trans ((dim_inf_conj_eq a tr i m n.1 c₁).trans (dim_inf_conj_eq a tr i₀ m n.1 c).symm)).le
      ((locus_dim_mono inf_le_left).trans (hImageAux.trans (hTranslateAux.trans hTranslateAux2)).le)
  · have hProjectionEq := PrimeFiltrationFamily.lie_domain_eq_of_admissible (D := B.E) hMembership.2
    exact ⟨fun h => ⟨mem_domain_of_paired_point h.1.1 h.2.1, r2.le h.1, hProjectionEq.le h.2⟩, fun h => ⟨r2.ge h.2.1, hProjectionEq.ge h.2.2⟩⟩
end ShimuraComponentBounds.H.LevelChoiceProof
