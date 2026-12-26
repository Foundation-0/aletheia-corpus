/- Reading edition
Counts special sets of bounded size by fibres of parameter maps. It proves fibres are
definable and countable, and bounds the number of sets by an orbit count times a cover
count.
-/

import P.SpecialSubvarieties.H.HomogeneousDefinableSets
import P.PureShimura.S.SiegelFinitenessReductionLemmas

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.extendedDegree
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MixedShimura3.T MixedShimura3.J MvPolynomial Filter Topology Metric Matrix
open Siegel2 (NonzeroScalarProportional IsHolomorphicAtIdentity)
open Siegel2.F (embed2)
open MixedShimura2 (FixesLowVectors co modular_uniform_below_budget UpperIndex)
open MixedShimura2.N (projectively_equivalent_symm monomial_map_apply mem_closed_of_proportional subset_of_closed6)
open MixedShimura2.C (projectively_equivalent_trans)
open MixedShimura2.SymmetricOrbitExtensions (box HasSmallLieGenerators)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M b c e N : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ}

def IsAdmissiblePoint2 (b : ℕ) (p : B.P r) : Prop := ZilberPink3.JordanSl2Decomposition p.1 ∧ PureShimuraBounds2.LevelFunction B.D b p.2
def complexDimension2 (l : B.L r) : Set (B.P r) := {z | IsAdmissibleExtension l z}
theorem admissible_locus_subset {l : B.L r} : complexDimension2 l ⊆ B.X r := fun _ h => MixedShimura3.L.mem_domain_of_paired_point h.1.1 h.2.1

theorem consequence_of_common_and_shared {D : Datum2} {U : RationalSubspace D.n} {y v} (o : D.TorsionMatrixCompatibility U y) (h : D.IsCellProjection U N v) :
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin = U := by
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := PrimeFiltrationFamily.mem_of_forall_int_mem (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← PrimeFiltrationFamily.int_cast_mulVec_rat]; exact (h.2 a).1
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩
  have z := PrimeFiltrationFamily.trace_form_nondegenerate o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := PrimeFiltrationFamily.mem_of_forall_int_mem (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (killingMatrix2 D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h.2 a).2 w hw
        rw [PrimeFiltrationFamily.int_cast_mulVec_rat] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.1.ne')]

theorem exists_finite_dimension_cover (x : LieAndAnalyticInputs) (ms : HasSmallLieGenerators g r e) {b' : ℕ} (gatherAt : ∀ y : B.P r, IsAdmissiblePoint2 b y → PureShimuraBounds2.LevelFunction B.E b' (B.flipFirstBlock y)) (smul_of_isIntegral : PureShimuraBounds2.projectionEntryBound B.E b' c) (N : ℕ) :
    ∃ 𝒩 : Finset (Set (B.P r)), 𝒩.card ≤ (N + 2) ^ ((2 + e) * ((g + r + (g + r)) * (g + r + (g + r)) * ((g + r + (g + r)) * (g + r + (g + r)))) +
      (2 * c + 2) * (B.E.n * B.E.n)) ∧ ∀ l y, IsAdmissiblePoint2 b y → IsAdmissibleExtension l y → SizeAtMost2 l N → complexDimension2 l ∈ 𝒩 := by
  classical
  refine ⟨(box (g + r) ((N + 2) ^ e) ×ˢ Fintype.piFinset fun _ : Fin B.E.n × Fin B.E.n => Finset.Icc (-((c * N ^ 2 : ℕ) : ℤ)) (c * N ^ 2 : ℕ)).image
    fun t => {z | z.1 ∈ MixedShimura2.SymmetricOrbitExtensions.hermitianDomain2 t.1 ∧ B.E.IsAdmissibleExtension (LinearMap.range ((of fun i j => t.2 (i, j)).map (Int.cast : ℤ → ℚ)).mulVecLin) (B.flipFirstBlock z)},
    Finset.card_image_le.trans ?_, fun l y q ad ⟨s, N', s1, s2⟩ => ?_⟩
  · rw [Finset.card_product, pow_add, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul _ (2 * c + 2),
      Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul (ZilberPink3.S.card_box_pow_le _ _ _) (Nat.pow_le_pow_left ?_ _)
    have := ZilberPink3.S.scale2 (2 * c) N 2
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (N.le_add_right 2) 2)
    rw [mul_assoc] at *
    omega
  obtain ⟨h, h1, h2⟩ := ms _ _ N q.1 ad.1 s
  have n := L.compatible_of_admissible ad.2
  obtain ⟨v, p⟩ := ((x.overflow_le_bucket_capacity _ _ _ n).2.1 N').1 s2
  have dt : MixedShimura2.N.chartData2 (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = MixedShimura2.degreeBlock l.1 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  refine Finset.mem_image.2 ⟨(fun x => h x.1 x.2.1 x.2.2, fun x => v x.1 x.2), Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun x =>
    Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 x.1 x.2.1 x.2.2)), Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1
      ((smul_of_isIntegral _ _ _ _ (gatherAt y q) n p _ _).trans (by exact_mod_cast Nat.mul_le_mul_left c (Nat.pow_le_pow_left s1 2))))⟩,
    Set.ext fun z => and_congr ?_ (iff_of_eq (congrArg (B.E.IsAdmissibleExtension · (B.flipFirstBlock z)) (consequence_of_common_and_shared n p)))⟩
  rw [MixedShimura2.SymmetricOrbitExtensions.hermitianDomain2, dt]
  exact ⟨fun u => ⟨u.1, ad.1.2.1, u.2⟩, fun u => ⟨u.1, u.2.2⟩⟩

def ArithmeticComputability (Θ : B.P r → κ → ℂ) (b K : ℕ) : Prop := ∀ (l : B.L r) V (T : Finset (B.P r)), GrowthBounds.IsCutOutByHomogeneousEquations (B.X r) Θ Set.univ b V →
  (∀ p ∈ T, ZilberPink3.JordanSl2Decomposition p.1 ∧ PureShimuraBounds2.LevelFunction B.D b p.2 ∧ IsAdmissibleExtension l p ∧ p ∈ V) → K < T.card →
    ∃ x : ℂ → B.P r, LocalModelGrowth x ∧ x 0 ∈ T ∧ ∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ IsAdmissibleExtension l (x t)
def parameterFiber (D : MixedShimura2.AsympMonotone g r M 𝔲) (θ : Vec2 B.D.n ℝ → κ → ℂ) {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ)
    (Z : MixedShimura2.coefficientSpace g r M 𝔲) (z : B.P r) : Prop := z.1 ∈ Z.CoordPolynomial ∩ Z.Z ∧ stateAt D.θ θ z c₀ ≠ 0 ∧ embed2 (stateAt D.θ θ) c₀ z ∘ j = s

variable (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) {c₁ : ℝ} {𝒯} (hg : MixedShimura2.Good g M c₁ 𝒯) {blockFamily2} (hb : B.D.Base M θ blockFamily2)
include a hb
theorem card_admissible_finset_le_of_countable (x₀ : LieAndAnalyticInputs) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) {K : ℕ} (cn : ArithmeticComputability (stateAt (co (r := r) M) θ) b K) {W : B.P r → Prop} (h : paddedTensor (B.X r) (stateAt (co M) θ) b W) (l : B.L r)
    (height_bound_of_offdiag : {z ∈ complexDimension2 l | W z}.Countable) (T : Finset (B.P r)) (hT : ∀ p ∈ T, IsAdmissiblePoint2 b p ∧ IsAdmissibleExtension l p ∧ W p) : T.card ≤ K := by
  obtain ⟨P, ι, _, U, h1, h2, h3⟩ := h
  refine not_lt.1 fun k => ?_
  have m := fun p o => (h3 p (admissible_locus_subset (hT p o).2.1)).1 (hT p o).2.2
  obtain ⟨x, x1, hXCondition, hXConclusion⟩ := cn l _ T h1.cut2 (fun p o => ⟨(hT p o).1.1, (hT p o).1.2, (hT p o).2.1, admissible_locus_subset (hT p o).2.1, (m p o).1⟩) k
  obtain ⟨y, theta_mem_projective_cone, -, y2, -⟩ := shrink_curve_to_eventual x₀ exists_singleton_norm_lower_bound x1 (P := fun z => z ∈ complexDimension2 l ∧ W z) (by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k => (h2 k).ev
      (fun i => (MixedShimura2.N.theta_holomorphic_of_disc a.b x1.1 M i.1).mul (growth_theta_holomorphic x1 hb i.2)) (mem_X2 x1) ((m _ hXCondition).2 k)] with t t1 t2
    exact ⟨(hXConclusion t t1).2, (h3 _ (hXConclusion t t1).1.1).2 ⟨(hXConclusion t t1).1.2, t2⟩⟩)
  obtain ⟨t, t1, t2⟩ := theta_mem_projective_cone.2.2.2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  exact t2 (eq_of_coords_eq2 x₀ (mem_X2 theta_mem_projective_cone t t1) (mem_X2 theta_mem_projective_cone 0 z0) (funext fun i => (height_bound_of_offdiag.image fun z => lexKey z i).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t w => ⟨_, y2 t w, rfl⟩) ((convex_ball _ _).isPreconnected.image _ (growth_coords_holomorphic theta_mem_projective_cone i).continuousOn)
    ⟨t, t1, rfl⟩ ⟨0, z0, rfl⟩))
include hg
theorem orthogonal_modularAction {γ δ} (u : γ ∈ MixedShimura2.degree_closure_realization g r M) (v : δ ∈ B.D.level2 M) {z : B.P r} (m : z ∈ B.X r) (m' : modularAction γ δ z ∈ B.X r) :
    NonzeroScalarProportional (stateAt (co M) θ z) (stateAt (co M) θ (modularAction γ δ z)) :=
  tensor_proportional2 ((((a.b.hMLeB2 g r M _ _ hg).mem _).1 u).2 _ m.1) ((hb.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩)
section
variable {D : MixedShimura2.AsympMonotone g r M 𝔲} {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ) {Z : MixedShimura2.coefficientSpace g r M 𝔲}
  (d1 : ∀ i, (D.α i).degree < b) (d2 : ∀ i, (Z.β' i).degree < b)
include d1 d2
theorem parameter_fiber_definable : paddedTensor (B.X r) (stateAt (co M) θ) b (parameterFiber D θ c₀ j s Z) := by
  have n : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ θ z.2 ≠ 0 := fun z m => ⟨MixedShimura2.C.co_ne_zero (a.b.hMLeB2 g r M _ _ hg) m.1, hb.model.ne _ m.2⟩
  refine ⟨fun z => ∀ o, Sum.elim (fun i z => stateAt D.θ θ z (j i) = s i * stateAt D.θ θ z c₀)
      (fun i (z : B.P r) => MixedShimura2.monomialMap Z.β (co M z.1) i = MixedShimura2.monomialMap Z.β' (co M z.1) i) o z, _, inferInstance,
    Sum.elim (fun (_ : Unit) z => stateAt D.θ θ z c₀ = 0) (Sum.elim (fun i z => MixedShimura2.monomialMap Z.β (co M z.1) i = 0)
      fun i z => MixedShimura2.monomialMap Z.β' (co M z.1) i = 0), scaledOrbitSet.all ?_, ?_, fun z m => ?_⟩
  · rintro (i | i)
    · refine (segre_closed_of_scaled_vanishing n (isHomogeneous_monomial 1 (D.hom (j i).1 c₀.1).1) ((isHomogeneous_monomial 1 rfl).C_mul (s i)) (d1 c₀.1)
        (j i).2 c₀.2).congr fun z _ => ?_
      rw [map_mul, eval_C, ← monomial_map_apply, ← monomial_map_apply, mul_assoc]; rfl
    · refine (definable_eval_eq n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_monomial 1 rfl) (d2 i)).congr fun z _ => ?_
      rw [← monomial_map_apply, ← monomial_map_apply]; rfl
  · rintro (i | i | i)
    · refine (segre_closed_of_scaled_vanishing n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d1 c₀.1) c₀.2 c₀.2).congr fun z _ => ?_
      rw [map_zero, zero_mul, ← monomial_map_apply]; rfl
    · refine (definable_eval_eq n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← monomial_map_apply]; rfl
    · refine (definable_eval_eq n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← monomial_map_apply]; rfl
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, hMulLeftLe⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun hMulLeftLe i), congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1,
    fun i => (a1.2 i).2⟩, fun ⟨⟨a1, a2⟩, a3, hMulLeftLe, hPointwiseRight⟩ => ⟨⟨⟨m.1, fun i => ⟨hMulLeftLe i, hPointwiseRight i⟩⟩, m.1, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩⟩
theorem parameter_fiber_countable {S : Set (B.P r)} (hSubset48 : S ⊆ B.X r)
    (hc : (embed2 (stateAt D.θ θ) c₀ '' {τ ∈ S | stateAt D.θ θ τ c₀ ≠ 0 ∧ embed2 (stateAt D.θ θ) c₀ τ ∘ j = s}).Countable) :
    {z ∈ S | parameterFiber D θ c₀ j s Z z}.Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ B.X r | parameterFiber D θ c₀ j s Z T ∧ embed2 (stateAt D.θ θ) c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨_, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, hSubset48 h.1, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ B.X r | parameterFiber D θ c₀ j s Z T ∧ embed2 (stateAt D.θ θ) c₀ T = x} with e | ⟨T₁, a0, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have := countable_group_pairs (B := B) (r := r)
  refine ((Set.countable_univ (α := Siegel2.SubFamily (g + r) × IntGL B.D.n)).image2 ((a.b.degBound3 g r M _ _ hg 𝔲 D).2 Z T₁.1 a1.1.1).2.1
    fun γ T => modularAction γ.1 γ.2 (T, T₁.2)).mono fun T ⟨a3, a2, e⟩ => ?_
  obtain ⟨p1, p2⟩ := MixedShimura3.M.proportional_of_segre_proportional (u := D.θ T₁.1) (u' := D.θ T.1) (v := θ T₁.2) (v' := θ T.2) ⟨stateAt D.θ θ T c₀ / stateAt D.θ θ T₁ c₀,
    div_ne_zero a2.2.1 a1.2.1, funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [embed2, Pi.smul_apply, smul_eq_mul, stateAt, htPos2]; ring)⟩ (Function.ne_iff.2 ⟨c₀, a2.2.1⟩)
  obtain ⟨γ, hGammaCondition, T', hTCondition, first_index_card_le_two_pow_T⟩ := (D.sep _ a0.1 _ a3.1).1 p1
  obtain ⟨δ, hNormPowBound2, hDeltaRelation⟩ := (hb.sep _ a0.2 _ a3.2).1 p2
  obtain rfl : T = modularAction γ δ (T', T₁.2) := Prod.ext first_index_card_le_two_pow_T hDeltaRelation
  exact ⟨(γ, δ), trivial, T', ⟨hTCondition, (((parameter_fiber_definable a hg hb c₀ j s d1 d2).admissible_of_choice (z := (T', T₁.2)) ⟨hTCondition.1, a0.2⟩ a3
    (orthogonal_modularAction a hg hb hGammaCondition hNormPowBound2 ⟨hTCondition.1, a0.2⟩ a3)).2 a2).1.2⟩, rfl⟩
end

variable (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (h3 : 3 ∣ M) (red : ∀ z ∈ B.X r, ∃ γ, FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 3, IsAdmissiblePoint2 b (modularAction γ δ z))
  {G : Finset (Siegel2.SubFamily (g + r) × IntGL B.D.n)} (hG : ∀ γ, FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, ∃ t ∈ G, FixesLowVectors t.1 ∧ t.2 ∈ B.D.level2 3 ∧
    t.1⁻¹ * γ ∈ MixedShimura2.degree_closure_realization g r M ∧ t.2⁻¹ * δ ∈ B.D.level2 M) {𝒩 : Finset (Set (B.P r))} (hCover49 : ∀ l y, IsAdmissiblePoint2 b y → IsAdmissibleExtension l y → SizeAtMost2 l N → complexDimension2 l ∈ 𝒩)
include x₀ trace_mul_neg l1 red hG hCover49
theorem norm2 {S : Set (B.P r)} (h : KernelTestBounds M S N) {q : B.P r} (hq : q ∈ S) : ∃ t ∈ G, ∃ l y, FixesLowVectors t.1 ∧ t.2 ∈ B.D.level2 3 ∧ complexDimension2 l ∈ 𝒩 ∧ IsAdmissiblePoint2 b y ∧
    IsAdmissibleExtension l y ∧ NonzeroScalarProportional (stateAt (co M) θ q) (stateAt (co M) θ (modularAction t.1⁻¹ t.2⁻¹ y)) ∧ S = MixedDatum.levelOrbit M (modularAction t.1⁻¹ t.2⁻¹ '' complexDimension2 l) := by
  have L := (l1 g r B).2
  have wd : ∀ l x, IsAdmissibleExtension l x → pairedLocus l x = complexDimension2 l := fun l x h => Set.ext ((L l x).1 h).2
  have mm : ∀ {γ δ}, γ ∈ MixedShimura2.degree_closure_realization g r M → δ ∈ B.D.level2 M → ∀ p ∈ B.X r, modularAction γ δ p ∈ B.X r := fun u v p h =>
    ⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l (MixedShimura2.fixes_low_of_mem_level_group a.l u) h.1, HasLocalProductExpansion.arithmeticAction_mem_of_terms x₀.lv v h.2⟩
  obtain ⟨l, x, a₀, z, rfl⟩ := h
  rw [wd l x a₀] at hq ⊢
  obtain ⟨ε, e1, ε', e2, x, ad, rfl⟩ := hq
  obtain ⟨γ, i, δ, d, hReductionRelation⟩ := red x (admissible_locus_subset ad)
  obtain ⟨_, -, -, -, t⟩ := (trace_mul_neg g r B).1 γ i δ d
  obtain ⟨l', -, -, t1, t2⟩ := t l
  obtain ⟨-, hTransfer, hComparison2, -⟩ := t2 x ((L l x).1 ad).1
  rw [wd l x ad, wd l' _ (hTransfer ad)] at hComparison2
  obtain ⟨t, u1, hTRelation, hTCondition2, u4, hTConclusion⟩ := hG γ i δ d
  refine ⟨t, u1, l', modularAction γ δ x, hTRelation, hTCondition2, hCover49 _ _ hReductionRelation (hTransfer ad) (t1 N z), hReductionRelation, hTransfer ad, ?_, ?_⟩
  · rw [← actOn_mul a i (MixedShimura2.fixes_low_inv a.l hTRelation) _ _ (admissible_locus_subset ad)]
    exact projectively_equivalent_trans (projectively_equivalent_symm (orthogonal_modularAction a hg hb e1 e2 (admissible_locus_subset ad) (mm e1 e2 _ (admissible_locus_subset ad)))) (orthogonal_modularAction a hg hb u4 hTConclusion (admissible_locus_subset ad) (mm u4 hTConclusion _ (admissible_locus_subset ad)))
  · rw [← hComparison2, Set.image_image, Set.image_congr fun y (h : y ∈ complexDimension2 l) => (actOn_mul a i (MixedShimura2.fixes_low_inv a.l hTRelation) _ _ (admissible_locus_subset h)).symm]
    refine Set.Subset.antisymm ((orbit_hull_mono fun y hy => ?_).trans (orbit_is_invariant_family a ?_)) ((orbit_hull_mono ?_).trans (orbit_is_invariant_family a admissible_locus_subset))
    · exact ⟨_, inv_mem u4, _, inv_mem hTConclusion, _, ⟨y, hy, rfl⟩, (action_inv_cancel4 a (MixedShimura2.fixes_low_of_mem_level_group a.l u4) _ (admissible_locus_subset hy)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mm u4 hTConclusion _ (admissible_locus_subset hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, u4, _, hTConclusion, y, hy, rfl⟩

theorem card_special_sets_le : {S : Set (B.P r) | SpecialSet2 M 𝔲 S ∧ KernelTestBounds M S N}.ncard ≤ G.card * 𝒩.card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => MixedDatum.levelOrbit M (modularAction x.1.1⁻¹ x.1.2⁻¹ '' x.2))))
  obtain ⟨l, T, ad, -, e⟩ := id h.2
  obtain ⟨t, a1, l, -, -, -, a2, -, -, -, a3⟩ := norm2 a x₀ hg hb trace_mul_neg l1 red hG hCover49 h.2
    (e.ge (mem_orbit_hull (((((l1 g r B).2 l T).1 ad).2 T).2 ad)))
  exact Finset.mem_image.2 ⟨(t, complexDimension2 l), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem special_count_bound (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) {K w : ℕ} (cn : ArithmeticComputability (stateAt (co (r := r) M) θ) b K) (D : MixedShimura2.AsympMonotone g r M 𝔲) (d1 : ∀ i, (D.α i).degree < b) (d3 : 1 < b)
    {S : Set (B.P r)} (cl : Siegel2.F.Closed2 (B.X r) (Siegel2.F.coordForm (stateAt D.θ θ)) S) (h : KernelTestBounds M S N) (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ)
    (s : Fin w → ℂ) (hc : (embed2 (stateAt D.θ θ) c₀ '' {τ ∈ S | stateAt D.θ θ τ c₀ ≠ 0 ∧ embed2 (stateAt D.θ θ) c₀ τ ∘ j = s}).Countable)
    (Q : Finset (B.P r)) (h1 : ∀ p ∈ Q, p ∈ S ∧ stateAt D.θ θ p c₀ ≠ 0 ∧ embed2 (stateAt D.θ θ) c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, NonzeroScalarProportional (stateAt D.θ θ p) (stateAt D.θ θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (UpperIndex r → Siegel2.LayeredIndex g M) * (G.card * 𝒩.card)) := by
  classical
  have hDetProd2 := a.b.hMLeB2 g r M _ _ hg
  choose Z hOneLeZ2 dvd_of_hat_eq_zero using MixedShimura2.C.exists_linear_coordinate_chart (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree < b := fun o i => (hOneLeZ2 o i).trans_lt d3
  obtain ⟨n, hn⟩ := MixedShimura2.C.exists_common_monomial_degree D
  have key : ∀ p : Q, ∃ o, ∃ t ∈ G, ∃ l y, FixesLowVectors t.1 ∧ t.2 ∈ B.D.level2 3 ∧ complexDimension2 l ∈ 𝒩 ∧ IsAdmissiblePoint2 b y ∧ IsAdmissibleExtension l y ∧
      S = MixedDatum.levelOrbit M (modularAction t.1⁻¹ t.2⁻¹ '' complexDimension2 l) ∧ parameterFiber D θ c₀ j s (Z o) (modularAction t.1⁻¹ t.2⁻¹ y) ∧
        NonzeroScalarProportional (stateAt D.θ θ p) (stateAt D.θ θ (modularAction t.1⁻¹ t.2⁻¹ y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := subset_of_closed6 cl a1
    choose o ho using (hDetProd2.off p.1 m.1).2
    obtain ⟨first_index_card_le_two_pow_T, -, -, _, -, hNormPowBound2⟩ := (a.b.degBound3 g r M _ _ hg 𝔲 D).2 _ p.1 (dvd_of_hat_eq_zero o p.1 m.1 ho)
    obtain ⟨-, -, -, hMatrixConclusion⟩ := ((a.l.hMatrixInput g r).2.2 p.1 m.1).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, hqMemFiber, hqMemZ⟩ : ∃ q ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p.1, q ∈ (Z o).Z :=
      ⟨_, hMatrixConclusion.ge ⟨_, (hNormPowBound2.self_of_nhdsWithin m.1).1, rfl⟩, (hNormPowBound2.self_of_nhdsWithin m.1).2⟩
    have hPairRelation : NonzeroScalarProportional (stateAt D.θ θ p) (stateAt D.θ θ (q, p.2)) :=
      tensor_proportional2 ((D.sep _ m.1 q hqMemFiber.1).2 (MixedShimura2.mem_orbit_hull _ hqMemFiber)) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    obtain ⟨t, ht, l, y, i, d, theta_mem_projective_cone, y2, hYRelation, hModelInput, hModelAux⟩ := norm2 a x₀ hg hb trace_mul_neg l1 red hG hCover49 h (mem_closed_of_proportional cl a1 (b := (q, p.2)) ⟨hqMemFiber.1, m.2⟩ hPairRelation)
    have m' : modularAction t.1⁻¹ t.2⁻¹ y ∈ B.X r := subset_of_closed6 cl (hModelAux.ge (mem_orbit_hull ⟨y, hYRelation, rfl⟩))
    obtain ⟨hModelLeft, hModelRight⟩ := MixedShimura3.M.proportional_of_segre_proportional hModelInput (tensor_ne_zero4 (MixedShimura2.C.co_ne_zero hDetProd2 m'.1) (hb.model.ne _ m'.2))
    refine ⟨o, t, ht, l, y, i, d, theta_mem_projective_cone, y2, hYRelation, hModelAux, ((parameter_fiber_definable a hg hb c₀ j s d1 (d2 o)).admissible_of_choice (z := (q, p.2)) ⟨hqMemFiber.1, m.2⟩ m' hModelInput).1
      ⟨⟨first_index_card_le_two_pow_T hqMemFiber, hqMemZ⟩, ?_⟩, projectively_equivalent_trans hPairRelation (tensor_proportional2 (MixedShimura2.C.proportional_homogeneous_monomials hn hModelLeft) hModelRight)⟩
    obtain ⟨t, t0, e⟩ := hPairRelation
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, embed2, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o t k1_2 l y k2 hLower8 hPowEq19 hMulLe18 hWitness34 hMulLe19 hMatch3 hEquiv6 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := UpperIndex r → Siegel2.LayeredIndex g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, t p, complexDimension2 (l p))) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨k1_2 p, hPowEq19 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ t p = t p₁ ∧ complexDimension2 (l p) = complexDimension2 (l p₁) := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  have i := MixedShimura2.fixes_low_inv a.l (k2 p₁)
  have height_bound_of_offdiag := (parameter_fiber_countable a hg hb c₀ j s d1 (d2 (o p₁)) (subset_of_closed6 cl) hc).image (modularAction (B := B) (t p₁).1⁻¹⁻¹ (t p₁).2⁻¹⁻¹)
  replace height_bound_of_offdiag : {z ∈ complexDimension2 (l p₁) | parameterFiber D θ c₀ j s (Z (o p₁)) (modularAction (t p₁).1⁻¹ (t p₁).2⁻¹ z)}.Countable := by
    refine height_bound_of_offdiag.mono fun z u => ?_
    exact ⟨_, ⟨(hMulLe19 p₁).ge (mem_orbit_hull ⟨z, u.1, rfl⟩), u.2⟩, action_inv_cancel4 a i _ (admissible_locus_subset u.1)⟩
  have := card_admissible_finset_le_of_countable a hb x₀ exists_singleton_norm_lower_bound cn ((parameter_fiber_definable a hg hb c₀ j s d1 (d2 (o p₁))).pull (modularAction_linearizable a x₀ hg.grading_rep.1 (dvd_trans ⟨2, rfl⟩ hg.grading_rep.2.1) hb i
    (inv_mem (hLower8 p₁)))) (l p₁) height_bound_of_offdiag (U.image y)
    (Finset.forall_mem_image.2 fun p hp => ⟨hMulLe18 p, (hU p hp).2.2.le (hWitness34 p), by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact hMatch3 p⟩)
  rw [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (projectively_equivalent_trans (hEquiv6 p) (by
    rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact projectively_equivalent_symm (hEquiv6 p'))))] at this
  omega
end ShimuraComponentBounds.extendedDegree
