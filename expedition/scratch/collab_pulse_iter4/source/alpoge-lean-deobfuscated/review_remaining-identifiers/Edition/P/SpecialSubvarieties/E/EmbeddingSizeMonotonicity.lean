/- Reading edition
Shows smallness predicates on Lie data, coordinate data and embeddings are monotone in the
bound, that height bounds give bounded coordinates, and that bounded period embeddings
exist for wrapped growth functions.
-/

import P.SpecialSubvarieties.Z.ZilberPinkReductionStatements
import P.SpecialSubvarieties.B.BoundedLieEmbeddingData

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.E
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight Set
open MixedShimura3.S hiding exists_symplectic_basis_of_nondegenerate2 ArithmeticCompatibleForms
open PureShimuraBounds2 (ScaleAtLeast65536 A flagWeightsSatisfy hasBoundedCoords MonotoneWithAckermannLowerBound hxPolar isBoundedDatum ReducedFourVertexData)
open Siegel2 (coefficientNorm2)
open MixedShimura2 (toSubmodule2 LieBlockAlgebraStatement MixedCoordinateStatement ComplexStructureEquivariance siegelBlockMatrices)
variable {n m g r i j a b R : ℕ} {D : ActionCompatibilityData n} {F : ℕ → ℕ}

theorem copyIndex (l : coefficientNorm2) (M : LieBlockAlgebraStatement) (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance) {y₀ v₀ s₀} (h : IsHodgeGenerator D y₀) (hWitness : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) {L' : LieLattice2 m} {α β}
    (A : IntegralAdjoints D L' α β) (k : depth4 D g r) (S : SeparatedByPoints D k.χ) (p : ∀ j, MixedShimura3.S.ArithmeticCompatibleForms D y₀ (splitting_map ℝ (k.χ j))) {IsDirectSumDecomposition E ρ π e sg pr μ₀}
    (o : hermitianDomain2 D μ₀ = hermitianDomain2 D (periodPoint D y₀ v₀ s₀)) : ∃ ε : CoordinateRankEmbedding D μ₀ r ⟨⟨m, L', _, A.periodPoints2 h⟩, IsDirectSumDecomposition, E, ρ, π, e, sg, pr⟩ (D.u.map (k.s ℚ)),
      ε.ρ = k.ρ ℚ M ∧ ε.α = α := by
  have c : ∀ x i j, k.ρ ℚ M x (MixedShimura2.e3 g r (.inl i)) (MixedShimura2.e3 g r (.inr (.inr j))) = (hqMem3 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [depth4.ρ, depth4.ρ₀, toSubmodule2, MixedShimura2.matrixBlock, depth4.v]
  have c' : ∀ (v : Fin r → Vec2 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (MixedShimura2.e3 g r (.inl i)) (MixedShimura2.e3 g r (.inr (.inr j)))) =
      ∑ j, hqMem3 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ siegelBlockMatrices g r ×ˢ PureShimura2.hermitianDomain2 L' (hqMem3 ℝ α *ᵥ y₀) ∧ permutationTags x.2 = I • hqMem3 ℂ α *ᵥ μ ∧ MixedShimura2.inducedMap x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.rho_ad_eq_commutator M (normalizedDeviationSum h) x⟩, ⟨A.rank_eq2, k.inj S M A h, ?_, fun x q => (A.mul_vec_eq_zero_iff_central_grade_zero (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.f_mul_vec_mem_grade_one u, (c' _).trans (k.sum_e_mul_vec_f_mul_vec u)⟩⟩, fun s q d i => ?_⟩, rfl, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.hRhoMulLe2 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.hRhoMulLe2 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.blockA_mem_symplectic (normalizedDeviationSum h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (MixedShimura2.lowerRightBlock2 g r), ← ratCastVec_rat D.w, k.rho_eq_block_components, MixedShimura2.lowerRightBlock2,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.block_eq_rho_iff M).2 ⟨(k.rank_zero_or_weight_degree_one (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [slotDegree_projZero, q]; simp [slotDegree]
    · simp [proj_of_mem_grade_zero w0, k.annihilates_weight_vector S]
  · have := k.rel (μ := μ) S M A h l hCubeMul hwLe p hWitness hs
    rw [o, show ∑ i, μ i • MixedShimura2.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.sum_single_rho M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (graph_injOn_siegel_block l M hCubeMul hwLe q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.F_E_mulVec, projections_of_mem_grade_one (a j), projections_of_mem_grade_one (b j), -mulVec_mulVec] using
      congrArg (hqMem3 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (projections_of_mem_grade_two q).2.2, (proj_of_mem_grade_zero (leadingSubstitution w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.hRhoMulLe2 M q, toSubmodule2, MixedShimura2.matrixBlock, depth4.s, projections_of_mem_grade_two q, ratCastVec_rat] using d (MixedShimura2.e3 g r (.inr (.inl j))) (MixedShimura2.e3 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem ackIterate_le_grading (g : MonotoneWithAckermannLowerBound F) (B : ScaleAtLeast65536 R) (k : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j ((scaleOfGrowthBound g B).affineLineGrading i) ≤ (scaleOfGrowthBound g B).affineLineGrading k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  exact (aLeM g (by omega) _).trans (Function.iterate_add_apply F m i R).ge
theorem hasBoundedCoords_mono {K β : Type} [Field K] [PureShimuraBounds2.FiniteCoords K β] {x : β} (h : hasBoundedCoords K a x) (l : a ≤ b) : hasBoundedCoords K b x := fun j => alg_bound_mono (h j) l
theorem reducedFourVertexData_mono {σ τ : Type} {α : Matrix σ τ ℚ} (h : ReducedFourVertexData a α) (l : a ≤ b) : ReducedFourVertexData b α := fun i j => alg_bound_mono (h i j) l
theorem small_lie_mono {L : LieLattice2 n} (h : PureShimuraBounds2.Small2 L a) (l : a ≤ b) : PureShimuraBounds2.Small2 L b := ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Nat.cast_le.2 l)⟩
theorem isBoundedDatum_mono8 {D : Datum2} (h : isBoundedDatum D a) (l : a ≤ b) : isBoundedDatum D b := ⟨h.1.trans l, small_lie_mono h.2.1 l, hasBoundedCoords_mono h.2.2 l⟩
theorem bounded_mono241 {B : MixedDatum g} (h : IsBoundedContext B a) (l : a ≤ b) : IsBoundedContext B b := ⟨isBoundedDatum_mono8 h.1 l, isBoundedDatum_mono8 h.2.1 l, isBoundedDatum_mono8 h.2.2.1 l, fun i => reducedFourVertexData_mono (h.2.2.2 i) l⟩
theorem heightAtMost_mono2 {x : Vec2 n ℚ} (h : HeightAtMost2 a x) (l : a ≤ b) : HeightAtMost2 b x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem bounded_coords_of_height {x : Vec2 n ℚ} (h : HeightAtMost2 a x) : hasBoundedCoords ℚ a x := fun i => flagWeights_of_num_den_le (h i.1).1 (h i.1).2
theorem small_datum_mono (h : Small2 D a) (l : a ≤ b) : Small2 D b := ⟨h.1.trans l, (small_lie_mono ⟨h.1, h.2.1⟩ l).2, heightAtMost_mono2 h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ q => ⟨q.1, heightAtMost_mono2 q.2 l⟩)⟩
theorem separated_bound_mono {μ₀} {B : MixedDatum g} {𝔲} {e : CoordinateRankEmbedding D μ₀ r B 𝔲} (h : separatedImageBound e a) (l : a ≤ b) : separatedImageBound e b :=
  ⟨small_datum_mono h.1 l, h.2.1.trans l, bounded_mono241 h.2.2.1 l, reducedFourVertexData_mono h.2.2.2.1 l, fun i => reducedFourVertexData_mono (h.2.2.2.2.1 i) l, h.2.2.2.2.2.trans
    (Submodule.span_mono fun _ q => ⟨q.1, q.2.imp fun _ q => ⟨fun i j => (q.1 i j).trans (Nat.cast_le.2 l), q.2⟩⟩)⟩
theorem certificateBoxes {s : Sc} (h : Small2 D a) (l : a ≤ s.R) : BoxRow s D.L 0 ∧ smallCols ℚ s D.w 0 := ⟨⟨small_lie_mono ⟨h.1, h.2.1⟩ l⟩, ⟨hasBoundedCoords_mono (bounded_coords_of_height h.2.2.1) l⟩⟩

theorem embedding_bounds_exist (x : OptimalSubvarietyInputs) (γ : MonotoneWithAckermannLowerBound F) (hyPos : PureShimuraBounds2.approxPoint F) (main_reduction : ExpansionContextExists2 F) : boundedFactorizationOnMinimalSpaces (hxPolar F) := by
  rintro n D _ ⟨y₀, v₀, s₀, h₀, hWitness, hs, rfl⟩ R B hB
  obtain ⟨s, e⟩ : ∃ s, s = scaleOfGrowthBound γ B := ⟨_, rfl⟩
  have st : ∀ {j i} k, j + 9 * i ≤ 9 * k → A j (s.affineLineGrading i) ≤ s.affineLineGrading k := fun k l => e ▸ ackIterate_le_grading γ B k l
  have hFShift : ∀ i, F (s.affineLineGrading i) = s.affineLineGrading (i + 1) := fun i => e ▸ ((scaleOfGrowthBound γ B).succ_of_scale_by_q i).symm
  rw [show hxPolar F R = s.affineLineGrading 99 from e ▸ rfl]
  replace hB : ∀ i, Small2 D (s.affineLineGrading i) := fun i => small_datum_mono hB (e ▸ (scaleOfGrowthBound γ B).up (i := 0))
  clear e
  have := fun i => (certificateBoxes (s := hcLe3 (s.exists_model_with_given_periods i)) (hB i) le_rfl).1
  have := fun i => (certificateBoxes (s := hcLe3 (s.exists_model_with_given_periods i)) (hB i) le_rfl).2
  obtain ⟨m, L', α, β, a, ⟨c1⟩, ⟨c2⟩⟩ := exists_bounded_lie_embedding (s := hcLe3 (s.exists_model_with_given_periods 0)) (D := D)
  replace c1 := small_lie_mono c1 (st 7 (by omega))
  replace c2 := hasBoundedCoords_mono c2 (st 8 (by omega))
  obtain ⟨_, o, hOrderSpec⟩ := hyPos m L' _ (s.exists_model_with_given_periods 7) c1 _ (a.periodPoints2 h₀)
  obtain ⟨y, q, rfl, -⟩ := a.jet_block_map_eq_top h₀ o
  have h := tailComplementSum.is_integral_saturated q
  rw [hFShift] at hOrderSpec
  have : smallCols ℚ (hcLe3 (s.exists_model_with_given_periods 8)) α 0 := ⟨c2⟩
  have : smallCols ℝ (hcLe3 (s.exists_model_with_given_periods 8)) (hqMem3 ℝ α *ᵥ y) 0 := ⟨hOrderSpec⟩
  have : smallCols ℝ (hcLe3 (s.exists_model_with_given_periods 15)) y 0 := ⟨hasBoundedCoords_mono (sub_mem_comm (s.exists_model_with_given_periods 8) h a) (st 15 (by omega))⟩
  obtain ⟨r, hRSpec, χ, p, S, hSlotLabels⟩ := exists_bounded_characters (s.exists_model_with_given_periods 15) h
  replace hSlotLabels := hasBoundedCoords_mono hSlotLabels (st 20 (by omega))
  have : levelPowerOperator s n 0 := ⟨(hB 0).1⟩
  have : levelPowerOperator s r 1 := ⟨hRSpec.trans (le_affineLineGrading_of_le s _ _)⟩
  obtain ⟨_, _⟩ := certificateBoxes (s := ackScale 0 (s.exists_model_with_given_periods 20)) (hB 20) le_rfl
  have : levelPowerOperator (ackScale 0 (s.exists_model_with_given_periods 20)) r 0 := ⟨le_affineLineGrading_of_le s _ 20⟩
  have : smallCols ℚ (ackScale 0 (s.exists_model_with_given_periods 20)) χ 0 := ⟨hSlotLabels⟩
  obtain ⟨g, hGSpec, k, rfl, hWidthFactor⟩ := exists_bounded_symplectic_data (s := ackScale 0 (s.exists_model_with_given_periods 20)) h χ p
  have : levelPowerOperator s g 2 := ⟨hGSpec.trans (le_affineLineGrading_of_le s _ _)⟩
  have : levelPowerOperator (hcLe3 (s.exists_model_with_given_periods 22)) g 0 := ⟨le_affineLineGrading_of_le s _ 22⟩
  have : levelPowerOperator (hcLe3 (s.exists_model_with_given_periods 22)) r 0 := ⟨le_affineLineGrading_of_le s _ 22⟩
  have : smallCols ℚ (hcLe3 (s.exists_model_with_given_periods 22)) k.χ 0 := ⟨hasBoundedCoords_mono hSlotLabels s.up⟩
  have : ∀ j, smallCols ℚ (hcLe3 (s.exists_model_with_given_periods 22)) (k.F j) 0 := fun j => ⟨hasBoundedCoords_mono (hWidthFactor j).1.al ((ack_iterate_le_ack_succ_add 4 _ _).trans
    ((ack_le_ack (by omega) (le_affineLineGrading_of_le s (s.affineLineGrading 20 + (20 * (r * n) + 20)) 21)).trans (st (j := 1) 22 (by omega))))⟩
  have hKBound := bounded_section_of_symplectic_data (s := hcLe3 (s.exists_model_with_given_periods 22)) k fun j => (hWidthFactor j).2
  obtain ⟨⟨_, IsDirectSumDecomposition, E, ρ, π, e, sg, pr⟩, rfl, hRefinedSpec⟩ := main_reduction g ⟨m, L', _, a.periodPoints2 h⟩ _ (le_affineLineGrading_of_le s _ 8) ⟨s.exists_model_with_given_periods 8, small_lie_mono c1 s.up, hOrderSpec⟩
  obtain ⟨ε, e1, e2⟩ := copyIndex x.G.f.hCoefficientNorm x.l.hML2 x.l.hSymmetricInput x.l.hMFourth h hWitness hs a k S p (sg := sg) (pr := pr)
    (connectedComponentIn_eq ((mem_hermitian_domain_iff_exists_period h₀ hWitness hs).2 ⟨y, q, _, hWitness, _, hs, rfl⟩))
  have := fun i : Fin n => (inferInstance : smallCols ℚ (hcLe3 (s.exists_model_with_given_periods 22)) (Pi.single i 1 : Vec2 n ℚ) 1)
  refine ⟨g, r, _, _, ε, hB _, le_affineLineGrading_of_le s _ _, bounded_mono241 hRefinedSpec ((hFShift 8).trans_le s.up), fun i j => (congrArg (flagWeightsSatisfy _ <| · i j) e2).mpr (alg_bound_mono (c2 (i, j, ())) s.up),
    fun i => (congrArg (fun f : _ →ₗ[ℚ] _ => ReducedFourVertexData _ (f _)) e1).mpr (reducedFourVertexData_mono (hKBound _).2 (st 99 (by omega))),
    Submodule.map_le_iff_le_comap.2 ((hB 22).2.2.2.trans (Submodule.span_le.2 fun z o => ?_))⟩
  have : smallCols ℚ (hcLe3 (s.exists_model_with_given_periods 22)) z 1 := ⟨hasBoundedCoords_mono (bounded_coords_of_height o.2) (P.le_ack_iterate2 1 _)⟩
  have : smallCols ℚ s (k.s ℚ z) 26 := ⟨hasBoundedCoords_mono (hKBound z).1.al (st 26 (by omega))⟩
  choose c hc using fun i j => den everyAtom.algebraic_height_properties (flagWeightsSatisfy_of_poly s 26 (q := k.s ℚ z i j))
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (s.affineLineGrading 26).factorial_ne_zero)]
  refine Submodule.subset_span ⟨Submodule.smul_mem _ _ ⟨z, o.1, rfl⟩, of c, fun i j => int_abs_le_of_height_bound everyAtom.algebraic_height_properties ?_, Matrix.ext hc⟩
  rw [of_apply, hc]
  exact flagWeightsSatisfy_of_poly s 99
end ShimuraComponentBounds.E
