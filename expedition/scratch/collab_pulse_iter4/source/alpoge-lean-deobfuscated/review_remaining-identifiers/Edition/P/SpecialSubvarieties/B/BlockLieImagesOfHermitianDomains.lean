/- Reading edition
Constructs a block matrix Lie subalgebra from a bracket-stable rational subspace and
characterizes the associated admissible loci inside the embedded Hermitian domain.
-/

import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds
import P.Shimura.E.EquivarianceOfProjectiveEmbeddings
import P.Shimura.N.NoetherianChainsAndUnipotentShifts
import P.MixedShimura.B.BlockLieActionsAndProductLoci
import P.MixedShimura.M.MixedSpecialSubvarietyLifting
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools
import P.SpecialSubvarieties.L.LieRepresentationAndKillingFormIdentities

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.choices
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.ProjectiveVarieties2
open Siegel2 (CoordinateFamily MatrixFamily Lie hcLe2 siegelProof)
open MixedShimura2 (left_auxiliary_condition_proof reindexedBlockDiagonal siegelBlockMatrices local_rules spanOver2)
open HermitianTransfer.B (rhoLinear zCombination rho_linear_apply central_linear_apply rho_argument_eq_mod_centralizer central_commutes_rho)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ} {D : ActionCompatibilityData n} {μ₀ μ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}

def blockDiag2 {R : Type} [Zero R] (A : MatrixFamily (g + r) R) (C : MatrixFamily g' R) : MatrixFamily (g + g' + (r + 0)) R := left_auxiliary_condition_proof (g := g') (r := 0) (g₁ := g) (r₁ := r) A C
section
variable {R : Type} [Field R] (A A' : MatrixFamily (g + r) R) (C C' : MatrixFamily g' R)
theorem block_sum_add_block_sum : blockDiag2 A C + blockDiag2 A' C' = blockDiag2 (A + A') (C + C') := MixedShimura2.BlockLieProducts.blockSum_add_blockSum (g := g') (r := 0) A A' C C'
theorem block_sum_sub_block_sum : blockDiag2 A C - blockDiag2 A' C' = blockDiag2 (A - A') (C - C') := MixedShimura2.BlockLieProducts.blockSum_sub_blockSum (g := g') (r := 0) A A' C C'
theorem blockDiag_smul3 (t : R) : t • blockDiag2 A C = blockDiag2 (t • A) (t • C) := MixedShimura2.BlockLieProducts.smul_blockSum (g := g') (r := 0) A C t
theorem blockDiag_mul5 : blockDiag2 A C * blockDiag2 A' C' = blockDiag2 (A * A') (C * C') := MixedShimura2.LT.BlockSum.symplecticBlockSum_mul (g := g') (r := 0) A A' C C'
theorem blockDiag_map4 {S : Type} [Zero S] (f : R → S) (h : f 0 = 0) : (blockDiag2 A C).map f = blockDiag2 (A.map f) (C.map f) :=
  MixedShimura2.LT.BlockSum.symplecticBlockSum_map (g := g') (r := 0) f h A C
variable {A A' C C'}
theorem block_sum_injective (h : blockDiag2 A C = blockDiag2 A' C') : A = A' ∧ C = C' := MixedShimura2.BlockLieProducts.blockSum_injective (g := g') (r := 0) h
end
theorem mem_gridContraction_zero_iff {σ : CoordinateFamily g'} : σ ∈ siegelBlockMatrices g' 0 ↔ σ ∈ siegelProof g' := ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem graphSubgroup_eq (a : OptimalSubvarietyInputs) {σ : CoordinateFamily g'} (h : σ ∈ siegelProof g') : MixedShimura2.inducedMap (g := g') (r := 0) σ = local_rules (hcLe2 σ) := by
  have := congrArg MixedShimura2.castBlock (a.l.hMFourth g' 0 σ (mem_gridContraction_zero_iff.2 h)).2.2.1
  rw [((a.l.hML2 g' 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1] at this
  refine Eq.trans ?_ this
  ext (i | i) (j | j) <;> rfl
theorem lie_span_bot_le2 (𝔥 : Lie (g + r)) : MixedShimura2.modular_uniform_below_budget g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨_, rfl, rfl⟩
  simpa using 𝔥.zero_mem)
theorem eq_zero_of_zsmul_eq_zero {k : ℕ} {x : Vec2 k ℝ} {A : Matrix (Fin k) (Fin n) ℂ} : permutationTags ((2 : ℝ) • x) = A *ᵥ ((2 * I) • μ) ↔ permutationTags x = A *ᵥ (I • μ) := by
  rw [mul_smul, mulVec_smul, show permutationTags ((2 : ℝ) • x) = (2 : ℂ) • permutationTags x from funext fun i => by simp [permutationTags]]
  exact (smul_right_injective _ two_ne_zero).eq_iff

variable (e : CoordinateRankEmbedding D μ₀ r B 𝔲) (c : HermitianTransfer.PeriodRepresentation B.D.L B.D.y₀ g' m)
theorem hermitian_coordinate_eq (x : Vec2 B.D.n ℝ) : local_rules (c.coordinateEmbedding2 x) = rhoLinear ℂ c (permutationTags ((2 : ℝ) • x)) + zCombination ℂ c (permutationTags c.t) := by
  rw [HermitianTransfer.B.double_eq_add, ← map_smul]
  generalize (2 : ℝ) • x = y
  ext; simp [local_rules, rho_linear_apply, central_linear_apply, Matrix.sum_apply, permutationTags]
theorem map_re_rho_add_lift (x w) : (rhoLinear ℂ c x + zCombination ℂ c w).map re = rhoLinear ℝ c (re ∘ x) + zCombination ℝ c (re ∘ w) := by
  ext; simp [rho_linear_apply, central_linear_apply, Matrix.sum_apply]
theorem map_rat_linear_rho_add_lift (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (rhoLinear ℂ c x + zCombination ℂ c w).map φ = rhoLinear ℚ c (φ ∘ x) + zCombination ℚ c (φ ∘ w) := by
  ext; simp [rho_linear_apply, central_linear_apply, Matrix.sum_apply, mul_comm (x _), mul_comm (w _), ← Rat.smul_def, mul_comm (φ _)]
def blockEmbedding2 (R : Type) [Field R] : (Vec2 n R × Vec2 m R) →ₗ[R] MatrixFamily (g + g' + (r + 0)) R where
  toFun p := blockDiag2 (ex R e.ρ p.1) (rhoLinear R c (hqMem3 R e.α *ᵥ p.1) + zCombination R c p.2)
  map_add' p q := by
    simp only [block_sum_add_block_sum, Prod.fst_add, Prod.snd_add, map_add, mulVec_add]
    exact congrArg _ (add_add_add_comm ..)
  map_smul' t p := by simp only [blockDiag_smul3, Prod.smul_fst, Prod.smul_snd, map_smul, mulVec_smul, smul_add, RingHom.id_apply]
theorem BoundedDescendedSections (x w) : blockEmbedding2 e c ℚ (x, w) = blockDiag2 (e.ρ x) (rhoLinear ℚ c (e.α *ᵥ x) + zCombination ℚ c w) := congrArg (blockDiag2 · _) (map_scalar_extension e.ρ LinearMap.id x)
theorem map_rat_linear_block_embedding (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (blockEmbedding2 e c ℂ (x, w)).map φ = blockEmbedding2 e c ℚ (φ ∘ x, φ ∘ w) := by
  rw [BoundedDescendedSections, ← map_scalar_extension, ← dual_comp_ratCast_mulVec, ← map_rat_linear_rho_add_lift]; exact blockDiag_map4 _ _ _ φ.map_zero
theorem blockEmbedding_lie (x w y v) : ⁅blockEmbedding2 e c ℚ (x, w), blockEmbedding2 e c ℚ (y, v)⁆ = blockEmbedding2 e c ℚ (ad D.L ℚ x *ᵥ y, 0) := by
  rw [Ring.lie_def, BoundedDescendedSections, BoundedDescendedSections, BoundedDescendedSections, blockDiag_mul5, blockDiag_mul5, block_sum_sub_block_sum, HermitianTransfer.B.commutator_rho_add_central, (e.monoElt x).2.2, alpha_mul_ad_comm, map_zero, add_zero (rhoLinear ℚ c _)]
theorem blockEmbedding_injective_fst {x w y v} (h : blockEmbedding2 e c ℚ (x, w) = blockEmbedding2 e c ℚ (y, v)) : x = y := by
  rw [BoundedDescendedSections, BoundedDescendedSections] at h
  exact inj e (block_sum_injective h).1 (rho_argument_eq_mod_centralizer c B.D.mem (central_commutes_rho c w) (central_commutes_rho c v) (block_sum_injective h).2)
def IsLieClosed3 (D : ActionCompatibilityData n) (U : RationalSubspace n) : Prop := ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem lieClosed_top : IsLieClosed3 D ⊤ := fun _ _ _ _ => trivial
theorem lieClosed_bot : IsLieClosed3 D ⊥ := by rintro _ - _ rfl; exact mulVec_zero _
variable {U : RationalSubspace n} (u : IsLieClosed3 D U)
def blockLieAlgebra : Lie (g + g' + (r + 0)) := { (U.prod ⊤).map (blockEmbedding2 e c ℚ) with
  lie_mem' := by
    rintro _ _ ⟨p, a, rfl⟩ ⟨q, b, rfl⟩
    exact ⟨(_, 0), ⟨u _ a.1 _ b.1, trivial⟩, (blockEmbedding_lie e c p.1 p.2 q.1 q.2).symm⟩ }
theorem mem_source_lie_iff {A} : A ∈ blockLieAlgebra e c u ↔ ∃ x ∈ U, ∃ w, blockEmbedding2 e c ℚ (x, w) = A :=
  ⟨fun ⟨p, a, h⟩ => ⟨p.1, a.1, p.2, h⟩, fun ⟨x, a, w, h⟩ => ⟨(x, w), ⟨a, trivial⟩, h⟩⟩
theorem mem_complex_source_iff_span {x w} : blockEmbedding2 e c ℂ (x, w) ∈ MixedShimura2.degreeBlock (blockLieAlgebra e c u) ↔ x ∈ spanOver2 ℂ (U : Set (Vec2 n ℚ)) := by
  rw [MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional, FieldEmbeddingTransfer.mem_spanOver_iff]
  refine forall_congr' fun φ => ?_
  rw [map_rat_linear_block_embedding, mem_source_lie_iff]
  exact ⟨fun ⟨y, a, v, h⟩ => blockEmbedding_injective_fst e c h ▸ a, fun a => ⟨_, a, _, rfl⟩⟩
theorem degreeBlock_le_range : MixedShimura2.degreeBlock (blockLieAlgebra e c u) ≤ LinearMap.range (blockEmbedding2 e c ℂ) := Submodule.span_le.2 (by
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
  refine ⟨(splitting_map ℂ p.1, splitting_map ℂ p.2), matrix_ext_of_map_dual_eq fun φ => ?_⟩
  have k : ∀ {N} (x : Vec2 N ℚ), φ ∘ splitting_map ℂ x = φ 1 • x := fun x => funext fun i =>
    (congrArg φ (Rat.smul_one_eq_cast ℂ _).symm).trans ((φ.map_smul _ _).trans (mul_comm _ _))
  rw [map_rat_linear_block_embedding, k, k, ← Prod.smul_mk, map_smul, ← map_dual_smul_ratCast, one_smul]; rfl)
variable (a : OptimalSubvarietyInputs)
include a
theorem preserves_of_mem_block : ∀ A ∈ blockLieAlgebra e c u, MixedShimura2.IsParabolicInfinitesimal A := fun A h => by
  obtain ⟨x, -, w, rfl⟩ := (mem_source_lie_iff e c u).1 h
  obtain ⟨s, t, k⟩ := (e.monoElt x).1
  rw [BoundedDescendedSections]
  exact ⟨(MixedShimura2.BlockLieProducts.blockSum_form_condition_iff (g := g') (r := 0)).2 ⟨s, HermitianTransfer.B.generated_lie_is_symplectic c a.G.f.hLocalUniformization _ ((HermitianTransfer.B.mem_lie_span_iff_rho_add_central c _).2 ⟨_, _, rfl⟩)⟩, t,
    (MixedShimura2.BlockLieProducts.blockSum_low_action_iff (g := g') (r := 0) t).2 ⟨k, fun j => j.elim0⟩⟩
variable {c} {τ : Vec2 B.D.n ℝ → CoordinateFamily g'} (hCompatLift : PureShimuraBounds2.B.HasCompatibleGaloisLift c τ)
include hCompatLift
theorem embedded_point_mem_and_graph_eq (h : μ ∈ hermitianDomain2 D μ₀) : signMatrix e τ μ ∈ siegelBlockMatrices (g + g') (r + 0) ∧ MixedShimura2.inducedMap (signMatrix e τ μ) = blockEmbedding2 e c ℂ ((2 * I) • μ, permutationTags c.t) := by
  obtain ⟨x, p, q⟩ := sigma_coordinates e h
  obtain ⟨k, -, k'⟩ := (a.l.orbitEquiv g r g' 0).1 (e.σ μ).1 (τ (e.σ μ).2)
  have o := hCompatLift _ x.2
  have s := k.2 ⟨x.1, mem_gridContraction_zero_iff.2 o.1.1⟩
  refine ⟨s, (k' s).trans ?_⟩
  rw [graphSubgroup_eq a o.1.1, o.2, hermitian_coordinate_eq, eq_zero_of_zsmul_eq_zero.2 p, q]; rfl
theorem scaleFilter (h : μ ∈ hermitianDomain2 D μ₀) : MixedShimura2.IsAdmissibleExtension (blockLieAlgebra e c u) (signMatrix e τ μ) ↔ μ ∈ spanOver2 ℂ (U : Set (Vec2 n ℚ)) := by
  obtain ⟨p, q⟩ := embedded_point_mem_and_graph_eq e a hCompatLift h
  rw [MixedShimura2.IsAdmissibleExtension, and_iff_right p, and_iff_right (preserves_of_mem_block e c u a), q, mem_complex_source_iff_span, Submodule.smul_mem_iff _ (by simp)]
variable (pt : HermitianTransfer.DomainPointsHaveHermitianLifts)
include pt
theorem jet_block_map_eq_top {T} (h : MixedShimura2.IsAdmissibleExtension (blockLieAlgebra e c u) T) : T ∈ signMatrix e τ '' hermitianDomain2 D μ₀ := by
  obtain ⟨⟨ν, w⟩, k⟩ := degreeBlock_le_range e c u h.2.2
  obtain ⟨μ, rfl⟩ : ∃ μ, (2 * I) • μ = ν := ⟨(2 * I)⁻¹ • ν, smul_inv_smul₀ (by simp) _⟩
  obtain ⟨s, σ, rfl⟩ := MixedShimura2.BlockLieProducts.matrixBlock (g := g') (r := 0) a.l.hMFourth h.1 k.symm
  obtain ⟨hAdjointPairs, -, hChartBound⟩ := (a.l.orbitEquiv g r g' 0).1 s σ
  obtain ⟨m1, hPairCondition⟩ := hAdjointPairs.1 h.1
  obtain ⟨p, q⟩ := block_sum_injective (k.trans (hChartBound h.1))
  replace q := q.trans (graphSubgroup_eq a hPairCondition.2)
  obtain ⟨x, hx, o⟩ := pt g' _ m _ _ c B.D.mem σ ((MixedShimura2.ProjectiveTransfer.U.mem_domain_iff3 a.G.f.hCoefficientNorm).2 ⟨hPairCondition.2, (HermitianTransfer.B.mem_real_span_iff_rho_add_central c _).2
    ⟨_, _, (congrArg (Matrix.map · re) q).symm.trans (map_re_rho_add_lift c _ _)⟩⟩)
  have z := (sigma_eq_iff_coordinates e (μ := μ) (x := (s, x))).2 ⟨⟨m1, hx⟩, eq_zero_of_zsmul_eq_zero.1 (rho_argument_eq_mod_centralizer c B.D.mem (central_commutes_rho c _) (central_commutes_rho c _)
    (q.trans ((congrArg local_rules o.2).trans (hermitian_coordinate_eq c x)))).symm, p.symm⟩
  refine ⟨μ, z.1, ?_⟩
  rw [signMatrix, ← z.2]
  exact congrArg (reindexedBlockDiagonal (g := g') (r := 0) s) ((a.G.f.hCoefficientNorm g').2.1 (hCompatLift x hx).1.1 hPairCondition.2 ((hCompatLift x hx).2.trans o.2.symm))
theorem commutant_bound_of_pow_sub (h : μ ∈ domain2 D μ₀ U) : MixedShimura2.IsAdmissibleExtension (blockLieAlgebra e c u) (signMatrix e τ μ) ∧ MixedShimura2.lieLocus (blockLieAlgebra e c u) (signMatrix e τ μ) = signMatrix e τ '' domain2 D μ₀ U := by
  have k := (scaleFilter e u a hCompatLift h.1).2 h.2
  refine ⟨k, Set.ext fun T => k.mem_lie_domain_iff_admissible.trans ⟨fun t => ?_, ?_⟩⟩
  · obtain ⟨ν, p, rfl⟩ := jet_block_map_eq_top e u a hCompatLift pt t
    exact ⟨ν, ⟨p, (scaleFilter e u a hCompatLift p).1 t⟩, rfl⟩
  · rintro ⟨ν, p, rfl⟩
    exact (scaleFilter e u a hCompatLift p.1).2 p.2
theorem top (h : μ ∈ hermitianDomain2 D μ₀) : MixedShimura2.IsAdmissibleExtension (blockLieAlgebra e c lieClosed_top) (signMatrix e τ μ) ∧ MixedShimura2.lieLocus (blockLieAlgebra e c lieClosed_top) (signMatrix e τ μ) = signMatrix e τ '' hermitianDomain2 D μ₀ := by
  have k : domain2 D μ₀ ⊤ = hermitianDomain2 D μ₀ := Set.ext fun _ => and_iff_left (FieldEmbeddingTransfer.mem_spanOver_iff.2 fun _ => trivial)
  exact k ▸ commutant_bound_of_pow_sub e lieClosed_top a hCompatLift pt (k.ge h)
theorem eq_of_comp_equiv_symm_eq {𝔩 T} (h : MixedShimura2.IsAdmissibleExtension 𝔩 T) (s : MixedShimura2.lieLocus 𝔩 T ⊆ signMatrix e τ '' hermitianDomain2 D μ₀) :
    ∃ U, IsLieClosed3 D U ∧ (domain2 D μ₀ U).Nonempty ∧ MixedShimura2.lieLocus 𝔩 T = signMatrix e τ '' domain2 D μ₀ U := by
  obtain ⟨U, hU'⟩ : ∃ U : RationalSubspace n, ∀ x, x ∈ U ↔ ∃ w, blockEmbedding2 e c ℚ (x, w) ∈ 𝔩 := ⟨(𝔩.toSubmodule.comap (blockEmbedding2 e c ℚ)).map (LinearMap.fst _ _ _),
    fun x => ⟨by rintro ⟨p, k, rfl⟩; exact ⟨p.2, k⟩, fun ⟨w, k⟩ => ⟨(x, w), k, rfl⟩⟩⟩
  have u : IsLieClosed3 D U := fun x p y q => let ⟨w, p⟩ := (hU' x).1 p; let ⟨v, q⟩ := (hU' y).1 q
    (hU' _).2 ⟨0, blockEmbedding_lie e c x w y v ▸ 𝔩.lie_mem p q⟩
  have s' : MixedShimura2.lieLocus 𝔩 T ⊆ signMatrix e τ '' domain2 D μ₀ U := fun T' t => by
    obtain ⟨ν, p, rfl⟩ := s t
    have := (h.mem_lie_domain_iff_admissible.1 t).2.2
    rw [(embedded_point_mem_and_graph_eq e a hCompatLift p).2, MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional] at this
    exact ⟨ν, ⟨p, (Submodule.smul_mem_iff _ (show 2 * I ≠ 0 by simp)).1 (FieldEmbeddingTransfer.mem_spanOver_iff.2 fun φ => (hU' _).2 ⟨_, map_rat_linear_block_embedding e c φ _ _ ▸ this φ⟩)⟩, rfl⟩
  obtain ⟨μ, p, rfl⟩ := s' (MixedShimura2.mem_own_lie_domain 𝔩 h.1)
  refine ⟨U, u, ⟨μ, p⟩, s'.antisymm ?_⟩
  obtain ⟨t1, t2⟩ := top e a hCompatLift pt p.1
  obtain ⟨-, mt, hSubalgebraCondition, nz, -, un⟩ := (a.l.hMatrixInput _ _).2.2 _ h.1
  obtain ⟨-, u1, hBotCondition, -⟩ := un ⊥ (by rintro _ rfl; exact isSymm_zero)
  have hLieCondition := fun 𝔩 h => (a.l.hPartitionInput (g + g') (r + 0) 𝔩 (signMatrix e τ μ) h).2.2.2.1
  have ce : ∀ A ∈ blockLieAlgebra e c lieClosed_top, ∀ Z ∈ blockLieAlgebra e c lieClosed_bot, ⁅A, Z⁆ = 0 := fun A p Z q => by
    obtain ⟨x, -, w, rfl⟩ := (mem_source_lie_iff e c _).1 p
    obtain ⟨_, rfl, v, rfl⟩ := (mem_source_lie_iff e c _).1 q
    rw [blockEmbedding_lie, mulVec_zero]; exact map_zero _
  have hNonzeroConsequence := (nz _ (preserves_of_mem_block e c lieClosed_bot a)).2 ((mt _ t1.2.2).trans fun A p =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun Z q => ce A p Z q ▸ zero_mem _)
  have hSmallValConsequence := ((hLieCondition _ hNonzeroConsequence _ u1).2.2.2.1.1 fun T t => by
    obtain ⟨ν, q, rfl⟩ := t2.le (MixedShimura2.locus_mono (show blockLieAlgebra e c lieClosed_bot ≤ blockLieAlgebra e c lieClosed_top from fun _ ⟨p, _, k⟩ => ⟨p, ⟨trivial, trivial⟩, k⟩) _ t)
    have := t.2
    rw [(embedded_point_mem_and_graph_eq e a hCompatLift q).2, (embedded_point_mem_and_graph_eq e a hCompatLift p.1).2, ← map_sub, Prod.mk_sub_mk, mem_complex_source_iff_span, ← smul_sub, Submodule.smul_mem_iff _ (by simp),
      FieldEmbeddingTransfer.mem_spanOver_iff] at this
    rw [sub_eq_zero.1 (eq_zero_of_dual_comp this)]
    exact MixedShimura2.mem_own_lie_domain _ h.1).trans ((MixedShimura2.locus_dim_mono inf_le_right _).trans hBotCondition.le)
  obtain ⟨hy, y2⟩ := (hLieCondition _ (hLieCondition _ (hSubalgebraCondition _ h).1 _ (hSubalgebraCondition _ t1).1).1 _ hNonzeroConsequence).2.2.2.2 fun Z q => (LieSubalgebra.mem_normalizer_iff _ _).2 fun A p => by
    rw [← lie_skew, ce A p.2 Z q, neg_zero]; exact zero_mem _
  rw [finrank_bot] at hSmallValConsequence
  rw [← (commutant_bound_of_pow_sub e u a hCompatLift pt p).2]
  refine (MixedShimura2.locus_mono (fun A k => ?_) _).trans ((hLieCondition _ hy _ (hSubalgebraCondition _ h).1).2.2.2.1.2
    (le_trans (by omega) (MixedShimura2.locus_dim_mono (le_inf le_sup_left inf_le_left) _)))
  obtain ⟨x, k', w, rfl⟩ := (mem_source_lie_iff e c u).1 k
  obtain ⟨v, k⟩ := (hU' x).1 k'
  rw [show (x, w) = (x, v) + (0, w - v) by simp, map_add]
  exact add_mem ((le_sup_left : _ ≤ _ ⊔ blockLieAlgebra e c lieClosed_bot) ⟨k, _, ⟨trivial, trivial⟩, rfl⟩)
    ((le_sup_right : _ ≤ (𝔩 ⊓ blockLieAlgebra e c lieClosed_top) ⊔ _) ⟨(0, _), ⟨rfl, trivial⟩, rfl⟩)
end ShimuraComponentBounds.choices
