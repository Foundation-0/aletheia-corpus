/- Reading edition
Builds linear embeddings of paired rational vectors into block matrices that respect Lie
brackets, then uses them to describe slices of a period domain as definable sets cut out
by Lie algebra conditions.
-/

import P.Shimura.S.SaturatedProductsAndGenericFibers
import P.Shimura.E.EmbeddingDomainsAndTangentDimensions
import P.PureShimura.P.ProductDatumBlockConstructions
import P.MixedShimura.B.BlockLieActionsAndProductLoci

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.LiePairRepresentation
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedShimura3.L MixedShimura3.EmbeddingDomains MixedDatum MixedShimura2.LT.BlockSum
open LinearGroup.isChartPlace (hJT concat_add smul_concat map_concat_comp concat_inj_iff concat_zero block_diag_mulVec_concat)
open Siegel2 (CoordinateFamily MatrixFamily)
open MixedShimura2 (toSubmodule2 castBlock IsParabolicInfinitesimal left_auxiliary_condition_proof reindexedBlockDiagonal)
open MixedShimura2.BlockLieProducts (blockSum_add_blockSum blockSum_sub_blockSum smul_blockSum blockSum_form_condition_iff blockSum_low_action_iff blockSum_injective)
open Sum (inl inr)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem mem_of_eq_of_mem2 {M S : Type} [SetLike S M] {s : S} {x y : M} (h : x = y) (m : y ∈ s) : x ∈ s := h ▸ m
theorem mem_span_iff_forall_linear_functionals {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {y : ι → ℂ} :
    y ∈ MixedShimura2.spanOver2 ℂ (U : Set (ι → ℚ)) ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  let ε := Fintype.equivFin ι
  have k : ∀ {R : Type} (x : ι → R), (x ∘ ε.symm) ∘ ε = x := fun x => funext fun i => congrArg x (ε.symm_apply_apply i)
  have := mem_span_iff_functionals (U := U.comap (LinearMap.funLeft ℚ ℚ ε)) (y := y ∘ ε.symm)
  refine ⟨fun h φ => mem_of_eq_of_mem2 (k (φ ∘ y)).symm (this.1 ?_ φ), fun h => mem_of_eq_of_mem2 (k y).symm ?_⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε.symm))).2 ?_ h
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε.symm, (mem_of_eq_of_mem2 (s := U) (k x) u :), rfl⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε))).2 ?_
      (this.2 fun φ => (mem_of_eq_of_mem2 (k (φ ∘ y)) (h φ) :))
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε, u, rfl⟩

variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ μ ν : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
  {P : Matrix (Fin B.IsDirectSumDecomposition.n) (Fin n) ℚ} {E₂ : Datum2} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n}
def blockSumRepresentation : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] MatrixFamily ((g + g) + (r + r)) ℚ where
  toFun x := left_auxiliary_condition_proof (e.ρ (x ∘ inl)) (e.ρ (x ∘ inr))
  map_add' x y := by rw [blockSum_add_blockSum, ← map_add, ← map_add]; rfl
  map_smul' c x := by rw [smul_blockSum, ← map_smul, ← map_smul]; rfl
variable (P e₂) in
def kappa43 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] Vec2 E₂.n ℚ where
  toFun x := hJT e₂ (H e P *ᵥ x ∘ inl) (H e P *ᵥ x ∘ inr)
  map_add' x y := by rw [concat_add, ← mulVec_add, ← mulVec_add]; rfl
  map_smul' c x := by rw [smul_concat, ← mulVec_smul, ← mulVec_smul]; rfl
variable (D) in
abbrev b2 (x y : Fin n ⊕ Fin n → ℚ) : Fin n ⊕ Fin n → ℚ :=
  Sum.elim (ad D.L ℚ (x ∘ inl) *ᵥ y ∘ inl) (ad D.L ℚ (x ∘ inr) *ᵥ y ∘ inr)
theorem pairEmbed_bracket (x y : Fin n ⊕ Fin n → ℚ) : blockSumRepresentation e (b2 D x y) = ⁅blockSumRepresentation e x, blockSumRepresentation e y⁆ :=
  (congrArg₂ left_auxiliary_condition_proof ((e.monoElt _).2.2 _) ((e.monoElt _).2.2 _)).trans (by rw [← blockSum_sub_blockSum, ← symplecticBlockSum_mul, ← symplecticBlockSum_mul]; rfl)

variable (a : OptimalSubvarietyInputs)
include a
theorem exists_functional_alpha_kernel : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ hermitianDomain2 D μ₀, e.α *ᵥ (φ ∘ μ) = 0 ∧ ∃ v S, e.ρ (φ ∘ μ) = toSubmodule2 (-1) 0 v S := by
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ₗ LinearMap.mulLeft ℚ (2 * I), fun μ m => show e.α *ᵥ (φ ∘ ((2 * I) • μ)) = 0 ∧ ∃ v S, e.ρ (φ ∘ ((2 * I) • μ)) = _ from ?_⟩
  obtain ⟨k, k1_2, k2⟩ := (e.pt μ _).1 ⟨m, rfl⟩
  constructor
  · rw [← dual_comp_ratCast_mulVec, mulVec_smul, mul_smul, show I • hqMem3 ℂ e.α *ᵥ μ = _ from k1_2.symm]
    exact funext fun i => by simp [φ, permutationTags]
  · rw [← map_complexified_representation, map_smul, show (2 * I) • hcLe2 e.ρ μ = _ from k2.symm, (a.l.hMFourth g r _ k.1).2.2.1, map_lie_block]
    refine ⟨_, _, congrFun₂ (congrArg₂ toSubmodule2 ?_ (Matrix.ext fun i j => by simp [φ, MixedShimura2.local_rules])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem exists_iterated_contraction {w d x y z : Vec2 n ℚ} {c : ℚ} (hAlphaW : e.α *ᵥ w = 0) (hRhoW : ∃ v S, e.ρ w = toSubmodule2 (-1) 0 v S) (q : ∃ v S, e.ρ d = toSubmodule2 c 0 v S)
    (hx : x = d + c • w) (hy : y = x + (-1 : ℚ) • ad D.L ℚ w *ᵥ x) (hz : z = y + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ y) :
    e.ρ z = 0 ∧ e.α *ᵥ z = e.α *ᵥ d := by
  obtain ⟨v₀, S₀, hRhoW⟩ := hRhoW
  obtain ⟨v, S, q⟩ := q
  have M := (a.l.hML2 g r).1 ℚ
  have st : ∀ (t : ℚ) x v S, e.ρ x = toSubmodule2 0 0 v S →
      e.ρ (x + t • ad D.L ℚ w *ᵥ x) = toSubmodule2 0 0 (v + t • v) (S + t • (MixedShimura2.scaledBoxBudget v₀ v + (2 : ℚ) • S)) := fun t x v S q => by
    rw [map_add, map_smul, (e.monoElt w).2.2, q, hRhoW, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [Siegel2.IsInfinitesimallySymplectic]) (by simp [Siegel2.IsInfinitesimallySymplectic]),
      (M _ _ _ _ _ _ _ _ _).1]; simp
  have := st (-2⁻¹) y _ _ (hy ▸ st (-1) x (v + c • v₀) (S + c • S₀) (by
    rw [hx, map_add, map_smul, q, hRhoW, (M _ _ _ _ _ _ _ _ _).1]; simp))
  refine ⟨hz ▸ this.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    simp only [hz, hy, hx, mulVec_add e.α, mulVec_smul e.α, alpha_map_bracket, hAlphaW, ad_zero, zero_mulVec, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show MixedShimura2.scaledBoxBudget v₀ 0 = 0 by simp [MixedShimura2.scaledBoxBudget], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
omit e in
theorem exists_translate_with_graph_difference (hyPolar : MixedShimura2.Special2.depth4 𝔲) {T : CoordinateFamily (g + r)} (h : T ∈ MixedShimura2.siegelBlockMatrices g r) {A} (u : A ∈ MixedShimura2.modular_uniform_below_budget g 𝔲) :
    ∃ Z ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T, ∃ φ : ℂ →ₗ[ℚ] ℚ, (MixedShimura2.inducedMap Z - MixedShimura2.inducedMap T).map φ = A := by
  have M := a.l.hML2 g r
  obtain ⟨S, s, rfl⟩ := (M.2.2.1 𝔲 A).1 u
  obtain ⟨hZProp3, hSpec50, hOptimalRelation, hOptimalSpec, -⟩ := (a.l.hSymmetricInput g r).2.1 _ h.2 (MixedShimura2.lowerUnit T) (MixedShimura2.hSignSq T + hqMem3 ℂ S)
    (((a.l.hSymmetricInput g r).1 T h).2.1.add ((hyPolar S s).map _))
  generalize MixedShimura2.point2 _ _ _ = Z at hZProp3 hSpec50 hOptimalRelation hOptimalSpec
  replace hSpec50 : MixedShimura2.tau2 Z = MixedShimura2.tau2 T := hSpec50
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, (MixedShimura2.inducedMap Z - MixedShimura2.inducedMap T).map φ = toSubmodule2 0 0 0 (φ (2 * I) • S) := fun φ => by
    rw [(a.l.hMFourth g r _ hZProp3).2.2.1, (a.l.hMFourth g r _ h).2.2.1, hSpec50, hOptimalRelation, hOptimalSpec, sub_eq_add_neg (toSubmodule2 _ _ _ _), ← neg_one_smul ℂ (toSubmodule2 _ _ _ _),
      (M.1 ℂ _ _ _ _ _ _ _ _ _).1, map_lie_block, ← map_dual_smul_ratCast]
    simp only [neg_mul, one_mul, neg_smul, one_smul, add_neg_cancel, map_zero, Matrix.map_zero _ φ.map_zero]
    congr 2
    module
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one ℚ (show (2 * I : ℂ) ≠ 0 by simp)
  exact ⟨Z, ⟨hZProp3, MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.2 fun φ => (M.2.2.1 𝔲 _).2 ⟨_, 𝔲.smul_mem _ s, k φ⟩⟩, φ, by rw [k, f, one_smul]⟩
omit e in
theorem biquadratic_eval_difference_bounds {T T' Z Z' : CoordinateFamily (g + r)} (h : reindexedBlockDiagonal T T' ∈ MixedShimura2.siegelBlockMatrices _ _) (h' : reindexedBlockDiagonal Z Z' ∈ MixedShimura2.siegelBlockMatrices _ _) (φ : ℂ →ₗ[ℚ] ℚ) :
    (MixedShimura2.inducedMap (reindexedBlockDiagonal Z Z') - MixedShimura2.inducedMap (reindexedBlockDiagonal T T')).map φ = left_auxiliary_condition_proof ((MixedShimura2.inducedMap Z - MixedShimura2.inducedMap T).map φ) ((MixedShimura2.inducedMap Z' - MixedShimura2.inducedMap T').map φ) := by
  rw [complexStructure_siegelBlockSum a.l.hMFourth _ _ h, complexStructure_siegelBlockSum a.l.hMFourth _ _ h', blockSum_sub_blockSum, symplecticBlockSum_map _ φ.map_zero]

variable (p : ∀ x, B.ρ (P *ᵥ x) = castBlock (e.ρ x))
include p
theorem eq_sub_of_iterated_ad_correction {x y t w : Vec2 n ℚ} {c : ℚ} (hAlphaW : e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = toSubmodule2 (-1) 0 v S) (h : e.ρ x = e.ρ t)
    (k : H e P *ᵥ y = H e P *ᵥ t) (l : ∀ j, e.ρ (x - y) *ᵥ MixedShimura2.low ℚ g j = c • MixedShimura2.low ℚ g j) {x₁ x₂ x₃} (h₁ : x₁ = x - y + -c • w)
    (h₂ : x₂ = x₁ + (-1 : ℚ) • ad D.L ℚ w *ᵥ x₁) (h₃ : x₃ = x₂ + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ x₂) : t = x - x₃ := by
  obtain ⟨k1_2, k2⟩ := (combined_map_mulVec_eq_zero_iff e (R := ℚ) (x := y - t)).1 ((mulVec_sub _ _ _).trans (sub_eq_zero.2 k))
  rw [ratCastMatrix_rat, mulVec_sub, sub_eq_zero] at k1_2 k2
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.hML2 g r).2.1 ℚ _ (-c)).1 ⟨(e.monoElt (x - y)).1.1, by simpa only [neg_neg] using l⟩
  obtain rfl : b = 0 := (project_block_matrix a (-c) b v S).symm.trans (by rw [← q, ← p, mulVec_sub, k1_2, map_sub, p, p, h, sub_self])
  obtain ⟨s1, s2⟩ := exists_iterated_contraction e a hAlphaW.1 hAlphaW.2 ⟨v, S, q⟩ h₁ h₂ h₃
  exact sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, map_sub, s1, h, sub_zero, sub_self])
    (by rw [mulVec_sub, mulVec_sub, s2, mulVec_sub, k2, sub_sub_cancel, sub_self]))
variable (q : LinearGroup.IsProductDatum (E := E₂) e₂)
include q
theorem secondEmbed_bracket (x y : Fin n ⊕ Fin n → ℚ) : kappa43 e P e₂ (b2 D x y) = ad E₂.L ℚ (kappa43 e P e₂ x) *ᵥ kappa43 e P e₂ y :=
  have h : ∀ x y, H e P *ᵥ ad D.L ℚ x *ᵥ y = ad B.E.L ℚ (H e P *ᵥ x) *ᵥ H e P *ᵥ y := fun x y => by
    rw [mulVec_mulVec, combined_map_intertwines_ad e a p, mulVec_mulVec]
  (congrArg₂ (hJT e₂) (h _ _) (h _ _)).trans ((congrArg (· *ᵥ _) (q.1 ℚ _ _)).trans (block_diag_mulVec_concat _ _ (_, _))).symm
theorem eq_zero_of_zsmul_eq_zero {𝔥} {G : RationalSubspace E₂.n} (m : μ ∈ hermitianDomain2 D μ₀) (m' : ν ∈ hermitianDomain2 D μ₀) : ExplicitAbc B B e₂ 𝔥 G (e.σ μ) (e.σ ν) ↔ (∀ A ∈ 𝔥, IsParabolicInfinitesimal A) ∧
    E₂.Sub G ∧ ∀ φ : ℂ →ₗ[ℚ] ℚ, blockSumRepresentation e (φ ∘ Sum.elim μ ν) ∈ 𝔥 ∧ kappa43 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
  obtain ⟨k, k1_2, k2⟩ := sigma_mem_and_period_identities e a p m
  obtain ⟨l, l1, hLSpec⟩ := sigma_mem_and_period_identities e a p m'
  have b := ((a.l.orbitEquiv g r g r).1 _ _).1.2 ⟨k.1, l.1⟩
  have h1 : MixedShimura2.inducedMap (reindexedBlockDiagonal (e.σ μ).1 (e.σ ν).1) ∈ MixedShimura2.degreeBlock 𝔥 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, blockSumRepresentation e (φ ∘ Sum.elim μ ν) ∈ 𝔥 := by
    rw [complexStructure_siegelBlockSum a.l.hMFourth _ _ b, k1_2, l1, ← smul_blockSum, Submodule.smul_mem_iff _ (by simp)]
    exact MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.trans (forall_congr' fun φ => by rw [symplecticBlockSum_map _ φ.map_zero, map_complexified_representation, map_complexified_representation]; rfl)
  have h2 : LinearGroup.prob e₂ (B.flipFirstBlock (e.σ μ)) (B.flipFirstBlock (e.σ ν)) ∈ project2 G ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, kappa43 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
    rw [← LT.A.ofReal_mem_rationalSpan_iff, show permutationTags (LinearGroup.prob e₂ _ _) = hJT e₂ (permutationTags _) (permutationTags _) from map_concat_comp _ _ ofReal, k2, hLSpec, ← smul_concat,
      Submodule.smul_mem_iff _ I_ne_zero, mem_rationalSpan_iff_forall_functional]
    exact forall_congr' fun φ => by rw [show φ ∘ hJT e₂ _ _ = hJT e₂ (φ ∘ _) (φ ∘ _) from map_concat_comp _ _ φ, dual_comp_ratCast_mulVec, dual_comp_ratCast_mulVec]; rfl
  have x : ∀ z ∈ B.X r, B.flipFirstBlock z ∈ B.E.X := fun z k => (B.levelPowerOperator_prod.2.1 _ _).2 ⟨B.sum_single_mul_eq.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨b, h.1, h1.2 fun φ => (h.2.2 φ).1⟩,
    (q.2.1 _ _).2 ⟨x _ k, x _ l⟩, h.2.1, h2.2 fun φ => (h.2.2 φ).2⟩⟩

theorem one2 {G} (m : μ ∈ hermitianDomain2 D μ₀) (t : IsLieClosed2 D G) (ne : (eval2 D μ₀ μ G).Nonempty) :
    ∃ 𝔥 G₂, IsSaturated2 𝔲 𝔥 ∧ {z | ExplicitAbc B B e₂ 𝔥 G₂ (e.σ μ) z} = e.σ '' eval2 D μ₀ μ G := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.hMatrixInput (g + g) (r + r)).2.1
  have M := (a.l.orbitEquiv g r g r).1
  let 𝔨 : Siegel2.Lie ((g + g) + (r + r)) := { G.map (blockSumRepresentation e) with
    lie_mem' := by
      rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
      exact ⟨_, t.1 x u y v, pairEmbed_bracket e x y⟩ }
  have pa : ∀ A ∈ 𝔨 ⊓ 𝔭, IsParabolicInfinitesimal A := fun A u => (p1 A).1 u.2
  have pp : ∀ ν ∈ hermitianDomain2 D μ₀, ∀ φ : ℂ →ₗ[ℚ] ℚ, blockSumRepresentation e (φ ∘ Sum.elim μ ν) ∈ 𝔭 := fun ν m' φ => by
    have k := (sigma_mem_and_period_identities e a p m).1
    have l := (sigma_mem_and_period_identities e a p m').1
    exact (((eq_zero_of_zsmul_eq_zero e a p q (G := ⊤) m m').1 ⟨(p2 _ ((M _ _).1.2 ⟨k.1, l.1⟩)).1, (q.2.1 _ _).2
      ⟨(B.levelPowerOperator_prod.2.1 _ _).2 ⟨B.sum_single_mul_eq.2.2.2.2.1.mapsTo k.1.2, k.2⟩, (B.levelPowerOperator_prod.2.1 _ _).2 ⟨B.sum_single_mul_eq.2.2.2.2.1.mapsTo l.1.2, l.2⟩⟩,
      fun _ _ _ _ => trivial, mem_realSpan_top⟩).2.2 φ).1
  refine ⟨𝔨 ⊓ 𝔭, (G ⊓ 𝔭.toSubmodule.comap (blockSumRepresentation e)).map (kappa43 e P e₂), fun T T' h Z u Z' u' => ?_, Set.ext fun z => ⟨fun h => ?_, ?_⟩⟩
  · have b := (M _ _).1.2 ⟨u.1, u'.1⟩
    refine ⟨b, pa, (Submodule.sub_mem_iff_left _ h.2.2).1 (MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.2 fun φ =>
      ⟨?_, MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.1 (sub_mem (p2 _ b).1.2.2 (p2 _ h.1).1.2.2) φ⟩)⟩
    obtain ⟨s, c, d⟩ := (e.hyPolar.2 _).1 (MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.1 u.2 φ)
    obtain ⟨s', c', d'⟩ := (e.hyPolar.2 _).1 (MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.1 u'.2 φ)
    refine ⟨_, add_mem (t.2 s c).1 (t.2 s' c').2, ?_⟩
    rw [biquadratic_eval_difference_bounds a h.1 b, d, d']
    exact congrArg₂ left_auxiliary_condition_proof (congrArg _ (add_zero s)) (congrArg _ (zero_add s'))
  · have s : ∀ x ∈ (⊤ : RationalSubspace n), ∀ y ∈ (⊤ : RationalSubspace n), ad D.L ℚ x *ᵥ y ∈ (⊤ : RationalSubspace n) := fun _ _ _ _ => trivial
    have m' : μ ∈ domain2 D μ₀ ⊤ := ⟨m, mem_rationalSpan_iff_forall_functional.2 fun _ => trivial⟩
    have o := induced_pair_admissible e a p s m'
    obtain ⟨ν, ⟨v, -⟩, rfl⟩ := lift e a p s m' (z := z) ⟨⟨((M _ _).1.1 h.1.1).2, o.1.2.1, MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.2 fun φ => by
      obtain ⟨x, -, k⟩ := (MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.1 h.1.2.2 φ).1
      rw [complexStructure_siegelBlockSum a.l.hMFourth _ _ h.1.1, symplecticBlockSum_map _ φ.map_zero] at k
      exact (mem_induced_lie_iff e s).2 ⟨_, trivial, (blockSum_injective k).2⟩⟩, ((q.2.1 _ _).1 h.2.1).2, o.2.2.1, mem_real_span_iff_rho_add_central.2 fun φ => by
      obtain ⟨x, -, k⟩ := mem_real_span_iff_rho_add_central.1 h.2.2.2 φ
      exact (induced_second_eq_map e p).ge ⟨_, trivial, ((concat_inj_iff ..).1 (k.trans (map_concat_comp _ _ φ))).2⟩⟩
    refine ⟨ν, ⟨v, mem_span_iff_forall_linear_functionals.2 fun φ => ?_⟩, rfl⟩
    obtain ⟨⟨⟨x, x1, hXCondition⟩, hXSpec⟩, y, ⟨hYCondition, hYRelation⟩, y2⟩ := ((eq_zero_of_zsmul_eq_zero e a p q m v).1 h).2.2 φ
    obtain ⟨ψ, k⟩ := exists_functional_alpha_kernel e a
    obtain ⟨μ₁, b, c⟩ := ne
    have w := mem_span_iff_forall_linear_functionals.1 c ψ
    obtain ⟨-, d, l⟩ := (p1 (blockSumRepresentation e (x - y))).1 (by rw [map_sub, hXCondition]; exact sub_mem hXSpec hYRelation)
    have g1 := add_mem (sub_mem x1 hYCondition) (G.smul_mem (-d) w)
    have g2 := add_mem g1 (G.smul_mem (-1) (t.1 _ w _ g1))
    refine mem_of_eq_of_mem2 (funext fun i => ?_) (sub_mem x1 (add_mem g2 (G.smul_mem (-2⁻¹) (t.1 _ w _ g2))))
    rcases i with i | i
    · exact congrFun (eq_sub_of_iterated_ad_correction e a p (k μ m) (blockSum_injective hXCondition).1 ((concat_inj_iff ..).1 y2).1 ((blockSum_low_action_iff d).1 l).1 rfl rfl rfl) i
    · exact congrFun (eq_sub_of_iterated_ad_correction e a p (k μ₁ b) (blockSum_injective hXCondition).2 ((concat_inj_iff ..).1 y2).2 ((blockSum_low_action_iff d).1 l).2 rfl rfl rfl) i
  · rintro ⟨ν, ⟨v, c⟩, rfl⟩
    refine (eq_zero_of_zsmul_eq_zero e a p q m v).2 ⟨pa, ?_, fun φ => ⟨⟨⟨_, mem_span_iff_forall_linear_functionals.1 c φ, rfl⟩, pp ν v φ⟩, _, ⟨mem_span_iff_forall_linear_functionals.1 c φ, pp ν v φ⟩, rfl⟩⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, u', rfl⟩
    exact ⟨_, ⟨t.1 x u.1 y u'.1, (mem_of_eq_of_mem2 (pairEmbed_bracket e x y) (𝔭.lie_mem u.2 u'.2) :)⟩, secondEmbed_bracket e a p q x y⟩

theorem eq_of_comp_equiv_symm_eq {𝔥} {G₂ : RationalSubspace E₂.n} (s : IsSaturated2 𝔲 𝔥) (m : μ ∈ hermitianDomain2 D μ₀) (m' : ν ∈ hermitianDomain2 D μ₀) (h : ExplicitAbc B B e₂ 𝔥 G₂ (e.σ μ) (e.σ ν)) :
    ∃ G, IsLieClosed2 D G ∧ eval2 D μ₀ μ G = {μ' ∈ hermitianDomain2 D μ₀ | ExplicitAbc B B e₂ 𝔥 G₂ (e.σ μ) (e.σ μ')} := by
  refine ⟨𝔥.toSubmodule.comap (blockSumRepresentation e) ⊓ G₂.comap (kappa43 e P e₂), ⟨fun x u y v => ⟨(mem_of_eq_of_mem2 (pairEmbed_bracket e x y) (𝔥.lie_mem u.1 v.1) :),
    (mem_of_eq_of_mem2 (secondEmbed_bracket e a p q x y) (h.2.2.1 _ u.2 _ v.2) :)⟩, fun y b => ?_⟩, Set.ext fun μ' => and_congr_right fun c =>
      mem_span_iff_forall_linear_functionals.trans ((eq_zero_of_zsmul_eq_zero e a p q m c).trans ⟨fun k => k.2.2, fun k => ⟨h.1.2.1, h.2.2.1, k⟩⟩).symm⟩
  have c := (e.hyPolar.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, z⟩ := ((a.l.hML2 g r).2.2.1 𝔲 _).1 c
  have h0 : H e P *ᵥ y = 0 := (combined_map_mulVec_eq_zero_iff e (R := ℚ)).2 ⟨B.sum_single_mul_eq.1 (by rw [ratCastMatrix_rat, p, z, project_block_matrix a, map_zero]), alpha_eq_zero_of_positive_grade2 e (k := 1) (D.low b)⟩
  have k := (sigma_mem_and_period_identities e a p m).1.1
  have l := (sigma_mem_and_period_identities e a p m').1.1
  have o : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, T ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T := fun T u => ⟨u, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨Z, hZProp3, φ, hSpec50⟩ := exists_translate_with_graph_difference a e.hyPolar.1 k c
  obtain ⟨Z', hZAuxCondition, φ', hPhiAuxSpec⟩ := exists_translate_with_graph_difference a e.hyPolar.1 l c
  have s1 := s _ _ h.1 _ hZProp3 _ (o _ l)
  have s2 := s _ _ h.1 _ (o _ k) _ hZAuxCondition
  have t1 := MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.1 (sub_mem s1.2.2 h.1.2.2) φ
  have t2 := MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.1 (sub_mem s2.2.2 h.1.2.2) φ'
  rw [biquadratic_eval_difference_bounds a h.1.1 s1.1, hSpec50, sub_self, Matrix.map_zero _ φ.map_zero, ← e.ρ.map_zero] at t1
  rw [biquadratic_eval_difference_bounds a h.1.1 s2.1, hPhiAuxSpec, sub_self, Matrix.map_zero _ φ'.map_zero, ← e.ρ.map_zero] at t2
  exact ⟨⟨t1, (mem_of_eq_of_mem2 ((congrArg₂ (hJT e₂) h0 (mulVec_zero (H e P))).trans concat_zero) G₂.zero_mem :)⟩,
    t2, (mem_of_eq_of_mem2 ((congrArg₂ (hJT e₂) (mulVec_zero (H e P)) h0).trans concat_zero) G₂.zero_mem :)⟩

omit e p q in
theorem slice_definability_transfer : GenericFiberCorrespondence := fun _ _ _ _ _ _ _ _ e _ m _ _ q =>
  let ⟨_, p⟩ := exists_projected_rho_lift e a
  ⟨fun _ => one2 e a p q m, fun _ _ s _ => eq_of_comp_equiv_symm_eq e a p q s m⟩

end MixedShimura3.LiePairRepresentation
