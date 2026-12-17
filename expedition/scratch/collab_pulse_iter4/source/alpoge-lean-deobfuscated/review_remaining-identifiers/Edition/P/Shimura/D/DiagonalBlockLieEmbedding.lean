/- Reading edition
Constructs the block-diagonal embedding of matrix Lie algebras into a doubled size, proves
it is a Lie homomorphism compatible with complexification and weights, and studies the
subalgebra annihilating the low basis vectors.
-/

import P.Shimura.B.BlockDiagonalProductsOfShimuraData
import P.MixedShimura.B.BlockLieActionsAndProductLoci
import P.MixedShimura.C.ComplexStructuresOnMixedPeriods

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open Matrix Complex PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace PureShimura2.LinearGroup.ResidueSubspaceFamily MixedShimura2.LT.BlockSum MixedDatum
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex IsInfinitesimallySymplectic SubFamily siegelProof)
open MixedShimura2 (left_auxiliary_condition_proof reindexedBlockDiagonal castBlock IsParabolicInfinitesimal low siegelBlockMatrices tau2)
open MixedShimura2.BlockLieProducts (blockSum_add_blockSum blockSum_sub_blockSum smul_blockSum blockSum_form_condition_iff blockSum_low_action_iff blockSum_injective)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem topLeft_blockSum_eq_pair {R : Type} [CommRing R] (A B : MatrixFamily (g + r) R) : castBlock (left_auxiliary_condition_proof A B) = hOrderAux g R (castBlock A, castBlock B) := eq_blockDiag_of_entries fun u v => by
  have hSumMapEq : ∀ u, Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (MixedShimura2.e3 g g u) = symplecticSumEquiv g r g r
      (Sum.map (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
    rintro ((a | a) | (a | a)) <;> simp [MixedShimura2.e3, sumEquiv_inl_inl, sumEquiv_inl_inr, sumEquiv_inr_inl, sumEquiv_inr_inr]
  rw [castBlock, submatrix_apply, hSumMapEq, hSumMapEq, symplecticBlockSum_apply_equiv]
  rcases u with u | u <;> rcases v with v | v <;> rfl
def blockEmbedLinear (R : Type) [CommRing R] : MatrixFamily (g + r) R →ₗ[R] MatrixFamily ((g + g) + (r + r)) R :=
  ⟨⟨left_auxiliary_condition_proof 0, fun A B => by rw [blockSum_add_blockSum, add_zero]⟩, fun c A => by rw [smul_blockSum, smul_zero]; rfl⟩
def blockEmbedLieHom : MatrixFamily (g + r) ℚ →ₗ⁅ℚ⁆ MatrixFamily ((g + g) + (r + r)) ℚ where
  toLinearMap := blockEmbedLinear ℚ
  map_lie' {A B} := show left_auxiliary_condition_proof 0 (A * B - B * A) = left_auxiliary_condition_proof 0 A * left_auxiliary_condition_proof 0 B - left_auxiliary_condition_proof 0 B * left_auxiliary_condition_proof 0 A by
    rw [symplecticBlockSum_mul, symplecticBlockSum_mul, blockSum_sub_blockSum, sub_self]
theorem toC_blockEmbed (A : MatrixFamily (g + r) ℚ) : MixedShimura2.toC (blockEmbedLieHom A) = left_auxiliary_condition_proof 0 (MixedShimura2.toC A) :=
  (MixedShimura2.BlockLieProducts.toC_blockSum 0 A).trans (congrArg (left_auxiliary_condition_proof · _) (Matrix.map_zero _ Rat.cast_zero))
theorem degreeBlock_map_blockEmbed (𝔩 : Siegel2.Lie (g + r)) : MixedShimura2.degreeBlock (𝔩.map blockEmbedLieHom) = (MixedShimura2.degreeBlock 𝔩).map (blockEmbedLinear ℂ) := by
  rw [MixedShimura2.degreeBlock, MixedShimura2.degreeBlock, Submodule.map_span, Set.image_image]
  exact congrArg _ ((Set.image_image _ _ _).trans (Set.image_congr' toC_blockEmbed))
theorem weight_map_blockEmbed_tensor (𝔩 : Siegel2.Lie (g + r)) (s T : CoordinateFamily (g + r)) : MixedShimura2.hFinMod (𝔩.map blockEmbedLieHom) (reindexedBlockDiagonal s T) = MixedShimura2.hFinMod 𝔩 T := by
  let β : CoordinateFamily (g + r) →ₗ[ℂ] CoordinateFamily ((g + g) + (r + r)) := (reindexLinearEquiv ℂ ℂ (MixedShimura2.blockIndexEquiv g r g r) (MixedShimura2.blockIndexEquiv g r g r)).toLinearMap ∘ₗ
    ⟨⟨fun Δ => fromBlocks 0 0 0 Δ, fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
  have : MixedShimura2.lieTangentSubspace (𝔩.map blockEmbedLieHom) (reindexedBlockDiagonal s T) = (MixedShimura2.lieTangentSubspace 𝔩 T).map β := by
    rw [MixedShimura2.BlockLieProducts.tangentSpace_eq_map_ev, MixedShimura2.BlockLieProducts.tangentSpace_eq_map_ev, degreeBlock_map_blockEmbed, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext (MixedShimura2.BlockLieProducts.ev_blockSum_zero_left s T))
  exact (congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) this).trans (Submodule.equivMapOfInjective β
    (fun _ _ h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) _).finrank_eq.symm
theorem commutator_kills_low {A B : MatrixFamily (g + r) ℚ} (a : IsParabolicInfinitesimal A) (b : IsParabolicInfinitesimal B) :
    IsInfinitesimallySymplectic (A * B - B * A) ∧ ∀ j, (A * B - B * A) *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j := ⟨commutator_mem4 a.1 b.1, fun j => by
  obtain ⟨-, c, a⟩ := a
  obtain ⟨-, d, b⟩ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self, zero_smul]⟩
def lowAnnihilatorLie (g r : ℕ) : Siegel2.Lie (g + r) where
  carrier := {A | IsInfinitesimallySymplectic A ∧ ∀ j, A *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j}
  zero_mem' := ⟨(symplecticLieAlgebra _ ℚ).zero_mem, fun j => by rw [zero_mulVec, zero_smul]⟩
  add_mem' a b := ⟨(symplecticLieAlgebra _ ℚ).add_mem a.1 b.1, fun j => by rw [add_mulVec, a.2, b.2, zero_smul, add_zero]⟩
  smul_mem' c _ a := ⟨(symplecticLieAlgebra _ ℚ).smul_mem c a.1, fun j => by rw [smul_mulVec, a.2, zero_smul, smul_zero]⟩
  lie_mem' a b := commutator_kills_low ⟨a.1, 0, a.2⟩ ⟨b.1, 0, b.2⟩
theorem blockEmbed_isLowEigen {A : MatrixFamily (g + r) ℚ} (a : A ∈ lowAnnihilatorLie g r) : IsParabolicInfinitesimal (blockEmbedLieHom A) :=
  ⟨blockSum_form_condition_iff.2 ⟨(symplecticLieAlgebra _ ℚ).zero_mem, a.1⟩, 0, (blockSum_low_action_iff 0).2 ⟨(lowAnnihilatorLie g r).zero_mem.2, a.2⟩⟩
theorem paired_point_mem_domain (B : MixedDatum g) {x : B.P r} (m : x.1 ∈ siegelBlockMatrices g r) : B.flipFirstBlock x ∈ B.E.X ↔ x.2 ∈ B.D.X :=
  (B.levelPowerOperator_prod.2.1 _ _).trans (and_iff_right (B.sum_single_mul_eq.2.2.2.2.1.1 m.2))
theorem mem_span_iff_exists_lie {B : MixedDatum g} {𝔩 : Siegel2.Lie (g + r)} {a : Vec2 B.E.n ℚ} :
    a ∈ Submodule.span ℚ {a : Vec2 B.E.n ℚ | ∃ A ∈ 𝔩, castBlock A = B.ρ fun i => a (B.e (.inl i))} ↔
      ∃ A ∈ 𝔩, castBlock A = B.ρ fun i => a (B.e (.inl i)) := ⟨fun h => by
  induction h using Submodule.span_induction with
  | mem a h => exact h
  | zero => exact ⟨0, zero_mem _, (map_zero B.ρ).symm⟩
  | add a a' _ _ h h' =>
    obtain ⟨A, u, v⟩ := h
    obtain ⟨A', u', v'⟩ := h'
    exact ⟨A + A', add_mem u u', (congrArg₂ (· + ·) v v').trans (map_add B.ρ _ _).symm⟩
  | smul c a _ h =>
    obtain ⟨A, u, v⟩ := h
    exact ⟨c • A, 𝔩.smul_mem c u, (congrArg (c • ·) v).trans (map_smul B.ρ _ _).symm⟩, fun h => Submodule.subset_span h⟩

variable (l : MixedShimura2.auxiliaryForms)
include l
theorem mem_lieSpan_iff {A : MatrixFamily (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : MatrixFamily (g + r) ℚ | IsParabolicInfinitesimal A ∧ castBlock A = 0} ↔ IsParabolicInfinitesimal A ∧ castBlock A = 0 := by
  obtain ⟨𝔭, h, -⟩ := (l.hMatrixInput g r).2.1
  have q := (l.hML2 g r).1 ℚ
  let W : Siegel2.Lie (g + r) :=
    { carrier := {A | IsParabolicInfinitesimal A ∧ castBlock A = 0}
      zero_mem' := ⟨(h _).1 (zero_mem _), rfl⟩
      add_mem' := fun a b => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), (congrArg₂ (· + ·) a.2 b.2).trans (add_zero _)⟩
      smul_mem' := fun c _ a => ⟨(h _).1 (𝔭.smul_mem c ((h _).2 a.1)), (congrArg (c • ·) a.2).trans (smul_zero _)⟩
      lie_mem' := fun {A B} a b => ⟨(h _).1 (𝔭.lie_mem ((h _).2 a.1) ((h _).2 b.1)), by
        obtain ⟨⟨s, c, t⟩, u⟩ := a
        obtain ⟨⟨s', c', t'⟩, -⟩ := b
        obtain ⟨a, v, S, z, -, rfl⟩ := ((l.hML2 g r).2.1 ℚ A (-c)).1 ⟨s, fun j => by rw [neg_neg, t]⟩
        obtain ⟨a', v', S', z', -, rfl⟩ := ((l.hML2 g r).2.1 ℚ B (-c')).1 ⟨s', fun j => by rw [neg_neg, t']⟩
        rw [(q _ 0 0 _ 0 _ 0 _ 0).2.2.1] at u
        rw [Ring.lie_def, (q _ _ 0 _ _ _ _ _ _).2.2.2.2 z z', (q _ 0 0 _ 0 _ 0 _ 0).2.2.1, u, mul_zero, zero_mul, sub_self]⟩ }
  exact ⟨fun m => (LieSubalgebra.lieSpan_le (K := W)).2 subset_rfl m, fun m => LieSubalgebra.subset_lieSpan m⟩
theorem lowAnnihilator_weight_and_contains {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : MixedShimura2.TorsionMatrixCompatibility (lowAnnihilatorLie g r) T ∧ ∀ T' ∈ siegelBlockMatrices g r, T' ∈ MixedShimura2.lieLocus (lowAnnihilatorLie g r) T := by
  have a := fun T h => ((l.hMatrixInput g r).2.2 T h).1
  refine ⟨(((l.hMatrixInput g r).2.2 T h).2.2.2.1 (lowAnnihilatorLie g r) fun A a => ⟨a.1, 0, a.2⟩).2 fun A u => (LieSubalgebra.mem_normalizer_iff _ _).2
    fun B b => commutator_kills_low ((a T h).2.1 A u) ⟨b.1, 0, b.2⟩, fun T' h' => ⟨h', MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.2 fun f => ?_⟩⟩
  have s := fun T h => ((a T h).2.1 _ (MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.1 (a T h).2.2 f)).1
  have e : ∀ T ∈ siegelBlockMatrices g r, ∀ j, (MixedShimura2.inducedMap T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT j =>
    (MixedShimura2.BlockLieProducts.mulVec_low_eq_smul_iff _ _ j).2 fun y => by
      rw [Matrix.map_apply, (MixedShimura2.BlockLieProducts.mulVec_low_eq_smul_iff _ _ j).1 ((((l.hMFourth g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
  rw [Matrix.map_sub f f.map_sub]
  exact ⟨(symplecticLieAlgebra _ ℚ).sub_mem (s _ h') (s _ h), fun j => by rw [sub_mulVec, e T h, e T' h', sub_self, zero_smul]⟩
theorem topLeft_graph_eq_map_tau {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : castBlock (MixedShimura2.inducedMap T) = (Siegel2.hcLe2 (tau2 T)).map ofReal := by
  rw [(l.hMFourth g r T h).2.2.1]
  exact ((l.hML2 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1

variable {B B' : MixedDatum g} {B₂ : MixedDatum (g + g)} {E₂ : Datum2} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.IsDirectSumDecomposition.n → MatrixFamily g ℤ} {b' : Fin B'.IsDirectSumDecomposition.n → MatrixFamily g ℤ} {b₂ : Fin B₂.IsDirectSumDecomposition.n → MatrixFamily (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : RationalPeriodMap e e₂ b b' b₂ Λ)
include h
theorem RationalPeriodMap.flipFirstBlock {x : B.P r} {x' : B'.P r} (m : x.1 ∈ siegelBlockMatrices g r) (m' : x'.1 ∈ siegelBlockMatrices g r) :
    B₂.flipFirstBlock (r := r + r) (reindexedBlockDiagonal x.1 x'.1, prob e x.2 x'.2) = Λ.map (Int.cast : ℤ → ℝ) *ᵥ hJT e₂ (B.flipFirstBlock x) (B'.flipFirstBlock x') := by
  have m₂ := (siegelBlockSum_mem_mixed_iff _ _).2 ⟨m, m'⟩
  have c : Siegel2.hcLe2 (tau2 (reindexedBlockDiagonal x.1 x'.1)) = hOrderAux g ℝ (Siegel2.hcLe2 (tau2 x.1), Siegel2.hcLe2 (tau2 x'.1)) := Matrix.map_injective ofReal_injective (by
    dsimp only
    rw [← topLeft_graph_eq_map_tau l m₂, complexStructure_siegelBlockSum l.hMFourth _ _ m₂, topLeft_blockSum_eq_pair, topLeft_graph_eq_map_tau l m, topLeft_graph_eq_map_tau l m', map_block_sum _ ofReal_zero])
  rw [h.m₂.hcLe2 (tau2 _) m₂.2, h.m.hcLe2 (tau2 _) m.2, h.m'.hcLe2 (tau2 _) m'.2, ← Prod.smul_mk, map_smul] at c
  exact (h.iff.2 ⟨smul_right_injective _ two_ne_zero c, rfl⟩).symm
theorem RationalPeriodMap.mulVec_mem_of_mem_product {y} (m : y ∈ E₂.X) : Λ.map (Int.cast : ℤ → ℝ) *ᵥ y ∈ B₂.E.X := by
  obtain ⟨a, d, a', d', rfl⟩ := jet_block_map_eq_top (e₂ := e₂) y
  rw [concat_mem_domain_iff h.p₂, concat_mem_domain_iff B.levelPowerOperator_prod, concat_mem_domain_iff B'.levelPowerOperator_prod] at m
  obtain ⟨τ, t, rfl⟩ := h.m.bij.2.2 m.1.1
  obtain ⟨τ', t', rfl⟩ := h.m'.bij.2.2 m.2.1
  obtain ⟨u, v, -⟩ := (l.hSymmetricInput g 0).2.1 τ t 0 0 isSymm_zero
  obtain ⟨u', v', -⟩ := (l.hSymmetricInput g 0).2.1 τ' t' 0 0 isSymm_zero
  rw [← v, ← v']
  exact h.flipFirstBlock l (x := (_, d)) (x' := (_, d')) u u' ▸ (paired_point_mem_domain B₂ ((siegelBlockSum_mem_mixed_iff _ _).2 ⟨u, u'⟩)).2 ((h.p.2.1 _ _).2 ⟨m.1.2, m.2.2⟩)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem RationalPeriodMap.den (G : MixedShimura2.GeometricAndArithmeticHypotheses) (x : LieAndAnalyticInputs) (scaleChain : BlockStatementFamily) : ∃ c : ℕ, ∀ U N y, E₂.TorsionMatrixCompatibility U y → E₂.PrimePowerOrbitLocalSpec U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.PrimePowerOrbitLocalSpec (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨c, PP, hc, R⟩ := x.red E₂
  obtain ⟨a, ha⟩ := scaleChain B₂.E
  choose C1 h1 using fun P : IntGL E₂.n => EffectiveHeightBounds4.exists_cell_projection_bound x.exists_cell_projection_bound P hc
  obtain ⟨A, hA⟩ := (Set.finite_range fun p : _ × _ => (Λ p.1 p.2).natAbs).bddAbove
  obtain ⟨k, hk⟩ := HeightBoundedSubspaces.exists_eval_le_pow ((C E₂.n * (C A * (C (PP.sup C1) * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, q⟩ := R y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 t o).1
  have s := HeightBoundedSubspaces.mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ N q o' (PrimeFiltrationFamily.projection_level_map_aut t d)).1 (by gcongr; exact Finset.le_sup hP)
  obtain ⟨N', nb, hNSpec⟩ := (ha _ (E₂.n * (A * (PP.sup C1 * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (HeightBoundedSubspaces.indicator2 s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (PrimeFiltrationFamily.int_cast_mulVec_rat _ _).symm, fun i => HeightBoundedSubspaces.rowSchedule (fun j => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hA ⟨(i, j), rfl⟩) v⟩))).1 _
    (h.hIdentity5.left_combined_of_linear_input (fun w => by rw [ratCast_intMatrix_eq, h.monoElt]) (h.mulVec_mem_of_mem_product l o'.1) o')
  obtain ⟨η, i, j⟩ := h.isAut_unipotent_real G.f.hCoefficientNorm G.f.hLTwo x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert PrimeFiltrationFamily.projection_level_map_aut i hNSpec using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (castMap2 γ⁻¹), show castMap2 γ⁻¹ * castMap2 γ = 1 from (cast_integral_matrix_inv_products γ).2, one_mulVec]
theorem RationalPeriodMap.one2 (ρ' : B'.ρ = taggedConsistencyRows ℚ b') (ρ₂ : B₂.ρ = taggedConsistencyRows ℚ b₂) {x : B.P r} (hx : x ∈ B.X r) {k : B'.L r} {x'} (o : TorsionMatrixCompatibility k x')
    (z : k.1 ≤ lowAnnihilatorLie g r) : ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (reindexedBlockDiagonal x.1 z.1, prob e x.2 z.2)
      TorsionMatrixCompatibility k₂ (j x') ∧ pairedLocus k₂ (j x') = j '' pairedLocus k x' ∧ hFinMod k₂ (j x') = hFinMod k x' := by
  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin B₂.E.n) (Fin B'.E.n) ℤ, ∀ (R : Type) [CommRing R] w,
      β.map (Int.cast : ℤ → R) *ᵥ w = Λ.map Int.cast *ᵥ hJT e₂ 0 w := ⟨Λ.submatrix id (e₂ ∘ .inr), fun R _ w => funext fun i => by
    simp [mulVec, dotProduct, ← e₂.sum_comp, concat_apply_equiv]⟩
  have hIdentity5 : BoundedEntries2 B'.E B₂.E (β.map Int.cast) := ⟨fun v w q => by
    rw [ratCast_intMatrix_eq, mulVecLin_apply, mulVecLin_apply, hβ, hβ] at q
    exact ((concat_inj_iff _ _ _ _).1 (h.inj q)).2, fun v w => by rw [hβ, hβ, hβ, ← h.monoElt, ad_concat_mulVec h.p₂, mulVec_zero]⟩
  have hFlipMem : ∀ z : B'.P r, z.1 ∈ siegelBlockMatrices g r → B'.flipFirstBlock z ∈ B'.E.X → B₂.flipFirstBlock (r := r + r) (reindexedBlockDiagonal x.1 z.1, prob e x.2 z.2) ∈ B₂.E.X := fun z u v =>
    (paired_point_mem_domain B₂ ((siegelBlockSum_mem_mixed_iff _ _).2 ⟨hx.1, u⟩)).2 ((h.p.2.1 _ _).2 ⟨hx.2, (paired_point_mem_domain B' u).1 v⟩)
  have hAdFlip : ∀ w, ad B₂.E.L ℝ (B₂.flipFirstBlock (r := r + r) (reindexedBlockDiagonal x.1 x'.1, prob e x.2 x'.2)) *ᵥ (realMatrix (β.map Int.cast) *ᵥ w) =
      realMatrix (β.map Int.cast) *ᵥ (ad B'.E.L ℝ (B'.flipFirstBlock x') *ᵥ w) := fun w => by
    rw [ratCast_intMatrix_eq, hβ, hβ, h.flipFirstBlock l hx.1 o.1.1, ← h.monoElt, ad_concat_mulVec h.p₂, mulVec_zero]
  have m₂ := (siegelBlockSum_mem_mixed_iff _ _).2 ⟨hx.1, o.1.1⟩
  have gb := @complexStructure_siegelBlockSum g r g r l.hMFourth
  refine ⟨(k.1.map blockEmbedLieHom, k.2.map (β.map Int.cast).mulVecLin), ⟨⟨m₂, ?_, ?_⟩, hIdentity5.left_combined_of_linear_input hAdFlip (hFlipMem _ o.1.1 o.2.1) o.2⟩,
    Set.Subset.antisymm ?_ ?_, congrArg₂ (· + ·) ((congrArg (MixedShimura2.hFinMod · _) (le_antisymm ?_ ?_)).trans (weight_map_blockEmbed_tensor _ _ _))
      ((congrArg (B₂.E.hFinMod · _) (le_antisymm ?_ ?_)).trans (hIdentity5.hFinMod hAdFlip (hFlipMem _ o.1.1 o.2.1)))⟩
  · rintro _ ⟨A, a, rfl⟩
    exact blockEmbed_isLowEigen (z a)
  · rintro _ ⟨A, a, rfl⟩
    refine (degreeBlock_map_blockEmbed _).ge ⟨_, o.1.2.2 A a, show left_auxiliary_condition_proof 0 _ = MixedShimura2.inducedMap (reindexedBlockDiagonal _ _) * MixedShimura2.toC (blockEmbedLieHom A) - MixedShimura2.toC (blockEmbedLieHom A) * MixedShimura2.inducedMap (reindexedBlockDiagonal _ _) from ?_⟩
    rw [gb _ _ m₂, toC_blockEmbed, symplecticBlockSum_mul, symplecticBlockSum_mul, blockSum_sub_blockSum, mul_zero, zero_mul, sub_self]
  · rintro ⟨Z, y⟩ ⟨⟨m, u⟩, v, w⟩
    obtain ⟨Y, a, c⟩ := (degreeBlock_map_blockEmbed _).le u
    replace c : MixedShimura2.inducedMap Z = left_auxiliary_condition_proof (0 + MixedShimura2.inducedMap x.1) (Y + MixedShimura2.inducedMap x'.1) := by rw [← blockSum_add_blockSum, ← gb _ _ m₂]; exact (eq_sub_iff_add_eq.1 c).symm
    obtain ⟨s, T, rfl⟩ := MixedShimura2.BlockLieProducts.matrixBlock l.hMFourth m c
    obtain ⟨y, y', rfl⟩ := exists_concat_eq e y
    obtain ⟨c1, c2⟩ := blockSum_injective ((gb _ _ m).symm.trans c)
    obtain ⟨m1, rho_inv_mul_rho⟩ := (siegelBlockSum_mem_mixed_iff _ _).1 m
    obtain rfl : s = x.1 := MixedShimura2.LocalUniformization.eq_of_graph_eq (l.hMFourth g r _ m1).1 (l.hMFourth g r _ hx.1).1 (c1.trans (zero_add _))
    obtain ⟨t, ht, htSpec⟩ := (map_real_span_mem _).le w
    rw [ratCast_intMatrix_eq, mulVecLin_apply, hβ, h.flipFirstBlock l hx.1 o.1.1, ← baseChangePointMap_eq y, h.flipFirstBlock l (x := (x.1, y)) (x' := (T, y')) m1 rho_inv_mul_rho, ← mulVec_sub, concat_sub] at htSpec
    obtain ⟨d1, rfl⟩ := (concat_inj_iff _ _ _ _).1 (h.inj htSpec)
    obtain rfl : y = x.2 := ((concat_inj_iff _ _ _ _).1 (sub_eq_zero.1 d1.symm)).2
    exact ⟨(T, y'), ⟨⟨rho_inv_mul_rho, by rwa [c2, add_sub_cancel_right]⟩, (paired_point_mem_domain B' rho_inv_mul_rho).2 ((h.p.2.1 _ _).1 ((paired_point_mem_domain B₂ m).1 v)).2, ht⟩, rfl⟩
  · rintro _ ⟨y, ⟨⟨m, u⟩, v, w⟩, rfl⟩
    have m' := (siegelBlockSum_mem_mixed_iff _ _).2 ⟨hx.1, m⟩
    refine ⟨⟨m', (degreeBlock_map_blockEmbed _).ge ⟨_, u, show left_auxiliary_condition_proof 0 _ = MixedShimura2.inducedMap (reindexedBlockDiagonal _ _) - MixedShimura2.inducedMap (reindexedBlockDiagonal _ _) by rw [gb _ _ m', gb _ _ m₂, blockSum_sub_blockSum, sub_self]⟩⟩,
      hFlipMem y m v, (map_real_span_mem _).ge ⟨_, w, ?_⟩⟩
    rw [ratCast_intMatrix_eq, mulVecLin_apply, hβ, h.flipFirstBlock l hx.1 o.1.1, h.flipFirstBlock l hx.1 m, ← mulVec_sub, concat_sub, sub_self]
  · rintro _ ⟨⟨A, a, rfl⟩, c⟩
    exact ⟨A, ⟨a, (mem_lieSpan_iff l).2 ⟨o.1.2.1 A a, congrArg Prod.snd (block_sum_injective2
      (((topLeft_blockSum_eq_pair 0 A).symm.trans ((mem_lieSpan_iff l).1 c).2).trans (map_zero _).symm))⟩⟩, rfl⟩
  · rintro _ ⟨A, ⟨a, c⟩, rfl⟩
    exact ⟨⟨A, a, rfl⟩, (mem_lieSpan_iff l).2 ⟨blockEmbed_isLowEigen (z a), (topLeft_blockSum_eq_pair 0 A).trans
      ((congrArg (fun C => hOrderAux g ℚ (0, C)) ((mem_lieSpan_iff l).1 c).2).trans (map_zero (hOrderAux g ℚ)))⟩⟩
  all_goals
    have hRhoIff : ∀ (w : Vec2 B'.E.n ℚ) (A : MatrixFamily (g + r) ℚ), (castBlock (blockEmbedLieHom A) = B₂.ρ fun i => (β.map Int.cast *ᵥ w) (B₂.e (.inl i))) ↔
        castBlock A = B'.ρ fun i => w (B'.e (.inl i)) := fun w A => by
      obtain ⟨a, d, rfl⟩ := exists_concat_eq B'.e w
      obtain ⟨s, u, v⟩ := h.ex ℚ 0 0 a d
      rw [hβ, ← concat_zero (e := B.e), u, concat_left_part, concat_left_part, ρ', ρ₂, v, map_zero, show castBlock (blockEmbedLieHom A) = _ from topLeft_blockSum_eq_pair 0 A, block_sum_injective2.eq_iff,
        Prod.mk.injEq]
      exact and_iff_right rfl
  · rintro _ ⟨⟨w, a, rfl⟩, c⟩
    obtain ⟨_, ⟨A, u, rfl⟩, v⟩ := mem_span_iff_exists_lie.1 c
    exact ⟨w, ⟨a, mem_span_iff_exists_lie.2 ⟨A, u, (hRhoIff w A).1 v⟩⟩, rfl⟩
  · rintro _ ⟨w, ⟨a, c⟩, rfl⟩
    obtain ⟨A, u, v⟩ := mem_span_iff_exists_lie.1 c
    exact ⟨⟨w, a, rfl⟩, mem_span_iff_exists_lie.2 ⟨_, ⟨A, u, rfl⟩, (hRhoIff w A).2 v⟩⟩
omit h l

theorem eq_zero_of_zsmul_eq_zero (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (l1 : SpecialSubvarietyAxioms) : ProductCompatibility4 := by
  intro g r B B' B₂ e E₂ e₂ p p₂
  obtain ⟨b, -, m⟩ := exists_basis_of_siegelModel B.sum_single_mul_eq
  obtain ⟨b', ρ', m'⟩ := exists_basis_of_siegelModel B'.sum_single_mul_eq
  obtain ⟨b₂, ρ₂, m₂⟩ := exists_basis_of_siegelModel B₂.sum_single_mul_eq
  obtain ⟨Λ, h⟩ := exists_product_lattice_map p p₂ m m' m₂
  obtain ⟨c, hc⟩ := h.den a.l a.G x y.scaleChain
  refine ⟨fun z hz k z' o => ?_, c, fun G => ⟨_, hc G, fun 𝔥 z z' => and_congr_right fun u => ?_⟩⟩
  · obtain ⟨n, w⟩ := lowAnnihilator_weight_and_contains a.l o.1.1
    obtain ⟨o', w', c1, c2⟩ := (((l1 g r B').2 k z').2 o).2.2.2 (lowAnnihilatorLie g r, ⊤) ⟨n, o.2.1, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
    have s : pairedLocus k z' ⊆ pairedLocus (lowAnnihilatorLie g r, ⊤) z' := fun t u => ⟨w _ u.1.1, u.2.1, mem_realSpan_top⟩
    have := h.one2 a.l ρ' ρ₂ hz o' inf_le_right
    rwa [w', Set.inter_eq_left.2 s, c1.antisymm (c2.1 s)] at this
  · obtain ⟨m1, rho_inv_mul_rho⟩ := (siegelBlockSum_mem_mixed_iff _ _).1 u.1
    refine and_congr ((paired_point_mem_domain B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (paired_point_mem_domain B m1) (paired_point_mem_domain B' rho_inv_mul_rho))).symm))
      (and_congr h.hIdentity5.sub2 ?_)
    rw [h.flipFirstBlock a.l m1 rho_inv_mul_rho, ← ratCast_intMatrix_eq]
    exact h.hIdentity5.mem_hom_iff_intertwines
end MixedShimura3.T
