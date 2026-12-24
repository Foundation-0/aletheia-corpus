/- Reading edition
Proves monotonicity of size bounds for data and blocks, height bounds on tagged
coefficients, and combines growth hypotheses to bound denominators after transporting
index data through an integer matrix.
-/

import P.SpecialSubvarieties.C.ComplexityOfMonomialProducts
import P.Shimura.D.DiagonalBlockLieEmbedding
import P.SpecialPoints.I.IntegralDescentBoundStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace PureShimura2.LinearGroup.ResidueSubspaceFamily MixedDatum ShimuraComponentBounds ShimuraComponentBounds.Morphism3
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound flagWeightsSatisfy isBoundedDatum ReducedFourVertexData SymplecticGrowth)
open PureShimuraBounds2.AlgebraicHeight (alg_bound_mono of_int_cast_abs_le bounded_zero3)
open PureShimuraBounds2.K (hFrame7 hcLe3 le_ack_six_of_scale_bound)
open Siegel2 (MatrixFamily)
open MixedShimura2 (reindexedBlockDiagonal)
variable {g r Z Y : ℕ} {F : ℕ → ℕ}

theorem sizeAtMost_mono {D : Datum2} (h : isBoundedDatum D Z) (l : Z ≤ Y) : isBoundedDatum D Y :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun i => alg_bound_mono (h.2.2 i) l⟩
theorem blockSize_mono {B : MixedDatum g} (h : IsBoundedContext B Z) (l : Z ≤ Y) : IsBoundedContext B Y :=
  ⟨sizeAtMost_mono h.1 l, sizeAtMost_mono h.2.1 l, sizeAtMost_mono h.2.2.1 l, fun i j k => alg_bound_mono (h.2.2.2 i j k) l⟩
theorem forall_sumCombine_iff2 {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {α : Type} {x x'} (Q : α → Prop) :
    (∀ i, Q (hJT e x x' i)) ↔ (∀ i, Q (x i)) ∧ ∀ i, Q (x' i) := e.surjective.forall.trans (Sum.forall.trans (by simp [concat_apply_equiv]))
theorem taggedRows_complex_eq_sum {n : ℕ} (b : Fin n → MatrixFamily g ℤ) (a : Vec2 n ℂ) (p q) : taggedConsistencyRows ℂ b a p q = ∑ i, a i * b i p q := by
  simp [latticeMap_apply, Matrix.sum_apply]
theorem coeff_height_of_block_size {B : MixedDatum g} {b} (e : B.ρ = taggedConsistencyRows ℚ b) (h : IsBoundedContext B Z) (i p q) : flagWeightsSatisfy Z (b i p q : ℂ) := by
  have := PureShimuraBounds2.K.P.height_bound_map (Rat.castHom ℂ) (h.2.2.2 i p q)
  rw [e, basisCombination_single] at this
  exact Rat.cast_intCast (α := ℂ) (b i p q) ▸ this
theorem consequence_of_common_and_shared {D E : Datum2} (ε : Fin D.n → Fin E.n) (z : ScaleAtLeast65536 Z) (h : ∀ y ∈ E.X, (fun a => y (ε a)) ∈ D.X)
    (monoElt : ∀ x y : Vec2 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (ε a)) = ad D.L ℚ (fun a => x (ε a)) *ᵥ fun a => y (ε a)) :
    ∃ α, ReducedFourVertexData Z α ∧ SymplecticGrowth E D α 0 ∧ ∀ y, realMatrix α *ᵥ y + 0 = fun a => y (ε a) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if ε a = k then 1 else 0 := ⟨of fun a k => _, fun _ _ => rfl⟩
  have k : ∀ y, α *ᵥ y = fun a => y (ε a) := fun y => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ y, realMatrix α *ᵥ y + 0 = fun a => y (ε a) := fun y => funext fun a => by
    simp [e, realMatrix, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have o : 1 ≤ Z := le_trans (by decide) z
  refine ⟨α, fun a j => ?_, ⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun y u => k' y ▸ h y u⟩, k'⟩
  · rw [e]
    split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ of_int_cast_abs_le (by simpa using o) o, bounded_zero3 o]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, monoElt]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(PrimeFiltrationFamily.bot_compatible (mem_connectedComponentIn D.mem)).2.1, zero_mem _⟩ : D.partner 0 ≤ ⊥) u), mulVec_zero]

variable {B B' : MixedDatum g} {B₂ : MixedDatum (g + g)} {E₂ : Datum2} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.IsDirectSumDecomposition.n → MatrixFamily g ℤ} {b' : Fin B'.IsDirectSumDecomposition.n → MatrixFamily g ℤ} {b₂ : Fin B₂.IsDirectSumDecomposition.n → MatrixFamily (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem RationalPeriodMap.small (h : RationalPeriodMap e e₂ b b' b₂ Λ) (ρ : B.ρ = taggedConsistencyRows ℚ b) (ρ' : B'.ρ = taggedConsistencyRows ℚ b') (ρ₂ : B₂.ρ = taggedConsistencyRows ℚ b₂) (s : IsBoundedContext B Z) (s' : IsBoundedContext B' Z)
    (s₂ : IsBoundedContext B₂ Z) (i k) : |Λ i k| ≤ A 5 Z := by
  have z := s.1.1
  have o : 1 ≤ Z := le_trans (by decide) z
  have l := fun j => ShimuraComponentBounds.ackIterate_mono (Nat.zero_le j) Z
  obtain ⟨a, d, a', d', w⟩ := jet_block_map_eq_top (e₂ := e₂) (Pi.single k (1 : ℂ))
  have q : ∀ j, flagWeightsSatisfy Z (Pi.single (M := fun _ => ℂ) k 1 j) := fun j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [Int.cast_one (R := ℂ) ▸ of_int_cast_abs_le (by simpa using o) o, bounded_zero3 o]
  rw [w, forall_sumCombine_iff2, forall_sumCombine_iff2, forall_sumCombine_iff2] at q
  obtain ⟨t, u, v⟩ := h.ex ℂ a d a' d'
  have : ∀ j, flagWeightsSatisfy (A 5 Z) (hJT B₂.e t (hJT e d d') j) := (forall_sumCombine_iff2 _).2 ⟨fun j => A_A_eq_add 4 1 Z ▸ presentedSubmodule ((hcLe3 z).exists_model_with_given_periods 1) (s₂.2.1.2.1.1.trans (l 1))
    (b := fun p : _ × _ => fun i => b₂ i p.1 p.2) (t := fun p => taggedConsistencyRows ℂ b₂ t p.1 p.2) (fun p i => alg_bound_mono (coeff_height_of_block_size ρ₂ s₂ _ _ _) (l 1)) (fun p => by
      rw [v, blockDiag_apply, reindex_apply, submatrix_apply]
      generalize (MixedShimura2.e3 g g).symm p.1 = p1
      generalize (MixedShimura2.e3 g g).symm p.2 = p2
      rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
      exacts [(taggedRows_complex_eq_sum b a p1 p2).symm.subst (ofReal_dotProduct z s.2.1.2.1.1 q.1.1 fun i => coeff_height_of_block_size ρ s i _ _), bounded_zero3 (o.trans (l 1)),
        bounded_zero3 (o.trans (l 1)), (taggedRows_complex_eq_sum b' a' p1 p2).symm.subst (ofReal_dotProduct z s'.2.1.2.1.1 q.2.1 fun i => coeff_height_of_block_size ρ' s' i _ _)])
    (fun x => ⟨fun c => h.m₂.basisCombination_injective (Matrix.ext fun p p' => (taggedRows_complex_eq_sum _ _ _ _).trans (c (p, p'))), fun c p => c ▸ (taggedRows_complex_eq_sum _ _ _ _).symm⟩) j,
    (forall_sumCombine_iff2 _).2 ⟨fun j => alg_bound_mono (q.1.2 j) (l 5), fun j => alg_bound_mono (q.2.2 j) (l 5)⟩⟩
  rw [← u, ← w] at this
  simpa using ((PureShimuraBounds2.K.everyAtom.algebraic_height_properties _ _ (this i)).2.2.2.2.2.2 (Λ i k) (by simp)).2
theorem RationalPeriodMap.iterated_denominator_bound (h : RationalPeriodMap e e₂ b b' b₂ Λ) (a₀ : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) (inducedMap : MonotoneWithAckermannLowerBound F) (gatherAt : PureShimuraBounds2.AdaptedPolynomialBasis F) (s₂ : isBoundedDatum E₂ Z)
    (s : isBoundedDatum B₂.E Z) (hA : ∀ i j, |Λ i j| ≤ A 5 Z) {U N y} (o : E₂.TorsionMatrixCompatibility U y) (d : E₂.PrimePowerOrbitLocalSpec U N) (n : N ≤ Z) :
    ∃ N' ≤ F^[5] Z, B₂.E.PrimePowerOrbitLocalSpec (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, la, ha⟩ := scaleChain B₂.E Z s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  obtain ⟨γ, hγ, q⟩ := (gatherAt E₂ Z s₂).1 y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 t o).1
  obtain ⟨v, hVSpec⟩ := ((x.overflow_le_bucket_capacity E₂ _ _ o').2.1 N).1 (PrimeFiltrationFamily.projection_level_map_aut t d)
  have sp : SpannedByBounded _ (F (F Z) * N ^ 2) := EffectiveHeightBounds4.le_of_basis_mem hVSpec o' fun i => Submodule.subset_span ⟨(hVSpec.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast (gatherAt E₂ _ (sizeAtMost_mono s₂ (lt_growth_self inducedMap Z).le)).2.1 _ _ N v q o' hVSpec j i⟩
  obtain ⟨N', nb, hNPrimeSpec⟩ := (ha _ (E₂.n * (A 5 Z * (F (F Z) * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (HeightBoundedSubspaces.indicator2 sp fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (PrimeFiltrationFamily.int_cast_mulVec_rat _ _).symm, fun i => HeightBoundedSubspaces.rowSchedule (hA i) v⟩))).1 _
    (h.hIdentity5.left_combined_of_linear_input (fun w => by rw [ratCast_intMatrix_eq, h.monoElt]) (h.mulVec_mem_of_mem_product a₀.l o'.1) o')
  obtain ⟨η, i, j⟩ := h.isAut_unipotent_real a₀.G.f.hCoefficientNorm a₀.G.f.hLTwo x.lv (inv_mem hγ)
  refine ⟨N', nb.trans ?_, ?_⟩
  · have l : Z ≤ F^[4] Z := iterate_mono_count inducedMap (Nat.zero_le 4) Z
    have z : ScaleAtLeast65536 (F^[4] Z) := le_trans s.1 l
    have c := fun j (u : j ≤ 9 * 4) => (ShimuraComponentBounds.ackIterate_mono u Z).trans (ackIterate_le_iterate inducedMap 4 Z)
    have : PureShimuraBounds2.K.levelPowerOperator (hFrame7 z) E₂.n 0 := ⟨s₂.2.1.1.trans l⟩
    have : PureShimuraBounds2.K.levelPowerOperator (hFrame7 z) N 0 := ⟨n.trans l⟩
    have : PureShimuraBounds2.K.levelPowerOperator (hFrame7 z) a 0 := ⟨la.trans (c 30 (by omega))⟩
    have : PureShimuraBounds2.K.levelPowerOperator (hFrame7 z) (A 5 Z) 0 := ⟨c 5 (by omega)⟩
    have : PureShimuraBounds2.K.levelPowerOperator (hFrame7 z) (F (F Z)) 0 := ⟨iterate_mono_count inducedMap (m := 2) (by omega) Z⟩
    exact (le_ack_six_of_scale_bound z _).trans (((ShimuraComponentBounds.ackIterate_mono (by omega) _).trans (inducedMap.le _)).trans (apply_le_iterate_succ5 inducedMap le_rfl))
  convert PrimeFiltrationFamily.projection_level_map_aut i hNPrimeSpec using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (castMap2 γ⁻¹), show castMap2 γ⁻¹ * castMap2 γ = 1 from (cast_integral_matrix_inv_products γ).2, one_mulVec]
theorem exists_target_index_with_bounds (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) (inducedMap : MonotoneWithAckermannLowerBound F) (gatherAt : PureShimuraBounds2.AdaptedPolynomialBasis F) (p : IsProductDatum e) (p₂ : IsProductDatum e₂) (s : IsBoundedContext B Z) (s' : IsBoundedContext B' Z)
    (s₂ : IsBoundedContext B₂ Z) (t : isBoundedDatum E₂ Z) (G : RationalSubspace E₂.n) : ∃ U : RationalSubspace B₂.E.n, (∀ N ≤ Z, ∀ y, E₂.TorsionMatrixCompatibility G y → E₂.PrimePowerOrbitLocalSpec G N → ∃ N' ≤ F^[5] Z, B₂.E.PrimePowerOrbitLocalSpec U N') ∧
      ∀ 𝔥 (x : B.P r) (x' : B'.P r), IsAdmissibleExtension (B := B₂) (𝔥, U) (reindexedBlockDiagonal x.1 x'.1, prob e x.2 x'.2) ↔ ExplicitAbc B B' e₂ 𝔥 G x x' := by
  obtain ⟨b, ρ, m⟩ := exists_basis_of_siegelModel B.sum_single_mul_eq
  obtain ⟨b', ρ', m'⟩ := exists_basis_of_siegelModel B'.sum_single_mul_eq
  obtain ⟨b₂, ρ₂, m₂⟩ := exists_basis_of_siegelModel B₂.sum_single_mul_eq
  obtain ⟨Λ, h⟩ := exists_product_lattice_map p p₂ m m' m₂
  refine ⟨_, fun N n y o d => h.iterated_denominator_bound a x scaleChain inducedMap gatherAt t s₂.2.2.1 (h.small ρ ρ' ρ₂ s s' s₂) o d n, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, hMOneSpec⟩ := (MixedShimura2.LT.BlockSum.siegelBlockSum_mem_mixed_iff _ _).1 u.1
  refine and_congr ((paired_point_mem_domain B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (paired_point_mem_domain B m1) (paired_point_mem_domain B' hMOneSpec))).symm))
    (and_congr h.hIdentity5.sub2 ?_)
  rw [h.flipFirstBlock a.l m1 hMOneSpec, ← ratCast_intMatrix_eq]
  exact h.hIdentity5.mem_hom_iff_intertwines

end MixedShimura3.T
