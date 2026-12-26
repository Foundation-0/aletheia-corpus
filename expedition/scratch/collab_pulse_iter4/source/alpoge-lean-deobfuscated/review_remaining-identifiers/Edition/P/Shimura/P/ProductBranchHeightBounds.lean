/- Reading edition
Proves coefficient bounds for integer data of bounded size, including a Cramer-type bound
for injective integer matrices, and uses them to show the secondary branch condition holds
after iterating a growth function.
-/

import P.SpecialSubvarieties.D.DiagonalProductsAndPairedCounting
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.D.DiagonalBlockLieEmbedding
import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.SpecialPoints.P.PowerBoundsForNaturalPolynomials
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace PureShimura2.LinearGroup.ResidueSubspaceFamily MixedShimura2.LT.BlockSum MixedDatum
open Siegel2 (MatrixFamily SymplecticIndex)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PureShimuraBounds2.A

open Polynomial in
theorem abs_int_le_of_height_bound {R : ℕ} {c : ℤ} (h : PureShimuraBounds2.flagWeightsSatisfy R (c : ℚ)) : |c| ≤ R := by
  obtain ⟨P, p0, -, b, e⟩ := h
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨Q, q, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P p0 0
  generalize rootMultiplicity 0 P = k at q
  rw [map_zero, sub_zero] at q n
  replace e : P.eval c = 0 := Int.cast_injective (α := ℚ) ((aeval_algebraMap_apply_eq_algebraMap_eval c P).symm.trans (e.trans Int.cast_zero.symm))
  rw [q, eval_mul, eval_pow, eval_X, mul_eq_zero_iff_left (pow_ne_zero k c0)] at e
  have := b (0 + k)
  rw [q, coeff_X_pow_mul] at this
  exact (Int.le_of_dvd (abs_pos.2 (mt X_dvd_iff.2 n)) ((abs_dvd _ _).2 ((dvd_abs _ _).2 (IsRoot.dvd_coeff_zero e)))).trans this
theorem abs_coord_le_of_injective_matrix {μ : Type} [Fintype μ] {n X : ℕ} {M : Matrix μ (Fin n) ℤ} (inj : ∀ s, M *ᵥ s = 0 → s = 0) {s : Fin n → ℤ}
    (hM : ∀ i j, |M i j| ≤ X) (ht : ∀ i, |(M *ᵥ s) i| ≤ X) (j) : |s j| ≤ (n.factorial * (Fintype.card μ * (X * X)) ^ n : ℕ) := by
  have d : (Mᵀ * M).det ≠ 0 := fun z => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine v0 (inj v (dotProduct_self_eq_zero.1 ?_))
    have := congrArg (v ⬝ᵥ ·) e
    simp only [dotProduct_zero] at this
    rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
  have b (f t : μ → ℤ) (p : ∀ i, |f i| ≤ X) (q : ∀ i, |t i| ≤ X) : |∑ i, f i * t i| ≤ (Fintype.card μ * (X * X) : ℕ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * X) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
  have a := det_le (A := (Mᵀ * M).updateCol j ((Mᵀ * M) *ᵥ s)) (abv := AbsoluteValue.abs)
    (x := ((Fintype.card μ * (X * X) : ℕ) : ℤ)) fun i k => by
      rw [updateCol_apply, ← mulVec_mulVec]
      split_ifs
      exacts [b _ _ (hM · i) ht, b _ _ (hM · i) (hM · k)]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Fintype.card_fin,
    AbsoluteValue.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, nsmul_eq_mul] at a
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (a.trans_eq (by push_cast; rfl))
theorem forall_sumCombine_iff {α : Type} {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {x : Fin n → α} {x' : Fin n' → α} (P : α → Prop) :
    (∀ i, P (hJT e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  ⟨fun h => ⟨fun i => by simpa [hJT] using h (e (.inl i)), fun i => by simpa [hJT] using h (e (.inr i))⟩, fun h i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    exacts [by simpa [hJT] using h.1 i, by simpa [hJT] using h.2 i]⟩
theorem taggedRows_apply_eq_sum {g n : ℕ} (b : Fin n → MatrixFamily g ℤ) (a : Vec2 n ℤ) (p q) : taggedConsistencyRows ℤ b a p q = ∑ i, a i * b i p q := by
  rw [latticeMap_apply, Matrix.sum_apply]; rfl
theorem abs_coeff_le_of_size_bound {g R : ℕ} {B : MixedDatum g} {b : Fin B.IsDirectSumDecomposition.n → MatrixFamily g ℤ} (s : ShimuraComponentBounds.IsBoundedContext B R) (ρ : B.ρ = taggedConsistencyRows ℚ b) (i p q) : |b i p q| ≤ R := by
  have := s.2.2.2 i p q
  rw [ρ, basisCombination_single] at this
  exact abs_int_le_of_height_bound this

variable {g : ℕ} {B B' : MixedDatum g} {B₂ : MixedDatum (g + g)} {E₂ : Datum2} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.IsDirectSumDecomposition.n → MatrixFamily g ℤ} {b' : Fin B'.IsDirectSumDecomposition.n → MatrixFamily g ℤ} {b₂ : Fin B₂.IsDirectSumDecomposition.n → MatrixFamily (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : RationalPeriodMap e e₂ b b' b₂ Λ)
include h
theorem RationalPeriodMap.abs_entry_le_tower_bound {R : ℕ} (hContainsSL2 : PureShimuraBounds2.ScaleAtLeast65536 R) (hg : g ≤ R) (n1 : B.IsDirectSumDecomposition.n ≤ R) (neg_one_zpow_mul_self3 : B'.IsDirectSumDecomposition.n ≤ R) (hSubLe7 : B₂.IsDirectSumDecomposition.n ≤ R) (s1 : ∀ i p q, |b i p q| ≤ R)
    (s2 : ∀ i p q, |b' i p q| ≤ R) (mulVec_eq_zero_of_det_ne_zero : ∀ i p q, |b₂ i p q| ≤ R) (i k) : |Λ i k| ≤ PureShimuraBounds2.A 9 R := by
  obtain ⟨a, d, a', d', w⟩ := jet_block_map_eq_top (e₂ := e₂) (Pi.single k (1 : ℤ))
  have o : ∀ j, |(Pi.single k 1 : Vec2 E₂.n ℤ) j| ≤ (1 : ℕ) := fun j => by rw [Pi.single_apply]; split_ifs <;> simp
  obtain ⟨s, u, v⟩ := h.ex ℤ a d a' d'
  rw [← w] at u
  rw [w, forall_sumCombine_iff (|·| ≤ ((1 : ℕ) : ℤ)), forall_sumCombine_iff (|·| ≤ ((1 : ℕ) : ℤ)), forall_sumCombine_iff (|·| ≤ ((1 : ℕ) : ℤ))] at o
  have : R ≤ R := le_rfl
  have r1 : ((1 : ℕ) : ℤ) ≤ PureShimuraBounds2.A 9 R := Int.ofNat_le.2 (PureShimuraBounds2.Setup6.constantLift hContainsSL2 (by decide))
  have m (t : Vec2 B₂.IsDirectSumDecomposition.n ℤ) (p : SymplecticIndex (g + g) × SymplecticIndex (g + g)) : (of (fun (p : SymplecticIndex (g + g) × SymplecticIndex (g + g)) j => b₂ j p.1 p.2) *ᵥ t) p =
      taggedConsistencyRows ℤ b₂ t p.1 p.2 := (Finset.sum_congr rfl fun j _ => mul_comm (b₂ j p.1 p.2) (t j)).trans (taggedRows_apply_eq_sum b₂ t p.1 p.2).symm
  rw [show Λ i k = hJT B₂.e s (hJT e d d') i by rw [← u]; simp]
  refine (forall_sumCombine_iff (|·| ≤ (PureShimuraBounds2.A 9 R : ℤ))).2 ⟨fun j => (abs_coord_le_of_injective_matrix (X := R * (1 * R))
    (M := of fun (p : SymplecticIndex (g + g) × SymplecticIndex (g + g)) j => b₂ j p.1 p.2) (fun t z => h.m₂.inj ((Matrix.ext fun p q =>
      (m t (p, q)).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => (mulVec_eq_zero_of_det_ne_zero ..).trans (Int.ofNat_le.2 ?_))
      (fun p => ?_) j).trans (Int.ofNat_le.2 ?_),
    (forall_sumCombine_iff (|·| ≤ (PureShimuraBounds2.A 9 R : ℤ))).2 ⟨fun j => (o.1.2 j).trans r1, fun j => (o.2.2 j).trans r1⟩⟩ i
  · rw [one_mul]; exact Nat.le_mul_self R
  · rw [m, v, blockDiag_apply, reindex_apply, submatrix_apply]
    rcases (MixedShimura2.e3 g g).symm p.1 with x | x <;> rcases (MixedShimura2.e3 g g).symm p.2 with y | y
    · exact (congrArg abs (taggedRows_apply_eq_sum b a x y)).trans_le ((HeightBoundedSubspaces.rowSchedule o.1.1 (s1 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ n1)))
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · exact (congrArg abs (taggedRows_apply_eq_sum b' a' x y)).trans_le ((HeightBoundedSubspaces.rowSchedule o.2.1 (s2 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ neg_one_zpow_mul_self3)))
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hContainsSL2 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hContainsSL2 | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL2 | apply PureShimuraBounds2.Setup6.scale2 hContainsSL2 | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL2
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem RationalPeriodMap.exists_denominator_pow_bound (l : MixedShimura2.auxiliaryForms) (G : MixedShimura2.GeometricAndArithmeticHypotheses) (x : LieAndAnalyticInputs) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) {R₀ R : ℕ} (hContainsSL2 : PureShimuraBounds2.ScaleAtLeast65536 R) (sz : PureShimuraBounds2.Setup6.SizeAtMost2 B₂.E R) (n₂ : E₂.n ≤ R)
    (hA : ∀ i k, |Λ i k| ≤ R) (re : PureShimuraBounds2.fundamentalDomainReach E₂ R₀) (smul_of_isIntegral : PureShimuraBounds2.projectionEntryBound E₂ R₀ R) : ∃ c ≤ PureShimuraBounds2.A 36 R, ∀ U N y, E₂.TorsionMatrixCompatibility U y → E₂.PrimePowerOrbitLocalSpec U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.PrimePowerOrbitLocalSpec (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, _, ha⟩ := scaleChain B₂.E R hContainsSL2 sz
  obtain ⟨k, hkBound, hk⟩ := PureShimuraBounds2.Setup6.exists_eval_shifted_power_bound ((C E₂.n * (C R * (C R * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk hkBound
  have : R ≤ R := le_rfl
  refine ⟨k, hkBound.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hContainsSL2 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hContainsSL2 | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL2 | apply PureShimuraBounds2.Setup6.scale2 hContainsSL2 | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL2), fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, q⟩ := re y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 t o).1
  obtain ⟨v, hVSpec⟩ := ((x.overflow_le_bucket_capacity E₂ _ _ o').2.1 N).1 (PrimeFiltrationFamily.projection_level_map_aut t d)
  have s : SpannedByBounded (U.map (castMap2 γ).mulVecLin) (R * N ^ 2) := EffectiveHeightBounds4.le_of_basis_mem hVSpec o' fun i => Submodule.subset_span ⟨(hVSpec.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast smul_of_isIntegral _ _ N v q o' hVSpec j i⟩
  obtain ⟨N', nb, hNBound⟩ := (ha _ (E₂.n * (R * (R * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (HeightBoundedSubspaces.indicator2 s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (PrimeFiltrationFamily.int_cast_mulVec_rat _ _).symm, fun i => HeightBoundedSubspaces.rowSchedule (hA i) v⟩))).1 _
    (h.hIdentity5.left_combined_of_linear_input (fun w => by rw [ratCast_intMatrix_eq, h.monoElt]) (h.mulVec_mem_of_mem_product l o'.1) o')
  obtain ⟨η, i, j⟩ := h.isAut_unipotent_real G.f.hCoefficientNorm G.f.hLTwo x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert PrimeFiltrationFamily.projection_level_map_aut i hNBound using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (castMap2 γ⁻¹), show castMap2 γ⁻¹ * castMap2 γ = 1 from (cast_integral_matrix_inv_products γ).2, one_mulVec]
omit h

theorem secondaryBranch_of_iterate_six (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) {F : ℕ → ℕ} (inducedMap : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (re : PureShimuraBounds2.AdaptedPolynomialBasis F) : ShimuraComponentBounds.DiagonalJoinBound F^[6] := by
  intro g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd
  obtain ⟨b, ρ, m⟩ := exists_basis_of_siegelModel B.sum_single_mul_eq
  obtain ⟨b', ρ', m'⟩ := exists_basis_of_siegelModel B'.sum_single_mul_eq
  obtain ⟨b₂, ρ₂, m₂⟩ := exists_basis_of_siegelModel B₂.sum_single_mul_eq
  obtain ⟨Λ, h⟩ := exists_product_lattice_map p p₂ m m' m₂
  have u (R) := (ShimuraComponentBounds.lt_growth_self inducedMap R).le
  have hUTwice := (u R).trans (u _)
  have hWellBounded : PureShimuraBounds2.isBoundedDatum E₂ (F R) := ⟨sd.1.trans (u R), ⟨sd.2.1.1.trans (u R), fun i j k => (sd.2.1.2 i j k).trans (Int.ofNat_le.2 (u R))⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := sd.2.2 j; ⟨P, a, b.trans (u R), fun i => (c i).trans (Int.ofNat_le.2 (u R)), d⟩⟩
  obtain ⟨c, hcBound, hc⟩ := h.exists_denominator_pow_bound a.l a.G x scaleChain (R := F (F R)) (sd.1.trans hUTwice) ⟨s₂.2.2.1.2.1.1.trans hUTwice, fun i k m =>
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s₂.2.2.1.2.1.2 i k m))).trans hUTwice⟩ (sd.2.1.1.trans hUTwice)
    (fun i k => (h.abs_entry_le_tower_bound sd.1 hg s.2.1.2.1.1 s'.2.1.2.1.1 s₂.2.1.2.1.1 (abs_coeff_le_of_size_bound s ρ) (abs_coeff_le_of_size_bound s' ρ') (abs_coeff_le_of_size_bound s₂ ρ₂) i k).trans
      (Int.ofNat_le.2 ((inducedMap.le R).trans (u _)))) (re E₂ R sd).1 (re E₂ _ hWellBounded).2.1
  refine fun G => ⟨_, fun N y o d => (hc G N y o d).imp fun _ q => ⟨q.1.trans (Nat.pow_le_pow_right (by omega)
    (hcBound.trans (ShimuraComponentBounds.ackIterate_le_iterate inducedMap 4 _))), q.2⟩, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, hPairMem⟩ := (siegelBlockSum_mem_mixed_iff _ _).1 u.1
  refine and_congr ((paired_point_mem_domain B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (paired_point_mem_domain B m1) (paired_point_mem_domain B' hPairMem))).symm))
    (and_congr h.hIdentity5.sub2 ?_)
  rw [h.flipFirstBlock a.l m1 hPairMem, ← ratCast_intMatrix_eq]
  exact h.hIdentity5.mem_hom_iff_intertwines
theorem secondaryBranch_mono {F G : ℕ → ℕ} (h : ShimuraComponentBounds.DiagonalJoinBound F) (l : ∀ R, F R ≤ G R) : ShimuraComponentBounds.DiagonalJoinBound G := fun g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U =>
  (h g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U).imp fun _ q => ⟨fun N y o d => (q.1 N y o d).imp fun _ q =>
    ⟨q.1.trans (Nat.pow_le_pow_right (by omega) (l R)), q.2⟩, q.2⟩
theorem secondaryBranch_holds (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) : ShimuraComponentBounds.principalModelReductionFromInputs := fun _ _ p =>
  secondaryBranch_mono (secondaryBranch_of_iterate_six a x scaleChain p.inducedMap.toMonotoneWithAckermannLowerBound p.red) (ShimuraComponentBounds.iterate_mono_count p.inducedMap.toMonotoneWithAckermannLowerBound (by norm_num))
end MixedShimura3.T
