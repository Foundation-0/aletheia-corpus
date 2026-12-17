/- Reading edition
Shows that rational matrices with controlled denominators are closed under products,
scaling and symplectic inverses, that low-fixing symplectic matrices form a monoid, and
relates Galois-conjugate points by integral low-fixing elements.
-/

import P.MixedShimura.S.SymplecticRestrictionAndBlockSubalgebras
import P.Siegel.M.MatrixCongruenceAndThetaOrbitLemmas
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n p : Type}
theorem Lower2.mul [Fintype n] {D D' : ℕ} {α : Matrix m n ℚ} {β : Matrix n p ℚ} (h : Lower2 D α) (h' : Lower2 D' β) :
    Lower2 (D * D') (α * β) := by
  obtain ⟨a, A, e⟩ := h
  obtain ⟨b, B, e'⟩ := h'
  refine ⟨Nat.mul_pos a b, A * B, (Matrix.map_mul (f := Int.castRingHom ℚ)).trans ?_⟩
  erw [e, e']
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul]
theorem Lower2.int (A : Matrix m n ℤ) : Lower2 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨one_pos, A, by simp⟩
theorem Lower2.up {D D' : ℕ} {α : Matrix m n ℚ} (h : Lower2 D α) (h' : 0 < D') : Lower2 (D * D') α := by
  obtain ⟨a, A, e⟩ := h
  refine ⟨Nat.mul_pos a h', (D' : ℤ) • A, ?_⟩
  rw [mul_comm, Nat.cast_mul, ← smul_smul, ← e]
  ext; simp
end
theorem Lower2.inv2 {D : ℕ} {α : MatrixFamily g ℚ} (s : α ∈ symplecticGroup (Fin g) ℚ) (h : Lower2 D α) : Lower2 D α⁻¹ := by
  obtain ⟨a, A, e⟩ := h
  have j : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [intToRat, J, one_apply]
  refine ⟨a, -J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ, ?_⟩
  change intToRat _ = _
  rw [CongruenceAndGaloisLifting.rat_matrix_mul, CongruenceAndGaloisLifting.rat_matrix_mul, CongruenceAndGaloisLifting.rat_matrix_neg, j, SymplecticGroup.inv_eq_symplectic_inv _ s, intToRat, transpose_map, e]
  simp
theorem Lower2.of_shared_interval {D : ℕ} {α β : MatrixFamily g ℚ} {u u' u'' : ℕ → MatrixFamily g ℤ} (h : Lower2 D α) (l : IsRationallyIntertwined u u'' α β)
    (i : ∀ N, 0 < N → CongruentMod N (u' N * u N) 1) : Lower2 D β := by
  obtain ⟨a, A₁, e⟩ := h
  obtain ⟨D₀, A, B, d, eA, eB, c⟩ := l
  have d' : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.ne'
  have x : D • A = D₀ • A₁ := Matrix.ext fun i j => Int.cast_injective (α := ℚ) (by
    have p := congrFun (congrFun e i) j
    have q := congrFun (congrFun eA i) j
    simp only [intToRat, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul] at p q ⊢
    push_cast
    rw [p, q]; ring)
  have y : CongruentMod D₀ (D • B) 0 := by
    have c1 := CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 (c D₀ d)
    have hIndexSpec := CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 (i D₀ d)
    have z : CongruentMod D₀ (D₀ • A₁) 0 := fun i j => ⟨A₁ i j, by rw [sub_zero, Matrix.smul_apply, nsmul_eq_mul]⟩
    rw [← x, CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul] at z
    rw [map_mul, map_one, mul_eq_one_comm] at hIndexSpec
    simp only [map_mul, map_nsmul, map_zero, CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul] at c1 z ⊢
    rw [← mul_one (D • _), ← hIndexSpec, ← mul_assoc, smul_mul_assoc, ← c1, ← mul_smul_comm, z, mul_zero, zero_mul]
  choose C hC using y
  refine ⟨a, of C, Matrix.ext fun i j => mul_left_cancel₀ d' ?_⟩
  have p := congrArg (Int.cast : ℤ → ℚ) (hC i j)
  have q := congrFun (congrFun eB i) j
  rw [sub_zero, Matrix.smul_apply] at p
  simp only [intToRat, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, of_apply] at p q ⊢
  push_cast at p
  rw [← p, q]; ring
theorem matrix_condition_mul {α β : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) (h' : IsLowFixingSymplectic β) : IsLowFixingSymplectic (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩
theorem lowFixing_one : IsLowFixingSymplectic (1 : MatrixFamily (g + r) ℚ) := ⟨one_mem _, fun _ => one_mulVec _⟩
theorem arithmetic_action_inv_apply2 (E : Ext) {α : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : rationalSymplecticAction α⁻¹ (rationalSymplecticAction α T) = T := by
  rw [← ((E.zero_add_shift_eq_mixed_add_zero.2.2.2.1 g r T hT).2.2.2 α h).2.2 _ (E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.1 g r α h).1,
    nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), ((E.fr.hL2 _).2.2.1 T).1]
theorem isBoundedSplitData_mono {Y Y' : ℕ} {𝔨 : Lie g} {B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} {L : Sub r} (t : isBoundedSplitData Y 𝔨 B L) (h : Y ≤ Y') :
    isBoundedSplitData Y' 𝔨 B L := ⟨t.1, generator_bound_mono t.2.1 h, generator_bound_mono t.2.2.1 h, generator_bound_mono t.2.2.2 h⟩
theorem co_ne_zero2 {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hFamily30 : ThetaFamilyStructure g r M 𝒯) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    co M T ≠ 0 := fun e => ((hFamily30.off T hT).2 none).elim fun c h => h (congrFun e _)
theorem exists_lowFixing_relating_conjugates (E : Ext) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hFamily30 : ThetaFamilyStructure g r M 𝒯) {σ : ℂ ≃+* ℂ} {T U V : CoordinateFamily (g + r)}
    (a : F.GaloisRelated (siegelBlockMatrices g r) (co M) σ T U) (b : F.GaloisRelated (siegelBlockMatrices g r) (co M) σ T V) :
    ∃ γ, IsLowFixingSymplectic γ ∧ Lower2 1 γ ∧ V = rationalSymplecticAction γ U := by
  obtain ⟨γ, h, e⟩ := hFamily30.sep U a.2.1 V b.2.1 (proportional_of_coordinate_ratios_eq ((ratios_eq_of_proportional b.2.2).trans (ratios_eq_of_proportional a.2.2).symm))
  exact ⟨intToRat γ.1, ((E.zero_add_shift_eq_mixed_add_zero.2.1 g r).2.2.1 γ ((hFamily30.mem γ).1 h).1).1, Lower2.int _, e.trans ((E.fr.hL2 _).1 _ _)⟩

theorem effective_product_reduction_proof : EffectiveProductReduction := by
  intro E g2 h0 hQ hL hD hN hH hP hB g
  obtain ⟨-, -, -, good, hFamily30, gc⟩ := E.b
  refine frobenius_data_mono (eventually_divisible_and (hH g) (eventually_divisible_forall_lt _ (g + 1) fun a _ => eventually_divisible_and (hP a) (good a))) fun M M0 ⟨hH, lv⟩ r => ?_
  obtain ⟨cN, hN⟩ := hN g r
  obtain ⟨cH, hH⟩ := hH r
  choose! sExp hP using fun a ha => (lv a ha).1 (g - a) r
  choose lExp hL using fun a => hL a r
  choose qExp hQ using fun a => hQ a r
  obtain ⟨c1, h1⟩ := exists_uniform_bound_le (fun a => sExp a + lExp a + qExp a + cH + Fintype.card (PreservesUpper a r M) ^ 2) g
  have hPowCN := (pairConsistencyIndicator.id2.add pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero).pow cN
  have hPowCOne := (hPowCN.add pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero).pow c1
  obtain ⟨c, hc⟩ := (((pairConsistencyIndicator.const c1).mul (hPowCOne.mul (hPowCOne.add pairConsistencyIndicator.one2))).add (hPowCOne.mul hPowCOne)).add
    ((((hPowCN.mul hPowCOne).add ((hPowCOne.add hPowCN).add (((pairConsistencyIndicator.one2.add pairConsistencyIndicator.id2).add pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero).pow c1))).add pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero).pow c1)
  refine ⟨c, fun X T k _ y hy hT hRelativeDimensionGain => ?_⟩
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, hAlphaAux, eα, t, ad, hv, ins⟩ := hN X T hT.1 hRelativeDimensionGain
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, hSumLevel⟩ := (lv (g₀ + g₁) (by omega)).2
  obtain ⟨_, _, hLeftLevel⟩ := (lv g₀ (by omega)).2
  obtain ⟨_, _, hRightLevel⟩ := (lv g₁ (by omega)).2
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change rationalSymplecticAction α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, hSSpec, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad hv
  have := p₂.2.1
  have := binaryEquiv k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl hAlphaAux (by omega)
  have hUpperBound := up X Y (sExp g₁) le_rfl le_rfl (by omega)
  have hX := (hc X hy).2
  beta_reduce at hX
  have hNestedPowNonneg : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 hUpperBound hNestedPowNonneg hX1
  refine ⟨g₀, by omega, T₀ + idempotent_combination_mul g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' hTPrime 𝔲 Z hu z hz hZSpec nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ sExp g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have hYResult := ht_nonneg y
    have a := ((h0.1 _ _).2.2.2 k y (co_ne_zero2 (hFamily30 _ r M _ _ hSumLevel) hT.1) hT.2.2).1
    have a₁ : projectiveHeight (co M (diagonalPullProduct T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : projectiveHeight (co M (T₀ + idempotent_combination_mul g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (PreservesUpper g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (co_ne_zero2 (hFamily30 _ r M _ _ hLeftLevel) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (PreservesUpper g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have hNBAux := pair_bound_nonneg nb
  obtain ⟨n₁, s1, s2, hShiftSpec, -⟩ := shift E m₁ hSSpec.neg
  have hSCompat := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S hSSpec
  have hShiftAdmissible : MixedShimura2.IsAdmissibleExtension (mk true 𝔨 B L) (T₁ + idempotent_combination_mul g₁ (-S)) := ((E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ hv, by rwa [hShiftSpec, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, hUSpec⟩ := gc _ r M M0 hSumLevel.is_galois_of_algebraic_alg_closed σ (fixes_root_of_fixes_level_root M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, hUZeroSpec⟩ := gc _ r M M0 hLeftLevel.is_galois_of_algebraic_alg_closed σ (fixes_root_of_fixes_level_root M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 hRightLevel.is_galois_of_algebraic_alg_closed σ (fixes_root_of_fixes_level_root M0 z) _ n₁
  obtain ⟨γ, hGammaMem, hGammaSpec, rfl⟩ := exists_lowFixing_relating_conjugates E (hFamily30 _ r M _ _ hSumLevel) hUSpec hz
  obtain ⟨γ₀, hGammaZeroMem, hGammaZeroSpec, e₀⟩ := exists_lowFixing_relating_conjugates E (hFamily30 _ r M _ _ hLeftLevel) hZSpec hUZeroSpec
  have hQAtLeft := hQ g₀ γ₀ 1 1 _ Z _ _ hGammaZeroMem lowFixing_one hGammaZeroSpec (CongruenceAndGaloisLifting.rat_matrix_one ▸ Lower2.int 1) (symmetric_subspace_sup hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at hQAtLeft
  obtain ⟨uTwo, mk₂, -⟩ := ((E.is_galois_of_algebraic_alg_closed.2.1 _ _).1 σ _ _ _ (((E.is_galois_of_algebraic_alg_closed.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (degree4 r)
  change GaloisThetaTransport2 σ (diagonalPullProduct _ _) (diagonalPullProduct _ _) _ at mk₂
  rw [hSCompat, ← eα] at mk₂
  obtain ⟨β, pβ, hBetaAux, eβ⟩ := g2 _ r σ T U _ u uTwo α pα mk mk₂
  obtain ⟨u', -, hUPrimeSpec⟩ := ((E.is_galois_of_algebraic_alg_closed.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, kPrime, B', hBasis, hDegree, hSupport, t', hLiftSpec⟩ := hL g₁ σ _ _ _ Y 𝔨 B L mk₁ t hShiftAdmissible
  obtain ⟨β₂, hBetaTwoMem, hBetaTwoDegree, hBetaTwoSpec⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ hBasis hDegree
  have hBSpec := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ lExp g₁ + Y) _ 𝔨 B kPrime B' L 𝔲 (isBoundedSplitData_mono t (Nat.le_add_left _ _))
    (isBoundedSplitData_mono t' (Nat.le_add_right _ _)) hShiftAdmissible hLiftSpec hu (hSCompat.symm ▸ ins) hQAtLeft
  rw [hSCompat, ← eα, ← hBetaTwoSpec, eβ, ← ((E.zero_add_shift_eq_mixed_add_zero.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ hBetaTwoMem] at hBSpec
  have hBetaProdMem := matrix_condition_mul hBetaTwoMem pβ
  have hInverseAux := (E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.1 _ r _ hBetaProdMem).1
  have hQAtProduct := hQ _ (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (matrix_condition_mul hGammaMem hInverseAux) (E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using hGammaSpec.mul ((hBetaTwoDegree.mul (dα.of_shared_interval hBetaAux hUPrimeSpec)).inv2 hBetaProdMem.1)) ((dα.inv2 pα.1).up hDegree.1) hu hBSpec
  rw [arithmetic_action_inv_apply2 E pα hT.1, ((E.zero_add_shift_eq_mixed_add_zero.2.2.2.1 _ r _ ((E.zero_add_shift_eq_mixed_add_zero.2.2.2.1 _ r U mk.tgt).2.2.2 _ hBetaProdMem).1).2.2.2 _ hInverseAux).2.2 _ hGammaMem,
    arithmetic_action_inv_apply2 E hBetaProdMem mk.tgt] at hQAtProduct
  refine bound_mono2 hQAtProduct (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (lExp g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 hAlphaAux).trans v2
    have hDOneRealBound : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast hSupport) v1
    have hZPowBound : (1 + Z + 2) ^ qExp g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end MixedShimura2.PointedDifferentialAlgebra
