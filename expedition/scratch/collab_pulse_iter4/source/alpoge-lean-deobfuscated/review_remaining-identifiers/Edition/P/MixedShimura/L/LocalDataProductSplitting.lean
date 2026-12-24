/- Reading edition
Builds idempotent symplectic approximation data from a special-in-weight condition, shows
fixed rational spans stay fixed over ℝ, and splits a point into a product of two smaller
period matrices.
-/

import P.MixedShimura.R.RationalDenominatorBounds
import P.MixedShimura.S.ScaledPairSpanAndSplitGadgets
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast cast_mul5 cast_smul3 cast_sub2 cast_J lieOfPredicate commutator_mem scaledPairSpan HasBoundedIntegralEntries IsStrictHullCandidate Frame2 leftMulLinearMap rightMulLinearMap bounded_integral_entries_symplectic_form)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

structure SplitFrameConditions (N : ℕ) (ε : MatrixFamily g ℚ) (𝔨 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (T : CoordinateFamily (g + r)) : Prop where
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  hGen17 : IsSplitGadget 𝔨 B (scaledPairSpan B)
  s1 : SpannedByBounded 𝔨.toSubmodule N
  s2 : SpannedByBounded B N
  k1_2 : ∀ a ∈ 𝔨, ε * a = a
  k2 : ∀ b ∈ B, ε * b = b
  hMem89 : cast2 ℝ ε * hcLe2 (tau2 T) ∈ project2 𝔨
  hWitness : cast2 ℝ ε * lowerUnit T ∈ baseChangeSubmodule ℝ B
  cut_out_of_split_gadget : IsStrictHullCandidate ⊥ (mk false 𝔨 B (scaledPairSpan B)) T

theorem fixes_real_span_of_fixes_rational {m n : Type} [Fintype m] {U : Submodule ℚ (Matrix m n ℚ)} {ε : Matrix m m ℚ} (h : ∀ b ∈ U, ε * b = b) :
    ∀ Y ∈ baseChangeSubmodule ℝ U, cast2 ℝ ε * Y = Y := fun _ y => LinearMap.eqOn_span (f := leftMulLinearMap (cast2 ℝ ε)) (g := LinearMap.id) (by
  rintro _ ⟨b, hb, rfl⟩; exact (cast_mul5 ε b).symm.trans (congrArg (cast2 ℝ) (h b hb))) y
theorem exists_block (E : Ext) (F : Frame2) {N : ℕ} {T : CoordinateFamily (g + r)} (m : T ∈ siegelBlockMatrices g r) (h : Special2.CutOutInWeight2 N T) :
    ∃ β ε 𝔨 B, IsLowFixingSymplectic β ∧ Lower2 (2 * N * N) β ∧ Condition (N ^ 2) ε ∧ ε * ε = ε ∧ ε ≠ 0 ∧ SplitFrameConditions N ε 𝔨 B (rationalSymplecticAction β T) := by
  obtain ⟨e, 𝔨, B, v₀, hPos13, e1, e2, be, -, sk, s1, s2, k1_2, k2, hMem89, hWitness, hGeoBound, hTwoMulDist⟩ := h
  have hGen17 : IsSplitGadget 𝔨 B (scaledPairSpan B) := ⟨sk, fun S hS => Special2.G.symmetricSpan_isSymm S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (k1_2 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, hpSpec, hSpec⟩ := F.unipotent_lift_conj_and_siegel_action ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, hTSpec, hTBound⟩ := hSpec T m
  have hNNeZero : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hPos13.ne'
  have un : ∀ {κ : Type} (b : Matrix (SymplecticIndex g) κ ℚ), intToRat e * b = N • b → ((N : ℚ)⁻¹ • intToRat e) * b = b := fun b k => by
    rw [Matrix.smul_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hNNeZero]
  have hIdem4 : ((N : ℚ)⁻¹ • intToRat e) * ((N : ℚ)⁻¹ • intToRat e) = (N : ℚ)⁻¹ • intToRat e := by
    rw [Matrix.mul_smul, un (intToRat e) (by rw [← CongruenceAndGaloisLifting.rat_matrix_mul, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e)]
  have ad : ((N : ℚ)⁻¹ • intToRat e)ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ((N : ℚ)⁻¹ • intToRat e) := by
    have := congrArg intToRat e2
    rw [CongruenceAndGaloisLifting.rat_matrix_mul, CongruenceAndGaloisLifting.rat_matrix_mul, show intToRat (J (Fin g) ℤ) = J (Fin g) ℚ from map_J (Fin g) (Int.castRingHom ℚ)] at this
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this
  have scaleChain : Condition (N ^ 2) ((N : ℚ)⁻¹ • intToRat e) := ⟨N, e, hPos13, Nat.le_self_pow two_ne_zero N,
    Special2.G.int_matrix_bound_iff.1 (by exact_mod_cast be), (smul_inv_smul₀ hNNeZero _).symm⟩
  have hProdMem : cast2 ℝ ((N : ℚ)⁻¹ • intToRat e) * hcLe2 (tau2 T) ∈ project2 𝔨 := by
    rw [cast_smul3, smul_mul_assoc]; exact Submodule.smul_mem _ _ hMem89
  have v1 : cast2 ℝ ((N : ℚ)⁻¹ • intToRat e) * lowerUnit T - realMatrix ((N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ)) ∈ baseChangeSubmodule ℝ B := by
    convert Submodule.smul_mem _ (((N : ℚ)⁻¹ : ℚ) : ℝ) hWitness using 1
    rw [cast_smul3, smul_sub, Matrix.smul_mul]
    congr 1
    ext; simp [realMatrix]
  have hUnitA := fun a ha => un a (k1_2 a ha).1
  have hUnitB := fun a ha => un a (k2 a ha).1
  generalize (N : ℚ)⁻¹ • intToRat e = ε at hIdem4 ad scaleChain hProdMem v1 hUnitA hUnitB
  have u1 : ∀ Y ∈ project2 𝔨, cast2 ℝ ε * Y = Y := fixes_real_span_of_fixes_rational (U := 𝔨.toSubmodule) hUnitA
  have hFixesB : ∀ b ∈ baseChangeSubmodule ℝ B, cast2 ℝ ε * b = b := fixes_real_span_of_fixes_rational hUnitB
  have v2 : cast2 ℝ ε * lowerUnit (rationalSymplecticAction (jacobiBlockMatrix 1 ((N : ℚ)⁻¹ • v₀.map Int.cast) 0)⁻¹ T) ∈ baseChangeSubmodule ℝ B := by
    rwa [← hFixesB _ v1, Matrix.mul_sub, ← Matrix.mul_assoc, ← cast_mul5, hIdem4, ← Matrix.mul_sub, ← hTBound] at v1
  refine ⟨_, ε, 𝔨, B, (F.auxInput6 g r _ p).1, (denom_unipotent_lift (denom_one hPos13) (by simpa using (Lower2.int v₀).inv_nat_smul hPos13) (denom_zero2 hPos13)).inv2 p.1,
    scaleChain, hIdem4, fun z => ?_, ad, hGen17, s1, s2, hUnitA, hUnitB, hTSpec.symm ▸ hProdMem, v2, F.cut_out_of_split_gadget E.fr.existsSubspace E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.2 t1
      (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) hGen17 (ε := cast2 ℝ ε) (by
        have := congrArg (cast2 ℝ) ad
        rwa [cast_mul5, cast_mul5, cast_J] at this) u1 hFixesB (fun b hb => ?_) (hTSpec.symm ▸ hProdMem) v2 (hTSpec ▸ hGeoBound) (hTSpec ▸ hTwoMulDist)⟩
  · obtain ⟨τ', x, y⟩ := hTwoMulDist
    have := u1 _ x.2
    rw [z, Special2.G.cast_zero7, zero_mul] at this
    exact y ((F.l1 g).2.1 x.1 m.2 (sub_eq_zero.1 this.symm))
  · rw [(F.auxInput6 g r _ p).2.2.1 _ _ t1, t2, hpSpec _ _ _ Special2.G.infinitesimal_symplectic_zero]
    have := add_mem (k2 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : MixedShimura2.modular_uniform_below_budget g _ ≤ specialHull (symmetricSpan r) T)
      (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
        ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
    rw [F.blockMatrix_add_smul] at this
    generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
    simpa [show scaledBoxBudget b₀ 0 = 0 by simp [scaledBoxBudget]] using this

theorem row_span_bound_map {m n m' n' : Type} (φ : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ) {U : Submodule ℚ (Matrix m n ℚ)}
    {V : Submodule ℚ (Matrix m' n' ℚ)} {N K : ℕ} (h : SpannedByBounded U N) (e : ∀ x, x ∈ V ↔ ∃ a ∈ U, φ a = x) {t : ℚ} (t0 : t ≠ 0)
    (b : ∀ a, HasBoundedIntegralEntries N a → HasBoundedIntegralEntries K (t • φ a)) : SpannedByBounded V K := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := (e x).1 hx
  refine map_mem_of_mem_span2 φ (fun y z => (Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span ?_)) (h ha)
  exact ⟨V.smul_mem t ((e _).2 ⟨y, z.1, rfl⟩), b y z.2⟩
theorem commute_of_adjoint_infinitesimally_symplectic {R : Type} [CommRing R] {ε Y : MatrixFamily g R} (e : εᵀ * J (Fin g) R = J (Fin g) R * ε) (a : IsInfinitesimallySymplectic Y)
    (b : IsInfinitesimallySymplectic (ε * Y)) : Y * ε = ε * Y := by
  unfold IsInfinitesimallySymplectic at a b
  rw [transpose_mul] at b
  linear_combination (norm := noncomm_ring) J_squared (Fin g) R * (Y * ε - ε * Y) - J (Fin g) R * a * ε
    + J (Fin g) R * b - J (Fin g) R * Yᵀ * e

theorem exists_product_split_of_local_data (E : Ext) (F : Frame2) (hD : ProductDecompositionCriterion) {N P D : ℕ} {ε α : MatrixFamily (g₀ + g₁) ℚ} {𝔨 B} {T : CoordinateFamily ((g₀ + g₁) + r)}
    (C : SplitFrameConditions N ε 𝔨 B T) (s : α ∈ symplecticGroup (Fin (g₀ + g₁)) ℚ) (e : α * ε = up (Fin.natAdd g₀) 1 * α) (D_one_pos : 0 < D)
    (hα : HasBoundedIntegralEntries (P ^ 1) ((D : ℚ) • α)) (BinaryPolynomial2 : 2 ≤ P) (hn : Fintype.card (SymplecticIndex (g₀ + g₁)) ≤ P) (hN : N ≤ P ^ 1) :
    ∃ T₀ ∈ siegelBlockMatrices g₀ r, ∃ T₁ ∈ siegelBlockMatrices g₁ r, ∃ lieSub B₁, rationalSymplecticAction (jacobiBlockMatrix α 0 0) T = diagonalPullProduct T₀ T₁ ∧ isBoundedSplitData (P ^ 9) lieSub B₁ (scaledPairSpan B) ∧
      Siegel2.IsAdmissibleExtension lieSub (tau2 T₁) ∧ lowerUnit T₁ ∈ baseChangeSubmodule ℝ B₁ ∧ hasRightOrbitInclusion lieSub B₁ (scaledPairSpan B) (diagonalPullProduct T₀ T₁) := by
  have hh := Fin.natAdd_injective g₁ g₀
  have m := C.cut_out_of_split_gadget.1.1
  have d := SymplecticGroup.symplectic_det s
  have u : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := Nat.pow_le_pow_right (by omega)
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D_one_pos.ne'
  have ii : HasBoundedIntegralEntries (P ^ 0) (coordinateInclusionMatrix ℚ (@Fin.natAdd g₁ g₀)) := ⟨coordinateInclusionMatrix ℤ _, fun x y => by
    simp only [coordinateInclusionMatrix, submatrix_apply, one_apply]; split_ifs <;> simp, incl_map (Int.castRingHom ℚ) _⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Matrix (SymplecticIndex g₁) (SymplecticIndex (g₀ + g₁)) ℚ, (coordinateInclusionMatrix ℚ (@Fin.natAdd g₁ g₀))ᵀ * α = ψ := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (SymplecticIndex (g₀ + g₁)) (SymplecticIndex g₁) ℚ, α⁻¹ * coordinateInclusionMatrix ℚ (@Fin.natAdd g₁ g₀) = ψ' := ⟨_, rfl⟩
  have hMulPSq : HasBoundedIntegralEntries (P ^ 2) ((D : ℚ) • ψ) := by rw [← hψ, ← Matrix.mul_smul]; exact ii.translateWitt.mul hn hα
  have hMulPFour : HasBoundedIntegralEntries (P ^ 4) ((D : ℚ) • ψ') := by
    have := ((bounded_integral_entries_symplectic_form.neg2.mul hn hα.translateWitt).mul hn bounded_integral_entries_symplectic_form).mul hn ii
    rwa [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← SymplecticGroup.inv_eq_symplectic_inv _ s,
      hψ'] at this
  have hShiftMul : coordinateInclusionMatrix ℚ (@Fin.natAdd g₁ g₀) * ψ = α * ε := by rw [e, ← hψ, up, Matrix.mul_one, Matrix.mul_assoc]
  have p1 : ψ' * ψ = ε := by rw [← hψ', Matrix.mul_assoc, hShiftMul, nonsing_inv_mul_cancel_left _ _ d]
  have p2 : ψ * ε = ψ := by
    nth_rewrite 1 [← hψ]
    rw [Matrix.mul_assoc, ← hShiftMul, ← Matrix.mul_assoc, inclT_mul_incl hh, Matrix.one_mul]
  have hMulShiftT : ψ' * (coordinateInclusionMatrix ℚ (@Fin.natAdd g₁ g₀))ᵀ = ε * α⁻¹ := by
    rw [← p1, ← hψ, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ d, Matrix.mul_one]
  have hTransposeJ : ψᵀ * J (Fin g₁) ℚ = J (Fin (g₀ + g₁)) ℚ * ψ' := by
    rw [← hψ, ← hψ', transpose_mul, transpose_transpose, Matrix.mul_assoc, ← J_mul_incl, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    nth_rewrite 2 [← SymplecticGroup.mem_iff'.1 s]
    rw [mul_nonsing_inv_cancel_right _ _ d]
  have hJTranspose : J (Fin g₁) ℚ * ψ = ψ'ᵀ * J (Fin (g₀ + g₁)) ℚ := by simpa [J_transpose] using congrArg transpose hTransposeJ
  have hFixesK : ∀ a ∈ 𝔨, a * ε = a := fun a h =>
    (commute_of_adjoint_infinitesimally_symplectic C.adj (C.hGen17.1 a h) ((C.k1_2 a h).symm ▸ C.hGen17.1 a h)).trans (C.k1_2 a h)
  have mm : ∀ {κ : Type} (a : MatrixFamily (g₀ + g₁) ℚ) (x : Matrix (SymplecticIndex (g₀ + g₁)) κ ℚ), ε * x = x →
      ψ * a * ψ' * (ψ * x) = ψ * (a * x) := fun a x h => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1, h, Matrix.mul_assoc]
  obtain ⟨lieSub, hLieIff⟩ : ∃ lieSub : Lie g₁, ∀ x, x ∈ lieSub ↔ ∃ a ∈ 𝔨, ψ * a * ψ' = x :=
    ⟨lieOfPredicate _ ⟨0, zero_mem _, by simp⟩
      (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, by rw [Matrix.mul_add, Matrix.add_mul]⟩)
      (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔨.smul_mem c x, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩)
      (by
        rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
        refine ⟨_, commutator_mem x y, ?_⟩
        rw [← Matrix.mul_assoc _ (ψ * b), ← Matrix.mul_assoc _ (ψ * a), mm a b (C.k1_2 b y), mm b a (C.k1_2 a x),
          Matrix.mul_sub, Matrix.sub_mul]), fun _ => Iff.rfl⟩
  have hFormPreserved : ∀ b ∈ B, ∀ b' : MixedShimura2.IsPowerProductForm (g₀ + g₁) r ℚ, (ψ * b')ᵀ * J (Fin g₁) ℚ * (ψ * b) = b'ᵀ * J (Fin (g₀ + g₁)) ℚ * b :=
    fun b h b' => by
    rw [transpose_mul, Matrix.mul_assoc b'ᵀ, hTransposeJ, ← Matrix.mul_assoc b'ᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1,
      C.k2 b h]
  have hGen17 : IsSplitGadget lieSub (B.map (leftMulLinearMap ψ)) (scaledPairSpan B) := ⟨fun x h => by
      obtain ⟨a, y, rfl⟩ := (hLieIff x).1 h
      have := congrArg (ψ'ᵀ * · * ψ') (C.hGen17.1 a y)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
      rw [IsInfinitesimallySymplectic, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, hTransposeJ, ← Matrix.mul_assoc (J _ ℚ),
        ← Matrix.mul_assoc (J _ ℚ), hJTranspose]
      simpa only [Matrix.mul_assoc] using this, C.hGen17.2.1, fun x h _ ⟨b, y, z⟩ => by
      obtain ⟨a, w, rfl⟩ := (hLieIff x).1 h
      exact ⟨_, C.hGen17.2.2.1 a w b y, z ▸ (mm a b (C.k2 b y)).symm⟩, by
      rintro _ ⟨b, x, rfl⟩ _ ⟨b', y, rfl⟩
      exact Submodule.subset_span ⟨b, x, b', y, congrArg₂ _ (hFormPreserved b x b') (hFormPreserved b' y b)⟩⟩
  obtain ⟨a1, a2, a3, -⟩ := group_action_mem_and_coordinates E s (0 : MixedShimura2.IsPowerProductForm _ r ℚ) isSymm_zero m
  have hInvMul : cast2 ℝ α⁻¹ * cast2 ℝ α = 1 := by rw [← cast_mul5, nonsing_inv_mul _ d, Special2.G.cast_one6]
  have hTauConj : hcLe2 (tau2 (rationalSymplecticAction (jacobiBlockMatrix α 0 0) T)) = cast2 ℝ α * hcLe2 (tau2 T) * cast2 ℝ α⁻¹ := by
    rw [a2, (((F.routing_lower_bound _).2.2.2 α s).2 (tau2 T) m.2).2.1, ← inv_eq_left_inv hInvMul]; rfl
  have ir : cast2 ℝ (coordinateInclusionMatrix ℚ (@Fin.natAdd g₁ g₀)) = coordinateInclusionMatrix ℝ (@Fin.natAdd g₁ g₀) := incl_map (Rat.castHom ℝ) _
  have hShiftTMul : (coordinateInclusionMatrix ℝ (@Fin.natAdd g₁ g₀))ᵀ * cast2 ℝ α = cast2 ℝ ψ * cast2 ℝ ε := by rw [← cast_mul5, p2, ← hψ, cast_mul5, ← ir]; rfl
  obtain ⟨T₀, m₀, T₁, m₁, eT⟩ := (hD g₀ g₁ r).2 _ a1 (by
    have x : up (Fin.natAdd g₀) (1 : MatrixFamily g₁ ℝ) = cast2 ℝ α * cast2 ℝ ε * cast2 ℝ α⁻¹ := by
      rw [← cast_mul5, ← cast_mul5, e, mul_nonsing_inv_cancel_right _ _ d]
      exact ((map_up (Rat.castHom ℝ) 1).trans (congrArg _ Special2.G.cast_one6)).symm
    have y := commute_of_adjoint_infinitesimally_symplectic (ε := cast2 ℝ ε) (by
      have := congrArg (cast2 ℝ) C.adj
      rwa [cast_mul5, cast_mul5, cast_J] at this) ((F.l1 _).1 (tau2 T) m.2).2.1 (uniformHeightOrSubspace.G.isInfinitesimallySymplectic_of_mem_span2 E.fr.existsSubspace C.hGen17.1 C.hMem89)
    rw [hTauConj, x]
    linear_combination (norm := noncomm_ring) cast2 ℝ α * hcLe2 (tau2 T) * hInvMul * cast2 ℝ ε * cast2 ℝ α⁻¹ + cast2 ℝ α * y * cast2 ℝ α⁻¹
      - cast2 ℝ α * cast2 ℝ ε * hInvMul * hcLe2 (tau2 T) * cast2 ℝ α⁻¹)
  obtain ⟨-, c1, c2, -⟩ := (hD g₀ g₁ r).1 _ m₀ _ m₁
  replace c2 : lowerUnit (diagonalPullProduct T₀ T₁) = coordinateInclusionMatrix ℝ (@Fin.castAdd g₀ g₁) * lowerUnit T₀ + coordinateInclusionMatrix ℝ (@Fin.natAdd g₁ g₀) * lowerUnit T₁ := c2
  have hCommuteBlocks := inclT_mul_incl_disjoint (R := ℝ) fun (x : Fin g₁) (y : Fin g₀) => (cast_add_ne_nat_add y x).symm
  refine ⟨T₀, m₀, T₁, m₁, lieSub, _, eT, ⟨hGen17, row_span_bound_map (rightMulLinearMap ψ' ∘ₗ leftMulLinearMap ψ) C.s1 hLieIff (mul_ne_zero D1 D1) fun a h => ?_,
    row_span_bound_map (leftMulLinearMap ψ) C.s2 (fun _ => Iff.rfl) D1 fun a h => ?_, fun S h => map_mem_of_mem_span2 .id ?_ h⟩, ⟨m₁.2, hGen17.1, ?_⟩, ?_,
    fun X x => ⟨x.1, ?_⟩⟩
  · have := (hMulPSq.mul hn (h.up hN)).mul hn hMulPFour
    rwa [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
  · have := (hMulPSq.mul hn (h.up hN)).up (u (show _ ≤ 9 by omega))
    rwa [Matrix.smul_mul] at this
  · rintro _ ⟨b, x, b', y, rfl⟩
    change (alternatingPairing ℚ).flip b' b ∈ _
    refine map_mem_of_mem_span2 _ (fun b z => ?_) (C.s2 x)
    change alternatingPairing ℚ b b' ∈ _
    refine map_mem_of_mem_span2 _ (fun b' z' => Submodule.subset_span ?_) (C.s2 y)
    exact ⟨Submodule.subset_span ⟨b, z.1, b', z'.1, rfl⟩, ((HasBoundedIntegralEntries.up z.2 hN).scaledBoxBudget BinaryPolynomial2 hn (HasBoundedIntegralEntries.up z'.2 hN)).up (u (by omega))⟩
  · have := congrArg ((coordinateInclusionMatrix ℝ (@Fin.natAdd g₁ g₀))ᵀ * · * coordinateInclusionMatrix ℝ (@Fin.natAdd g₁ g₀)) (c1.symm.trans (eT ▸ hTauConj))
    beta_reduce at this
    rw [Matrix.mul_add, Matrix.add_mul, inclT_up_incl hh, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCommuteBlocks, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hShiftTMul, Matrix.mul_assoc, ← ir,
      ← cast_mul5 α⁻¹, hψ', Matrix.mul_assoc (cast2 ℝ ψ) (cast2 ℝ ε)] at this
    rw [this]
    exact span_induction_cast (U := 𝔨.toSubmodule) (rightMulLinearMap (cast2 ℝ ψ') ∘ₗ leftMulLinearMap (cast2 ℝ ψ)) (baseChangeSubmodule ℝ lieSub.toSubmodule) (fun a h => by
      have := rat_cast_mem_base_change (K := ℝ) (U := lieSub.toSubmodule) ((hLieIff _).2 ⟨a, h, rfl⟩)
      rwa [cast_mul5, cast_mul5] at this) _ C.hMem89
  · have := congrArg ((coordinateInclusionMatrix ℝ (@Fin.natAdd g₁ g₀))ᵀ * ·) (c2.symm.trans (eT ▸ a3))
    beta_reduce at this
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCommuteBlocks, inclT_mul_incl hh, Matrix.zero_mul, zero_add, Matrix.one_mul,
      show realMatrix (0 : MixedShimura2.IsPowerProductForm _ r ℚ) = 0 from Special2.G.cast_zero7, add_zero, ← Matrix.mul_assoc, show toR α = cast2 ℝ α from rfl, hShiftTMul,
      Matrix.mul_assoc] at this
    rw [this]
    exact span_induction_cast (leftMulLinearMap (cast2 ℝ ψ)) _ (fun a h => by
      have := rat_cast_mem_base_change (K := ℝ) (U := B.map (leftMulLinearMap ψ)) (A := ψ * a) ⟨a, h, rfl⟩
      rwa [cast_mul5] at this) _ C.hWitness
  · have p := group_condition_of_symplectic_and_symm E s (0 : MixedShimura2.IsPowerProductForm _ r ℚ) isSymm_zero
    obtain ⟨𝔫, c⟩ := Special2.G.exists_conj_lie (SymplecticGroup.symplectic_det p.1) (mk false 𝔨 B (scaledPairSpan B))
    have i := (F.strictHullCandidate_transport p c C.cut_out_of_split_gadget).2.1
    rw [eT] at i
    refine mem_complexification_of_le (sup_le le_rfl fun A h => ?_) (i ⟨x.1, mem_complexification_of_le (fun A h => ?_) x.2⟩).2
    · obtain ⟨S, y, rfl⟩ := (mem_central_lie_iff E).1 h
      rw [(Submodule.mem_bot ℚ).1 y, lie_block_zero4 E.zero_add_shift_eq_mixed_add_zero.1]
      exact zero_mem _
    · obtain ⟨_, y, rfl⟩ := (mem_liftLie_iff (ih_injective hh)).1 h
      obtain ⟨_, hFirstMem, _, ⟨v, y2, rfl⟩, S, hSMem, rfl⟩ := (mem_mk_false_iff E hGen17).1 y
      obtain ⟨a, haMem, rfl⟩ := (hLieIff _).1 hFirstMem
      have := (c _).1 ((mem_mk_false_iff E C.hGen17).2 ⟨a, haMem, v, y2, S, hSMem, rfl⟩)
      rw [conjugate_lie_block E s 0 isSymm_zero 0 (C.hGen17.1 a haMem)] at this
      change up _ (toSubmodule2 0 _ (ψ * v) S) ∈ _
      rw [up_ih_parabolicElement, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hShiftMul, Matrix.mul_assoc _ ψ', hMulShiftT,
        Matrix.mul_assoc α ε a, C.k1_2 a haMem, Matrix.mul_assoc α ε v, C.k2 v y2, ← Matrix.mul_assoc, Matrix.mul_assoc α a ε,
        hFixesK a haMem]
      simpa [scaledBoxBudget] using this

theorem product_decomposition_reduction_holds (extInput : WeaklySpecialLatticeStatement) (hRegular18 : ProductCompatibilityStatement) : ProductDecompositionReduction := by
  intro E hS _ hD _ g r
  have F : Frame2 := ⟨E.fr.hOneLeL4, E.fr.hL2, E.zero_add_shift_eq_mixed_add_zero.1, E.zero_add_shift_eq_mixed_add_zero.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.1, extInput, hRegular18⟩
  obtain ⟨cS, hS⟩ := hS g
  have hPairConsistent := (((pairConsistencyIndicator.const (Fintype.card (SymplecticIndex g))).add pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero).add (((pairConsistencyIndicator.id2.pow 2).add pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero).pow cS)).add pairConsistencyIndicator.id2
  obtain ⟨c, hc⟩ := (hPairConsistent.pow 9).add (((pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero.mul hPairConsistent).mul hPairConsistent).mul ((pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero.mul pairConsistencyIndicator.id2).mul pairConsistencyIndicator.id2))
  refine ⟨c, fun X T m ⟨γ, N, hγ, hN, hXEq⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, hBetaSpec, scaleChain, hIdem4, e0, C⟩ := exists_block E F (F.action_mem_and_complexStructure m hγ).1 hXEq
  obtain ⟨k, hKSpec, α, s, ⟨D, A, D_one_pos, hDBound, hASpec, eA⟩, e⟩ := hS _ ε scaleChain hIdem4 C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le hKSpec
  have dg : (diagonal fun i : SymplecticIndex (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← up_castAdd_add_up_natAdd k g₁, mul_add, mul_up_of_intertwines (diagonal_mul_incl _ _), mul_up_of_intertwines (diagonal_mul_incl _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans up_zero) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (SymplecticIndex (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, lieSub, B₁, eT, t, r1⟩ := exists_product_split_of_local_data E F hD (P := P) C s e D_one_pos
    (HasBoundedIntegralEntries.up (show HasBoundedIntegralEntries ((N ^ 2 + 2) ^ cS) _ from ⟨A, hASpec, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := group_condition_of_symplectic_and_symm E s (0 : MixedShimura2.IsPowerProductForm _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, jacobiBlockMatrix α 0 0 * β * intToRat γ.1,
    _, T₀, m₀, T₁, m₁, lieSub, B₁, _, matrix_condition_mul (matrix_condition_mul p pβ) (F.matrix_condition_of_fixes_low_vectors hγ),
    ((denom_unipotent_lift ⟨D_one_pos, A, eA⟩ (denom_zero2 D_one_pos) (denom_zero2 D_one_pos)).mul hBetaSpec).mul (Lower2.int γ.1), ?_, ?_, isBoundedSplitData_mono t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : MatrixFamily 0 ℚ) 0, up_zero, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have hPos13 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have hTrans := hPos13.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change rationalSymplecticAction _ T = _
    rw [((F.hPullData _ r T m).2.2.2 _ (F.matrix_condition_of_fixes_low_vectors hγ)).2.2 _ (matrix_condition_mul p pβ), ← F.arithmetic_action_of_mem,
      ((F.hPullData _ r _ (F.action_mem_and_complexStructure m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end MixedShimura2.PointedDifferentialAlgebra
