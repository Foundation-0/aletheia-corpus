/- Reading edition
Proves integer entry bounds for the symplectic form, pairings and block matrices,
finiteness of Lie subalgebras spanned by bounded integral matrices, and combines these to
obtain small generator statements.
-/

import P.MixedShimura.U.UnipotentConjugationAndSmallWeights
import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
import P.Siegel.H.HodgeTraceMinimizationAndRigidity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem special_sets_and_minimal_closure (l1 : coefficientNorm2) (exists_singleton_norm_lower_bound : Siegel2.hCoordBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (hLevel21 : SiegelCoordinateChart) (hSubalgModels : TangentSymplecticCorrespondence) (hGaloisTwist : MemSubvarietyIffCoordInSlice) (energyBounds : SubvarietyBasicProperties) : ExistsPointCommutingWithLieCentralizer := by
  intro g 𝔫
  by_cases h : ∃ τ, Siegel2.TorsionMatrixCompatibility 𝔫 τ
  swap
  · exact ⟨0, 𝔫.zero_mem, fun τ hτ => absurd ⟨τ, hτ⟩ h⟩
  obtain ⟨τ₀, h⟩ := h
  obtain ⟨N, hN, h1⟩ := (overflow_le_bucket_capacity g 𝔫 τ₀ h).2.2.1
  obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
  refine ⟨_, h2, fun τ hτ => ?_⟩
  obtain ⟨τ', h4, h5⟩ := Siegel2.ThetaAndLieBounds.T.zilber_pink_main l1 exists_singleton_norm_lower_bound overflow_le_bucket_capacity hLevel21 hSubalgModels hGaloisTwist energyBounds g 𝔫 τ N t hτ hN h2 h3
  exact ⟨τ', h4, h5.2 _ h2 rfl, h5.2⟩

theorem symplectic_form_int_bounded : HasBoundedIntEntries 1 (J (Fin g) ℚ) := ⟨_, symplecticJ_entry_bound, int_cast_symplecticJ ℚ⟩
theorem pairing_int_bounded {X Y : ℕ} {x y : IsPowerProductForm g r ℚ} (h : HasBoundedIntEntries X x) (h' : HasBoundedIntEntries Y y) :
    HasBoundedIntEntries (2 * (Fintype.card (SymplecticIndex g) ^ 2 * (X * Y))) (scaledBoxBudget x y) :=
  (((h'.translateWitt.mul symplectic_form_int_bounded).mul h).sub2 ((h.translateWitt.mul symplectic_form_int_bounded).mul h')).mono (le_of_eq (by ring))
theorem blocks_int_bounded {X k : ℕ} {a : MatrixFamily g ℚ} {v : IsPowerProductForm g r ℚ} {S : ReducedFourVertexData r ℚ} (hk : k ≤ X) (ha : HasBoundedIntEntries X a) (hWitness : HasBoundedIntEntries X v)
    (hS : HasBoundedIntEntries X S) : HasBoundedIntEntries (X + Fintype.card (SymplecticIndex g) * (X * 1)) (toSubmodule2 (k : ℚ) a v S) := boundedInt_iff_entries.2 fun i j => by
  obtain ⟨x, rfl⟩ := (e3 g r).surjective i
  obtain ⟨y, rfl⟩ := (e3 g r).surjective j
  have le := Nat.le_add_right X (Fintype.card (SymplecticIndex g) * (X * 1))
  have h1 : HasBoundedIntEntries _ ((k : ℚ) • (1 : ReducedFourVertexData r ℚ)) := (boundedInt_one.smul k).mono (((mul_one k).trans_le hk).trans le)
  have h0 : ∃ z : ℤ, |z| ≤ (X + Fintype.card (SymplecticIndex g) * (X * 1) : ℕ) ∧ (z : ℚ) = 0 := ⟨0, Nat.cast_nonneg _, rfl⟩
  rw [toSubmodule2, blocks_reindex_apply, neg_smul]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [boundedInt_iff_entries.1 (ha.mono le) x y, h0, boundedInt_iff_entries.1 (hWitness.mono le) x y,
    boundedInt_iff_entries.1 ((hWitness.translateWitt.mul symplectic_form_int_bounded).neg2.mono (Nat.le_add_left _ _)) x y, boundedInt_iff_entries.1 h1.neg2 x y, boundedInt_iff_entries.1 (hS.mono le) x y,
    h0, h0, boundedInt_iff_entries.1 h1 x y]

theorem conjugate_mk_bounded (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (g r : ℕ) : ∃ f, Poly f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : IsPowerProductForm g r ℚ)
    (W : ReducedFourVertexData r ℚ), IsSplitGadget 𝔥 B L → 0 < q → q ≤ X → HasBoundedIntEntries X V → HasBoundedIntEntries X W → W.IsSymm →
      HasBoundedDuplicationModel (jacobiBlockMatrix 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → SpannedByBounded 𝔥.toSubmodule X → SpannedByBounded B X → SpannedByBounded L X →
      SpannedByBounded 𝔨.toSubmodule (f X) := by
  have n0 := Poly.const (Fintype.card (SymplecticIndex g))
  have hPolyIdSq := Poly.id2.mul .id2
  have hPolyTwoId := (Poly.const 2).mul .id2
  have hPolyScaled := fun {f} (h : Poly f) => (Poly.const 2).mul ((n0.pow 2).mul (Poly.id2.mul h))
  have P := (((((hPolyTwoId.mul .id2).mul .id2).add (hPolyTwoId.mul (n0.mul hPolyIdSq))).add (hPolyTwoId.mul (hPolyScaled .id2))).add (hPolyScaled (n0.mul hPolyIdSq))).add
    (hPolyTwoId.mul hPolyTwoId)
  refine ⟨_, P.add (n0.mul (P.mul (.const 1))), fun ε 𝔥 B L 𝔨 q X V W t q0 cartanForm_map_one hV hW hs powAct s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := det_isUnit_of_lowFixing (lift_isLowFixing rho_inv_mul_rho (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have hqCastNe := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have hOneLeX : 1 ≤ X := q0.trans_le cartanForm_map_one
  beta_reduce
  generalize hDataZ : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | HasBoundedIntEntries (Z + Fintype.card (SymplecticIndex g) * (Z * 1)) A}
  let Φ := conjLinear (jacobiBlockMatrix 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ lieBlockLinearMap2 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, HasBoundedIntEntries X a → HasBoundedIntEntries X v → HasBoundedIntEntries X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v hWitness S hS ia hIsB is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((powAct _).1 ((hm _).2 ⟨k, hε, a, ha, v, hWitness, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = toSubmodule2 ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • scaledBoxBudget V v - scaledBoxBudget V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (unipotent_conj_blocks rho_inv_mul_rho (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [smul_to_submodule _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, pairing_eq_bilinear_map, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have b1 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have b2 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have hScaleLe : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have hProdLe : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have hProdLeSq : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) hProdLe
    have hMulMem := HasBoundedIntEntries.mul (m := SymplecticIndex g) ia hV
    rw [e]
    exact blocks_int_bounded (by omega) ((ia.smul _).mono (by omega))
      (((((hIsB.smul _).mono b1).sub2 ((hMulMem.smul _).mono (hScaleLe _))).add ((hV.smul _).mono hProdLeSq)).mono (by omega))
      ((((((is.smul _).mono b1).add (((pairing_int_bounded hV hIsB).smul _).mono (hScaleLe _))).sub2 (pairing_int_bounded hV hMulMem)).add
        ((hW.smul _).mono hProdLe)).mono (by omega))
  rw [← conj_inv_conj3 hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, hWitness, S, hS, e⟩ := (hm _).1 ((powAct _).2 hA)
  have hKeyZero := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem boundedInt_zero boundedInt_zero boundedInt_zero)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => hKeyZero _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ boundedInt_zero boundedInt_zero) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => hKeyZero 0 𝔥.zero_mem _ h2 0 L.zero_mem boundedInt_zero ⟨Z, h1, rfl⟩ boundedInt_zero) v hWitness)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => hKeyZero 0 𝔥.zero_mem 0 B.zero_mem _ h2 boundedInt_zero boundedInt_zero ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this

theorem action_inv_cancel2 (routing_lower_bound : GramDeterminantBounds) (hPullData : ComplexStructureEquivariance) (hAuxBound24 : ConjugationTransportStatement) {α : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    rationalSymplecticAction α (rationalSymplecticAction α⁻¹ T) = T := by
  rw [← ((hPullData g r T hT).2.2.2 _ (hAuxBound24 g r α h).1).2.2 α h, mul_nonsing_inv _ (det_isUnit_of_lowFixing h), ((routing_lower_bound _).2.2.1 T).1]
theorem weight_mem_normalizer_mk (m1 : LieBlockAlgebraStatement) {𝔥 : Lie g} {B : Submodule ℚ (IsPowerProductForm g r ℚ)} {L : Sub r} (t : IsSplitGadget 𝔥 B L) (ε : Bool) :
    lowerRightBlock2 g r ∈ (mk ε 𝔥 B L).normalizer := (LieSubalgebra.mem_normalizer_iff' _ _).2 fun A hA => by
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  obtain ⟨c, -, a, ha, v, hWitness, S, hS, rfl⟩ := (hm _).1 hA
  rw [lowerRightBlock2, lie_bracket_lie_block _ _ _ _ _ _ m1 (t.1 a ha) is_symplectic_lie_zero2]
  refine (hm _).2 ⟨0, fun _ => rfl, 0, 𝔥.zero_mem, v, hWitness, _, L.smul_mem 2 hS, ?_⟩
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, pairing_zero_right5, one_smul, mul_one]

theorem exists_small_subalgebra (routing_lower_bound : GramDeterminantBounds) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (hPullData : ComplexStructureEquivariance) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (ms : weightSpan) (g r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ f, Poly f ∧ ∀ (𝔩 : Lie (g + r)) T N, IsReducedMixedPoint c T → SizeAtMost2 𝔩 N → TorsionMatrixCompatibility 𝔩 T → (IsAdmissibleExtension 𝔩 T → SpannedByBounded 𝔩.toSubmodule (f N)) ∧
      ∃ liePrime : Lie (g + r), SpannedByBounded liePrime.toSubmodule (f N) ∧ liePrime ≤ 𝔩 ∧ TorsionMatrixCompatibility liePrime T ∧ lieLocus liePrime T = lieLocus 𝔩 T ∧
        ∀ 𝔲, modular_uniform_below_budget g 𝔲 ≤ 𝔩 → modular_uniform_below_budget g 𝔲 ≤ liePrime := by
  obtain ⟨e, he⟩ := ms g r c hc
  obtain ⟨f, pf, hf⟩ := conjugate_mk_bounded m1 rho_inv_mul_rho g r
  refine ⟨_, pf.comp ⟨e, fun _ => le_rfl⟩, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, cartanForm_map_one, hs, hWitness, hs', powAct, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have hNilpotent := lift_isLowFixing rho_inv_mul_rho (one_mem _) ((q : ℚ)⁻¹ • intMatrixCast2 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := det_isUnit_of_lowFixing hNilpotent
  obtain ⟨pq', hPQAux, -, hpqProp⟩ := hAuxBound24 g r _ hNilpotent
  have n1 := (((hAuxBound24 g r _ pq').2.2.2 _ _ (lie_conjugacy_inv hu powAct)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := hAdmissible42 g r _ n1.1
  obtain ⟨t1, t2, hTStep, hForAllN⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨neg_one_zpow_mul_self3, hSecondPart, -⟩ := hForAllN n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 cartanForm_map_one ⟨v, by exact_mod_cast hWitness, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨liePrime, c2⟩ := exists_conj_image hu (mk false (baseBlockLieSubalgebra 𝔨) (weight_polynomial_matrix_bound 𝔨) (two_pow_mono 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have hNested := ((a3 _ neg_one_zpow_mul_self3.2.1 (weight_mem_normalizer_mk m1 t1 false)).2.2.2 neg_one_zpow_mul_self3).2.1
  rw [e0, e1, e2, ← hSecondPart] at hNested
  have b1 := (hpqProp _ _ c2).2.2 _ n1.1
  have b2 := ((hpqProp _ _ powAct).2.2 _ n1.1).2.2.1
  rw [action_inv_cancel2 routing_lower_bound hPullData hAuxBound24 hNilpotent hT.1] at b1 b2
  refine ⟨fun h => key true 𝔩 (hTStep (hA h) ▸ powAct :), liePrime, key false liePrime c2, (conj_le_iff hu c2 powAct).1 t2, b1.1 neg_one_zpow_mul_self3,
    by rw [← b1.2.2.1, hNested, b2], fun 𝔲 h => (conj_le_iff hu (hPQAux 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (mem_symPart_iff m1).2 ((conj_le_iff hu (hPQAux 𝔲) powAct).2 h hA), rfl⟩

theorem bounded_lie_generators_holds (routing_lower_bound : GramDeterminantBounds) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (ms : weightSpan) : BoundedLieGeneratorsStatement := by
  intro g r c hc
  obtain ⟨f, pf, hf⟩ := exists_small_subalgebra routing_lower_bound m1 rho_inv_mul_rho hPullData hAuxBound24 hAdmissible42 ms g r hc
  obtain ⟨e, he⟩ := (kernel_bound_poly (SymplecticIndex (g + r) × SymplecticIndex (g + r))).comp pf
  refine ⟨e, fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := exists_bounded_int_reconstruction_and_tests ((hf 𝔥 T N hT hS (((hPullCompat g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (quadratic_schedule_bound (SymplecticIndex (g + r) × SymplecticIndex (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : MatrixFamily (g + r) ℤ, toC (intToRat B) = intMatrixCast2 ℂ B := ratCast_intCast_matrix2 ℂ
  have k1_2 : Submodule.span ℂ (Set.range fun k => intMatrixCast2 ℂ (h k)) ≤ degreeBlock 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have k2 : ∀ Y, (∀ k, matrixFlatten ℂ (intMatrixCast2 ℂ (l k)) ⬝ᵥ matrixFlatten ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => intMatrixCast2 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => k2 Y ((h4 ℂ Y).1 hY)) k1_2, fun Y => ⟨fun hY k => (flatten_dot_eq_trace _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => k1_2 (k2 Y fun k => (flatten_dot_eq_trace _ _).trans (hY k))⟩⟩

theorem finite_bounded_lie_subalgebras (G X : ℕ) : {𝔨 : Lie G | SpannedByBounded 𝔨.toSubmodule X}.Finite := by
  have h1 : {A : MatrixFamily G ℚ | HasBoundedIntEntries X A}.Finite := Set.Finite.image (intMatrixCast2 ℚ) (s := {B : MatrixFamily G ℤ | ∀ i j, |B i j| ≤ X})
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-X : ℤ) X).subset fun B h i j => abs_le.1 (h i j))
  refine Set.Finite.of_finite_image (f := fun 𝔨 => {A ∈ 𝔨.toSubmodule | HasBoundedIntEntries X A})
    (h1.finite_subsets.subset (Set.image_subset_iff.2 fun _ _ _ h => h.2)) fun 𝔨 h hSubalg2 h' e => ?_
  exact LieSubalgebra.toSubmodule_injective (le_antisymm (le_trans h (Submodule.span_le.2 fun A hA => (e.le hA).1))
    (le_trans h' (Submodule.span_le.2 fun A hA => (e.ge hA).1)))

theorem exists_subfamily_eventually_isReducedMixedPoint (routing_lower_bound : GramDeterminantBounds) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (γ : SubFamily g) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    ∃ δ : SubFamily (g + r), FixesLowVectors δ ∧ ∀ᶠ T' in 𝓝[siegelBlockMatrices g r] T, ∀ c, IsReduced3 c (act2 γ.1 (tau2 T')) → IsReducedMixedPoint c (act2 δ.1 T') := by
  obtain ⟨a1, a2, -, hAuxSpec, cs, -⟩ := base_ad_cube_mul_vec g r
  obtain ⟨b, hb⟩ : ∃ b : IsPowerProductForm g r ℤ, ∀ i j, |(toR (intToRat γ.1) * lowerUnit T + realMatrix (intMatrixCast2 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (intToRat γ.1) * lowerUnit T) i j), fun i j => by
      simpa [realMatrix, sub_eq_add_neg] using abs_sub_round ((toR (intToRat γ.1) * lowerUnit T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (rho_inv_mul_rho g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((pairing_is_symm2 (realMatrix (intMatrixCast2 ℚ b)) (toR (intToRat γ.1) * lowerUnit T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((routing_lower_bound g).2.1 γ).1
  have hSymm : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 _).1 ((rho_inv_mul_rho g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (blocks_reindex_apply ..).symm.trans
      ((congrFun (congrFun (congrArg (vectorBlockLinearMap ℚ) e') i) j).trans (blocks_reindex_apply ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (blocks_reindex_apply ..).symm.trans
      ((congrFun (congrFun (congrArg (centralBlockLinearMap ℚ) e') i) j).trans (blocks_reindex_apply ..))
    exact sub_left_injective h2 ▸ h1
  have ev : ∀ {m n : Type} [Finite m] [Finite n] (F : IsPowerProductForm g r ℝ × CoordinateFamily r → Matrix m n ℝ), Continuous F →
      (∀ i j, |F (lowerUnit T, hSignSq T) i j| ≤ 1 / 2) → ∀ᶠ T' in 𝓝[siegelBlockMatrices g r] T, ∀ i j, |F (lowerUnit T', hSignSq T') i j| ≤ 1 :=
    fun F hF h => eventually_all.2 fun i => eventually_all.2 fun j =>
      (((hF.matrix_elem i j).abs.tendsto _).comp ((hAuxSpec T hT).prodMk (cs T hT))).eventually_le_const
        ((h i j).trans_lt (by norm_num))
  have c1 : Continuous fun p : IsPowerProductForm g r ℝ × CoordinateFamily r => toR (intToRat γ.1) * p.1 := continuous_const.matrix_mul continuous_fst
  have c2 : Continuous fun p : IsPowerProductForm g r ℝ × CoordinateFamily r => scaledBoxBudget (realMatrix (intMatrixCast2 ℚ b)) (toR (intToRat γ.1) * p.1) :=
    ((c1.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub (continuous_const.matrix_mul c1)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev (fun p => toR (intToRat γ.1) * p.1 + realMatrix (intMatrixCast2 ℚ b)) (c1.add continuous_const) hb,
    ev (fun p => p.2.map re + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (intMatrixCast2 ℚ b)) (toR (intToRat γ.1) * p.1) + realMatrix s)
      (((continuous_snd.matrix_map continuous_re).add (c2.const_smul (2 : ℝ)⁻¹)).add continuous_const) hs]
    with T' h1 h2 h3 c hc
  have h4 := (a2 (tau2 T') h1.2 (lowerUnit T') (hSignSq T') (a1 T' h1).2.1).2.2.2.2 _ hγ (intMatrixCast2 ℚ b) s hSymm
  rw [show point2 _ _ _ = T' from (a1 T' h1).1, ← e, ← (routing_lower_bound _).1, ← (routing_lower_bound _).1] at h4
  obtain ⟨k1_2, k2, hLower8, hFourthProp, -⟩ := a2 _ hc.1 (toR (intToRat γ.1) * lowerUnit T' + realMatrix (intMatrixCast2 ℚ b)) _ ((a1 T' h1).2.1.add (((hSymm.map Rat.cast).add
    ((pairing_is_symm2 (realMatrix (intMatrixCast2 ℚ b)) (toR (intToRat γ.1) * lowerUnit T') m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨k1_2, k2.symm ▸ hc, hLower8.symm ▸ h2, fun i j => le_of_eq_of_le (congrArg abs ?_) (h3 i j)⟩
  exact (congrArg re (congrFun (congrFun hFourthProp i) j)).trans
    ((add_assoc (hSignSq T' i j).re (realMatrix s i j) _).symm.trans (add_right_comm _ _ _))

theorem estimates_of_tangent_lift (routing_lower_bound : GramDeterminantBounds) (hReduction43 : ReductionTheoryFacts) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (hInput33 : WeaklySpecialLatticeStatement)
    (ms : weightSpan) : SquareMatrix3 := by
  intro g r
  have hAdmissibleSpec : ∀ {𝔥 : Lie (g + r)} {T}, IsAdmissibleExtension 𝔥 T → TorsionMatrixCompatibility 𝔥 T ∧ lieLocus 𝔥 T = mixedLieDomain 𝔥 := fun h => ((hPullCompat g r).2.2 _ h.1).2.2.1 _ h
  have h1 : ∀ 𝔩 : Lie (g + r), ∃ N, SizeAtMost2 𝔩 N := fun 𝔩 => (exists_bounded_basis3 𝔩.toSubmodule).imp fun N h => ⟨1, fun _ => one_mulVec _, by
    have : intToRat (1 : SubFamily (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
    simp only [inv_one, this, Matrix.one_mul, Matrix.mul_one]
    exact h⟩
  refine ⟨h1, fun c N hc => ?_, fun Γ 𝔥 T hΓ hA T' hT' hc => ?_⟩
  · obtain ⟨f, -, hf⟩ := exists_small_subalgebra routing_lower_bound m1 rho_inv_mul_rho hPullData hAuxBound24 hAdmissible42 ms g r hc
    exact ⟨_, finite_bounded_lie_subalgebras _ (f N), fun 𝔩 T hT hS => ⟨fun h => (hf 𝔩 T N hT hS (hAdmissibleSpec h).1).1 h, fun h => (hf 𝔩 T N hT hS h).2⟩⟩
  obtain ⟨N, hN⟩ := h1 𝔥
  obtain ⟨O, K, hOneLeIOne, hThreeLeTwoPowI, hOneLeCo, hKMulCoLe, hCubicLeNo⟩ := (hReduction43 g).2.2.2.2 (tau2 T') hT'.2
  obtain ⟨c, G, c0, hG⟩ := (hReduction43 g).2.2.2.1 K hKMulCoLe hOneLeCo
  obtain ⟨f, -, hf⟩ := exists_small_subalgebra routing_lower_bound m1 rho_inv_mul_rho hPullData hAuxBound24 hAdmissible42 ms g r c0
  choose δ hδ hEventually35 using fun γ => exists_subfamily_eventually_isReducedMixedPoint routing_lower_bound m1 rho_inv_mul_rho base_ad_cube_mul_vec γ hT'
  have tr : ∀ γ : SubFamily (g + r), FixesLowVectors γ → ∀ 𝔩, ∃ 𝔪, HasBoundedDuplicationModel (intToRat γ.1) 𝔩 𝔪 ∧ (SizeAtMost2 𝔩 N → SizeAtMost2 𝔪 N) ∧ ∀ T ∈ siegelBlockMatrices g r,
      (IsAdmissibleExtension 𝔩 T → IsAdmissibleExtension 𝔪 (act2 γ.1 T)) ∧ act2 γ.1 '' lieLocus 𝔩 T = lieLocus 𝔪 (act2 γ.1 T) := fun γ h 𝔩 => by
    have hNilpotent := ((rho_inv_mul_rho g r).2.2.1 γ h).1
    obtain ⟨𝔪, c⟩ := exists_conj_image (det_isUnit_of_lowFixing hNilpotent) 𝔩
    obtain ⟨b1, -, b2⟩ := (hAuxBound24 g r _ hNilpotent).2.2.2 _ _ c
    rw [← funext ((routing_lower_bound _).1 γ.1)] at b2
    exact ⟨𝔪, c, b1 γ rfl N, fun T hT => ⟨(b2 T hT).2.1, (b2 T hT).2.2.1⟩⟩
  have fin : (⋃ γ ∈ (G : Set (SubFamily g)), ⋃ 𝔫 ∈ {𝔨 : Lie (g + r) | SpannedByBounded 𝔨.toSubmodule (f N)},
      {𝔨 | HasBoundedDuplicationModel (intToRat (δ γ).1) 𝔨 𝔫}).Finite := G.finite_toSet.biUnion fun γ _ => (finite_bounded_lie_subalgebras _ _).biUnion fun 𝔫 _ =>
    Set.Subsingleton.finite fun 𝔨 h hSubalg2 h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm
  have hFinInter := fin.inter_of_left {𝔨 | ∃ T₁, IsAdmissibleExtension 𝔨 T₁ ∧ lieLocus 𝔨 T₁ ⊆ orbitSet Γ (lieLocus 𝔥 T)}
  have ev := eventually_nhdsWithin_iff.1 ((G.eventually_all.2 fun γ _ => hEventually35 γ).and (mem_nhdsWithin_of_mem_nhds
    ((hOneLeIOne.preimage (f := tau2) (continuous_id.matrix_submatrix _ _)).mem_nhds hThreeLeTwoPowI)))
  have key := mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 hc).and_eventually ev).mono
    (q := fun X => X ∈ ⋃ 𝔨 ∈ _, mixedLieDomain 𝔨) (by
      rintro _ ⟨⟨γ, hγ, T₁, hT₁, rfl⟩, h⟩
      obtain ⟨𝔨, -, k1_2, k2⟩ := tr γ (hΓ γ hγ) 𝔥
      have hLower8 := (k2 T₁ hT₁.1).1 ⟨hT₁.1, hA.2.1, sub_add_cancel (inducedMap T₁) (inducedMap T) ▸ (degreeBlock 𝔥).add_mem hT₁.2 hA.2.2⟩
      obtain ⟨h2, h3⟩ := h hLower8.1
      obtain ⟨γ₀, g1, g2⟩ := hG _ (hCubicLeNo ⟨h3, hLower8.1.2⟩)
      obtain ⟨𝔫, n1, neg_one_zpow_mul_self3, hTrSpec⟩ := tr _ (hδ γ₀) 𝔨
      have hMember := (hTrSpec _ hLower8.1).1 hLower8
      refine Set.mem_biUnion (s := _ ∩ {𝔨 | ∃ T₁, IsAdmissibleExtension 𝔨 T₁ ∧ lieLocus 𝔨 T₁ ⊆ orbitSet Γ (lieLocus 𝔥 T)}) ⟨Set.mem_biUnion g1
        (Set.mem_biUnion (s := {𝔨 : Lie (g + r) | SpannedByBounded 𝔨.toSubmodule (f N)})
          (t := fun 𝔫 => {𝔨 | HasBoundedDuplicationModel (intToRat (δ γ₀).1) 𝔨 𝔫}) ((hf 𝔫 _ N (h2 γ₀ g1 c g2) (neg_one_zpow_mul_self3 (k1_2 hN)) (hAdmissibleSpec hMember).1).1 hMember) n1),
        _, (k2 T hA.1).1 hA, ?_⟩ ((hAdmissibleSpec hLower8).2 ▸ (hInput33 g r 𝔨 _ (hAdmissibleSpec hLower8).1).1)
      rw [← (k2 T hA.1).2]
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨γ, hγ, X, hX, rfl⟩))
  rw [hFinInter.closure_biUnion, Set.mem_iUnion₂] at key
  obtain ⟨𝔨, ⟨-, T₁, k1_2, k2⟩, hLower8⟩ := key
  exact k2 ((hInput33 g r 𝔨 T₁ (hAdmissibleSpec k1_2).1).2.2.1 T' hT' ((hAdmissibleSpec k1_2).2.symm ▸ hLower8))

end MixedShimura2.ParabolicLieAlgebraBounds
