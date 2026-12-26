/- Reading edition
Proves effective bounds, expressed through Ackermann-type growth, on cell projection
entries, Killing form values, bounded special vectors, presentations, and heights of
rational matrices and the inverse Killing matrix.
-/

import P.SpecialPoints.S.StabilizerBoundViaCorrespondences
import P.PureShimura.P.ProjectorDenominatorBounds
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.LinearGroup.EffectiveHeightBounds4
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.LinearGroup.HeightBoundedSubspaces
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat twisted_killing_pairing_eq)
open Siegel2 (intMatrixToReal2)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 pair2 gradedProjector count2)
variable {D : Datum2}
theorem cell_projection_bound_of_effective {P : IntGL D.n} {c : ℝ} {C : ℕ} (H : PureShimuraBounds2.EffectiveStabilizerBounds.positiveParameterWitness D P c C) : ∀ U y N, D.IntegralChangeOfBasis P c y → D.TorsionMatrixCompatibility U y → D.PrimePowerOrbitLocalSpec U N →
    SpannedByBounded U (C * N ^ 2) ∧ ∃ v, D.IsCellProjection U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨le_of_basis_mem ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
end PureShimura2.LinearGroup.EffectiveHeightBounds4
namespace PureShimura2.LinearGroup.CoordinateAgreement
open Matrix Module PureShimura2.L PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)
theorem killing_form_bound_of_size {level16 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 level16) {D : Datum2} (sz : PureShimuraBounds2.Setup6.SizeAtMost2 D level16) (t : Vec2 D.n ℤ) (ht : ∀ i, |t i| ≤ level16) : ∃ B ≤ PureShimuraBounds2.A 9 level16, ∀ (v : SquareMatrix D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |bounded_generated_field_properties D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (killingMatrix2 D.L ℤ i j))
  have := sz.1
  have : level16 ≤ level16 := le_rfl
  have : T ≤ PureShimuraBounds2.A 1 level16 := (Int.ofNat_le.1 (hT.symm.trans_le (PureShimuraBounds2.EffectiveStabilizerBounds.sum_abs_le_card_mul2 ht))).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  have : K ≤ PureShimuraBounds2.A 6 level16 := (Int.ofNat_le.1 (hK.symm.trans_le ((Finset.sum_le_sum fun i _ => le_abs_self _).trans (PureShimuraBounds2.EffectiveStabilizerBounds.sum_abs_le_card_mul2 fun i =>
    (abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)).trans_le (PureShimuraBounds2.EffectiveStabilizerBounds.sum_abs_le_card_mul2 (PureShimuraBounds2.EffectiveStabilizerBounds.abs_killing_matrix_entry_le2 sz i)))))).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  refine ⟨T ^ 2 * K, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ abs_dotProduct_le2 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(killingMatrix2 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (abs_dotProduct_le2 w _ a)
  refine (abs_dotProduct_le2 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
end PureShimura2.LinearGroup.CoordinateAgreement
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.E.Estimates31 Siegel2.FrobeniusProjectiveFiltration
open Top (CoordDual boundedSubspaceWithPrime)
theorem exists_bounded_special_vector {level16 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 level16) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (t1 : HeightSizeComparisons) {D : Datum2} (hDist7 : PureShimuraBounds2.EffectiveStabilizerBounds.hzPrimeBound D level16) (p0 : PureShimuraBounds2.EffectiveBounds3.boundedIntegralVector D level16) {P : IntGL D.n} {c : ℝ}
    {C : ℕ} (_ : C ≤ level16) (smul_of_isIntegral : PureShimuraBounds2.EffectiveStabilizerBounds.positiveParameterWitness D P c C) : ∃ k ≤ PureShimuraBounds2.A 40 level16, ∀ y U W (B : ℕ), 2 ≤ B → D.IntegralChangeOfBasis P c y → y ∈ project2 W → CoordDual D W → U ≤ W → IsMinimalFlat D U y → (∃ N ≤ B, D.PrimePowerOrbitLocalSpec (toFamily2 D U) N) →
      (∃ N ≤ B, D.PrimePowerOrbitLocalSpec W N) → ∃ t x, x ∈ D.subspaceSlice (D.lieCenter U) y ∧ x ∈ project2 W ∧ FrameworkConditions D x U t (B ^ k) ∧ |LinearGroup.bounded_generated_field_properties D t t| ≤ (B ^ k : ℕ) := by
  have hC := EffectiveHeightBounds4.cell_projection_bound_of_effective smul_of_isIntegral
  obtain ⟨a, _, scaleChain⟩ := hDist7.scaleChain
  obtain ⟨t₀, t0, p0⟩ := p0
  obtain ⟨K, _, hK⟩ := CoordinateAgreement.killing_form_bound_of_size exists_model_with_given_periods hDist7.sz 1 fun _ => Int.ofNat_le.2 (le_trans (by decide : 1 ≤ 65536) exists_model_with_given_periods)
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have := hDist7.sz.1
  have : T ≤ PureShimuraBounds2.A 1 level16 := (Int.ofNat_le.1 (hT.symm.trans_le (PureShimuraBounds2.EffectiveStabilizerBounds.sum_abs_le_card_mul2 t0))).trans (PureShimuraBounds2.Setup6.segmentProfile (j := 0) exists_model_with_given_periods this le_rfl)
  have s2 : ∀ {A V X}, SpannedByBounded A X → SpannedByBounded V X → SpannedByBounded (D.lieCenter A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((scaleChain _ _ (HeightBoundedSubspaces.mono
    ((scaleChain _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (HeightBoundedSubspaces.mono h' le_add_self)).1
  obtain ⟨c₁, _, b1⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a) (b := PureShimuraBounds2.A 9 level16)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  obtain ⟨c₂, _, b2⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁) (b := PureShimuraBounds2.A 18 level16)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  obtain ⟨c₃, _, first_index_card_le_two_pow_T⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a)) (b := PureShimuraBounds2.A 28 level16)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  obtain ⟨k, _, hNormPowBound2⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B) (b := PureShimuraBounds2.A 40 level16)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  refine ⟨k, ‹_›, fun y U W B b r m f l ex ⟨N, n1, neg_one_zpow_mul_self3⟩ ⟨N', hSubLe7, hPeriod2⟩ => ?_⟩
  have hSpan := compatible_of_admissible (U := W) ⟨r.1, f.1, m⟩
  have hOverflow := (overflow_le_bucket_capacity D U y ex.1.1).2.2.2.1
  have hCombined := compatible_inf hOverflow hSpan
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have hDimBound : SpannedByBounded (D.lieCenter U ⊓ W) (B ^ c₁) := HeightBoundedSubspaces.mono (centralizer_toFamily_eq (U := U) ▸ s2 (HeightBoundedSubspaces.mono (hC _ y N r (commutantSpan_preserves_admissible ex.1.1) neg_one_zpow_mul_self3).1 (sq n1))
    (HeightBoundedSubspaces.mono (hC _ y N' r hSpan hPeriod2).1 (sq hSubLe7))) (b1 B b)
  obtain ⟨M, m1, hMBound⟩ := (scaleChain _ _ hDimBound).1 y hCombined
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r hCombined hMBound
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := t1 D t₀ _ y M v p0 hCombined v1
  have hSpanBound : SpannedByBounded (.span ℚ {matrixCentralizer (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (CoordinateAgreement.abs_dotProduct_le2 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (b2 B b)))⟩)
  have h1 : ∀ a ∈ D.lieCenter (.span ℚ {matrixCentralizer (v *ᵥ t₀)}) ⊓ (D.lieCenter U ⊓ W), IsKilledByAd D x a := fun a u => scaled_C_zero_add_beta_le_C_zero_aux.2 a u.2 (CoordinateAgreement.mem_centralizer_span_singleton_iff.1 u.1)
  obtain ⟨t, g1, g2, hComp10⟩ := exists_regular_integral_element x1.1 (s2 hSpanBound (HeightBoundedSubspaces.mono hDimBound (le_add_self.trans (b2 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (first_index_card_le_two_pow_T B b))
  have cubic_constant_bound_le_n : x ∈ D.subspaceSlice (D.lieCenter U) y := ⟨x1.1, (realSpan_inf.le x1.2).1⟩
  have hxMem10 : x ∈ project2 W := sub_add_cancel x y ▸ add_mem (realSpan_inf.le x1.2).2 m
  have hCentral := DomainOrbitGeometry.mem_real_kernel_of_operator (h1 _ g2)
  have al : ∀ {a b : Vec2 D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 h)
  have hComp11 : hScaledBound D U t ≤ D.lieCenter (LinearMap.ker (ad D.L ℚ (matrixCentralizer t)).mulVecLin) := (le_toFamily_inf_of_ker_ad f (compatible_of_admissible ⟨x1.1, f.1, hxMem10⟩)
    (compatible_inf (compatible_of_mem_slice hOverflow cubic_constant_bound_le_n) (compatible_of_admissible ⟨x1.1, DomainOrbitGeometry.ker_ad_isSub _, hCentral⟩)) (A := insert (matrixCentralizer t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, mem_centralizer_iff2.1 u.1⟩, fun k => ⟨mem_centralizer_iff2.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (toFamily_le_centralizer fun a u => mem_centralizer_iff2.2 fun d w => al
        (hComp10 a ⟨CoordinateAgreement.mem_centralizer_span_singleton_iff.2 (al (hComp10 _ ⟨CoordinateAgreement.mem_centralizer_span_singleton_iff.2 (ad_mulVec_self _), scaled_C_zero_add_beta_le_C_zero_aux.1⟩ (al (CoordinateAgreement.mem_centralizer_span_singleton_iff.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have hCentralizer : LinearGroup.RationalSlTwoFrame D (D.lieCenter U) t x := ⟨g2.2.1, fun a u w => mem_realSpan_centralizer_iff.1 (cast_mem_realSpan (hComp11 ⟨u, al w⟩)) x hCentral⟩
  have hAdKernel : ∀ a ∈ hScaledBound D U t, ∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (mem_centralizer_iff2.1 (hComp11 u) d w)
  have hCubicBound := (compatible_one_of_mem cubic_constant_bound_le_n).map9 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at hCubicBound
  have hDiag := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at hDiag
  exact ⟨t, x, cubic_constant_bound_le_n, hxMem10, ⟨⟨hCubicBound (le_partner_of_centralizer_point ((minLie D U y).2 ex.1).2.1 ex.2.1 r.1 (compatible_of_mem_slice hOverflow cubic_constant_bound_le_n) cubic_constant_bound_le_n.2 hCentralizer hAdKernel), N, n1.trans
    (le_add_self.trans (hNormPowBound2 B b)), neg_one_zpow_mul_self3⟩, hCentralizer, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (hNormPowBound2 B b))),
    hAdKernel⟩, hDiag.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (hNormPowBound2 B b)))⟩
end PureShimura2.GeometricPointStabilizers.R
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.LT Siegel2.FrobeniusProjectiveFiltration
open Top (boundedSubspaceWithPrime)
open SubdataAndModularForms (hMem8 hasBoundedRepresentationData)
variable {S : Scheme2} {D D' D'' : Datum2}
theorem exists_bounded_presentation3 {level16 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 level16) (ty : TorusDecompositionFacts) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (t1 : HeightSizeComparisons) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) {α : SymplecticGrowth D D'} {𝒰 R₀}
    (expDot : PureShimuraBounds2.EffectiveStabilizerBounds.BoundedHomAndStabilizerData S 𝒰 R₀ α) (lR : R₀ ≤ level16) (r1 : ∀ W ∈ 𝒰, ∃ c ≤ level16, PureShimuraBounds2.Setup6.KillingProjectionExponent S D' W c) : ∃ c ≤ PureShimuraBounds2.A 60 level16,
      ∀ y k η U (Z B : ℕ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → IsMinimalFlat D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.level2 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → HasGoodImage S U y 𝒰 (castMap2 γ * α) B := by
  obtain ⟨⟨h, U₀, s, l, ⟨N₀, hNBound, n0⟩, cl⟩, ⟨hDist7, p0⟩, ⟨c₁, l₁, hm⟩, c₄, l₄, hExceptionRate⟩ := expDot
  have := hNBound.trans lR; have := l₁.trans lR; have := l₄.trans lR
  have a0 : ∀ y ∈ D.X, D'.IsAdmissibleExtension U₀ (realMatrix α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, mem_real_span_iff_rho_add_central.2 fun φ => functional_comp_realMatrix_mulVec φ α y ▸ l _⟩
  obtain ⟨c₀, PP, ⟨-, hRed⟩, -, smul_of_isIntegral⟩ := hDist7.red
  obtain ⟨c₂, _, r1⟩ : ∃ c₂ ≤ level16, ∀ W ∈ 𝒰, ∃ c' ≤ c₂, PureShimuraBounds2.Setup6.KillingProjectionExponent S D' W c' := ⟨_, le_rfl, r1⟩
  have hPerP := fun P (m : P ∈ PP) => exists_bounded_special_vector hDist7.hundred_le_lam overflow_le_bucket_capacity minLie t1 hDist7 p0 le_rfl (smul_of_isIntegral P m).1
  generalize h3 : PureShimuraBounds2.A 40 R₀ = c₃ at hPerP
  replace h3 : c₃ ≤ PureShimuraBounds2.A 40 level16 := h3.ge.trans ((ack_mono_right 6).iterate 40 lR)
  obtain ⟨e₁, _, b1⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2) (b := PureShimuraBounds2.A 9 level16)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  obtain ⟨c, _, b2⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃) (b := PureShimuraBounds2.A 60 level16)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  refine ⟨c, ‹_›, fun y k η U Z B hZBound h1 ex z b => ?_⟩
  have hZFirst := h1.1
  have hOneLeZ2 : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace b1 := b1 Z (by omega)
  replace b2 := (b2 Z (by omega)).trans b
  beta_reduce at b1 b2
  obtain ⟨k₁, -, hkRank, hkAddTwo, hLower⟩ := hm y k η hZBound h1
  replace hkRank := hkRank.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans hOneLeZ2))
  obtain ⟨γ, g1, P, g2, hComp10⟩ := hRed _ hkAddTwo.1
  refine ⟨γ, g1, fun i => ?_⟩
  have hGamma := (((lv D' 3).1 γ).1 g1).1
  have h' := hom_comp3 h ((lv D' 3).2 γ hGamma).2.2
  have i' : ∀ a ∈ U, (castMap2 γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← inv_mem3 γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := compatible_of_hom (U := U) h' hZBound.1
  have e' := w.map9 ex i' ((Submodule.map_mono ex.2.1).trans (partner_map_le_of_hom h' hZBound.1))
  rw [show realMatrix (castMap2 γ * α) *ᵥ y = act2 γ (W.reindexRat α y) by rw [ratMatrixToReal_mul, ← mulVec_mulVec, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]; rfl] at w e'
  have o := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 hGamma (compatible_of_admissible (a0 y hZBound.1))).1
  have m := PrimeFiltrationFamily.arithmetic_action_mem_mapped_span (γ := γ) (a0 y hZBound.1).2.2
  have u := And.intro (boundedSubspace_map_of_stabilizes hGamma s o.2.1) (cl γ g1 o.2.1 (HeightBoundedSubspaces.mono (EffectiveHeightBounds4.cell_projection_bound_of_effective (smul_of_isIntegral P g2).1 _ _ _ hComp10 o (PrimeFiltrationFamily.projection_level_map_aut hGamma n0)).1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNBound 2))))
  replace hLower := integralSize_smul_of_congruence g1 hkAddTwo.1 hComp10.1 (integralSize_mono2 (η' := (Z ^ c₁ : ℕ)) hLower le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace hkAddTwo := (zilber_pink_of_orthogonal_to_both D' _ k₁ _ hkAddTwo).1 γ g1
  obtain ⟨c', hcPrime, hcSpec⟩ := r1 _ u.2
  obtain ⟨N, n1, neg_one_zpow_mul_self3⟩ := hcSpec _ m k₁ _ _ hkAddTwo hLower e'
  replace neg_one_zpow_mul_self3 : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast neg_one_zpow_mul_self3).trans
    ((pow_le_pow (by omega) (by omega) hcPrime).trans ((le_self_add.trans le_self_add).trans b1))
  obtain ⟨c'', hcDoublePrime, hcDoubleSpec⟩ := hPerP P g2
  obtain ⟨t, x, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n, hxMem10⟩ := hcDoubleSpec _ (U.map (castMap2 γ * α).mulVecLin) _ (Z ^ e₁) (by omega) hComp10 m u.1.1 (forall_mem_map_of_forall fun a _ =>
    ⟨_, l a, mulVec_mulVec a (castMap2 γ) α⟩) e' ⟨N, neg_one_zpow_mul_self3, n1⟩ ⟨N₀, by omega, PrimeFiltrationFamily.projection_level_map_aut hGamma n0⟩
  have hPowLe := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) hcDoublePrime
  obtain ⟨k', -, hFirstCond, hSum, hCubic, -⟩ := hExceptionRate _ k₁ _ _ t x _ hkAddTwo hLower (commutantSpan_preserves_flat e'.1) (level_mul n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (centralizer_toFamily_eq.symm ▸ x1) (centralizer_toFamily_eq.symm ▸ cubic_constant_bound_le_n.fix_advice.1) (hxMem10.trans (Int.ofNat_le.2 (hPowLe.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have hBLarge : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) neg_one_zpow_mul_self3
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans b2)
  have hTagCap := hPowLe.trans (le_add_self.trans b2)
  exact ⟨i', _, u.2, x, scaled_C_zero_add_beta_le_C_zero_aux, k', t, hSum, integralSize_mono2 hCubic le_rfl hBLarge, Nat.cast_le.1 (hFirstCond.trans hBLarge), ⟨⟨cubic_constant_bound_le_n.map9.1, cubic_constant_bound_le_n.map9.2.imp fun _ v =>
    ⟨v.1.trans hTagCap, v.2⟩⟩, cubic_constant_bound_le_n.fix_advice.1, fun j => (cubic_constant_bound_le_n.fix_advice.2.1 j).trans (Int.ofNat_le.2 hTagCap), cubic_constant_bound_le_n.fix_advice.2.2⟩,
    Matrix.one_mul (castMap2 γ * α) ▸ w.comp (compatible_one_of_mem x1) fun a v => ⟨a, v, rfl⟩⟩
theorem exists_bound_exponent (hCombined3 : IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (m0 : FrobeniusNorm) (k : K) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (productCompatibility_holds : ProductCompatibility3) (pc : hasSizeBound) {𝒰 : Set _} {𝒰' : Set _} {c : ℕ}
    (pa : ∀ W ∈ 𝒰, ∀ W' ∈ 𝒰', ∃ c' ≤ c, PureShimuraBounds2.EffectiveStabilizerBounds.pairedSubspaceWitness S D' D'' W W' c') : ∃ hBaseBound ≤ 4 * c, ∀ U y (α : SymplecticGrowth D D')
      (α' : SymplecticGrowth D D'') B e e' (ψ : LinearGroup.weights5 D''.n D'.n ℂ), 2 ≤ B → D.TorsionMatrixCompatibility U y → HasGoodImage S U y 𝒰 α B → HasGoodImage S U y 𝒰' α' B →
      RestIndex D'.L (degreeBlock (toFamily2 D' (U.map α.mulVecLin))) e → RestIndex D''.L (degreeBlock (toFamily2 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ degreeBlock U, ψ *ᵥ hMem8 α *ᵥ a = (e' * hMem8 α') *ᵥ a) → hScaled3 (B ^ hBaseBound) ψ := by
  refine ⟨4 * c, le_rfl, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, hCond, hRest⟩
    ⟨i', W', w', x', m', k₂, _, b1, b2, first_index_card_le_two_pow_T, hNormPowBound2, hContainsA⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa W w W' w'
  obtain ⟨β, d1, d2⟩ := hRest.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have hComp := d2.comp hContainsA (forall_mem_map_of_forall fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := b1.2.1
  obtain ⟨N, ⟨n1, j, neg_one_zpow_mul_self3⟩, hSubLe7⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (supported_on_mono a1 le_sup_left inferInstance)
    (integralSize_mono2 a2 le_sup_left le_rfl) (supported_on_mono b1 le_sup_right inferInstance) (integralSize_mono2 b2 le_sup_right le_rfl) hCond hNormPowBound2.map9.1 hNormPowBound2.map9.2
    ⟨⟨localRelation_iff_minimalProjector.2 h, localRelation_iff_minimalProjector.2 h'⟩, ⟨le_antisymm (forall_mem_map_of_forall (forall_mem_map_of_forall fun a u => ⟨a, u, (d3 a u).symm⟩)) (forall_mem_map_of_forall fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨forall_mem_map_of_forall (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (hComp.2 a u).1⟩⟩, p1, fun a u => (mulVec_eq_on_span_of_eq_on_rat (B := e' * hMem8 (α' * β))
          (forall_mem_map_of_forall fun a u => by rw [← mulVec_mulVec, complexMatrix_mulVec_ratToComplex, d3 a u, mulVecLin_apply, ← complexMatrix_mulVec_ratToComplex, ← complexMatrix_mulVec_ratToComplex, p2 _ (mem_degreeBlock2 u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => compatible_of_galois_values hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag productCompatibility_holds pc ⟨hCond.map9.1.1, hComp⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 first_index_card_le_two_pow_T)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast hSubLe7).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using neg_one_zpow_mul_self3 i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
end PureShimura2.GeometricPointStabilizers.R
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.LT Siegel2.FrobeniusProjectiveFiltration
open SubdataAndModularForms (hMem8)
theorem rational_matrix_height_bound {level16 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 level16) {m n : ℕ} {β : LinearGroup.weights5 m n ℚ} (h : PureShimuraBounds2.ReducedFourVertexData level16 β) : ∃ B ≤ PureShimuraBounds2.A 1 level16, hScaled3 B (hMem8 β) :=
  ⟨_, PureShimuraBounds2.Setup6.toPoint2 (j := 0) exists_model_with_given_periods le_rfl, _, level16.factorial_pos, le_rfl, fun i j =>
    (PureShimuraBounds2.K.everyAtom.algebraic_height_properties level16 _ (PureShimuraBounds2.K.EqualityExpansion.height_bound_map (Rat.castHom ℂ) (h i j))).2.2.2.2.1⟩
theorem killing_inverse_height_bound {level16 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 level16) {D : Datum2} (h : PureShimuraBounds2.Setup6.SizeAtMost2 D level16) : ∃ B ≤ PureShimuraBounds2.A 6 level16, hScaled3 B (hMem8 (killingMatrix2 D.L ℚ)⁻¹) := by
  refine ⟨_, (one_mul _).trans_le (PureShimuraBounds2.Setup6.killing_det_le_ack exists_model_with_given_periods h), (intCast_hasBoundedDenom_one ((killingMatrix2 D.L ℤ).det.sign • (killingMatrix2 D.L ℤ).adjugate)).isBetweenAt_of_affine (b := 1) (PureShimuraBounds2.Setup6.killing_det_natAbs_pos D) ?_⟩
  have e : killingMatrix2 D.L ℂ * ((killingMatrix2 D.L ℤ).det.sign • (killingMatrix2 D.L ℤ).adjugate).map Int.cast = ((killingMatrix2 D.L ℤ).det.natAbs : ℂ) • 1 := by
    refine (Matrix.map_mul (L := killingMatrix2 D.L ℤ) (f := Int.castRingHom ℂ)).symm.trans ?_
    rw [mul_smul_comm, mul_adjugate, smul_smul, Int.sign_mul_self_eq_natAbs]
    generalize (killingMatrix2 D.L ℤ).det.natAbs = a
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Nat.cast_one, one_smul, ← Matrix.mul_one (hMem8 _), ← mul_smul_comm, ← e, ← Matrix.mul_assoc, mul_eq_one_comm.1 (killing_mul_rat_inv_eq_one D),
    Matrix.one_mul]
theorem _root_.PureShimuraBounds2.EffectiveStabilizerBounds.reduce2 (ty : TorusDecompositionFacts) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (hCombined3 : IntegralScalingHeightBound) (m0 : FrobeniusNorm) (k : K)
    (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (productCompatibility_holds : ProductCompatibility3) (pc : hasSizeBound) (sp : BoundedSymplecticDiagonalization) (t1 : HeightSizeComparisons) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (S : Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.PeriodWitnessBoundFromFactorizations S := fun D R₀ level16 ι _ E α β 𝒰 prodB lR ln lc a0 a2 => by
  have exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 level16 := prodB.trans lR
  have := ln.trans lR; have := lc.trans lR
  have m : ∀ j, PureShimuraBounds2.A j R₀ ≤ PureShimuraBounds2.A j level16 := fun j => (ack_mono_right 6).iterate j lR
  have a1 := fun j => (a0 j).1.hom
  choose c₁ l1 hMemCover2 using fun j => exists_bounded_presentation3 exists_model_with_given_periods ty lv overflow_le_bucket_capacity minLie map_arithmeticAction2 t1 zilber_pink_of_orthogonal_to_both (a0 j).1 lR fun W w => ((a0 j).2.2 W w).1
  choose c₂ routing_lower_bound u4 using fun p : ι × ι => exists_bound_exponent (D := D) hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag productCompatibility_holds pc fun W w => ((a0 p.1).2.2 W w).2 p.2
  choose c₃ exists_singleton_norm_lower_bound hSz using fun j => rational_matrix_height_bound prodB (a0 j).2.1
  choose c₄ locUnif hC4_4 using fun j => killing_inverse_height_bound prodB (a0 j).1.hDist7.1.sz
  obtain ⟨n, _, hn⟩ : ∃ n ≤ PureShimuraBounds2.A 65 level16, ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := ⟨_, le_rfl, fun j j' => by
    have := l1 j; have := (routing_lower_bound (j, j')).trans (PureShimuraBounds2.Setup6.segmentProfile (j := 0) exists_model_with_given_periods (PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide)) le_rfl); have := (exists_singleton_norm_lower_bound j).trans (m _); have := (locUnif j).trans (m _)
    have := (a0 j).1.hDist7.1.sz.1.trans lR
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods⟩
  obtain ⟨e, _, b1⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun Z => (Z ^ (n + 1)) ^ n + n) (b := PureShimuraBounds2.A 70 level16)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  obtain ⟨c, _, b2⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.exists_poly_exponent_bound (f := fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n) (b := PureShimuraBounds2.A 85 level16)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  refine ⟨2 * (c * D.n), by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun y k η U i h ex => ?_⟩
  have scaled_C_zero_add_beta_le_C_zero_aux : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, hOneLeZ2, hTwoLeZ, hZLeRankSumSq⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans scaled_C_zero_add_beta_le_C_zero_aux)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (scaled_C_zero_add_beta_le_C_zero_aux.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have hExistsBoundedN : ∀ U, IsMinimalFlat D U y → IsMinimalFlat2 D y U → ∃ N ≤ Z ^ c, D.PrimePowerOrbitLocalSpec U N := fun U ex m => by
    choose γ g1 g2 using fun j => hMemCover2 j y k η U Z (Z ^ (n + 1)) i h ex hOneLeZ2 (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have hComp10 : ∀ j, (¬ ∀ a ∈ U, (castMap2 (γ j) * α j) *ᵥ a = 0) → HasGoodImage S U y (𝒰 j) (castMap2 (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((dichotomy2 overflow_le_bucket_capacity energyBounds minLie sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have hComp11 : n ≤ Z ^ e := le_add_self.trans (b1 Z hTwoLeZ)
    refine (exists_level_le_pow ex.1.1 (semisimple_complexSpan ex.1.1 ((minLie D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (projector_denominator_bound minLie (n := n) (B := Z ^ e)
      (α := fun j => castMap2 (γ j) * α j) (β := fun j => β j * castMap2 (γ j)⁻¹) ex.1 (fun j => ⟨hom_comp3 (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (hC4_4 j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, inv_mem3] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (hTwoLeZ.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (hComp10 j d) (hComp10 j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (b1 Z hTwoLeZ)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (b2 Z hTwoLeZ), u.2⟩
    rw [complexMatrix_mul, show hMem8 (castMap2 (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((hSz j).mul (intCast_hasBoundedDenom_one _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, neg_one_zpow_mul_self3⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.PrimePowerOrbitLocalSpec U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, cast_zero4 ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, hSplitDecrease⟩ := split overflow_le_bucket_capacity energyBounds minLie ex.1 ex.2.1 d
    obtain ⟨N, n1, neg_one_zpow_mul_self3⟩ := hExistsBoundedN V (diagonalIntertwinerBounds_of_le ex v1.1.1 le_sup_left) v1
    obtain ⟨N', hSubLe7, hPeriod2⟩ := ih V' hSplitDecrease (diagonalIntertwinerBounds_of_le ex v2 hSplitDecrease.le)
    exact ⟨N' * N, (Nat.mul_le_mul hSubLe7 n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt hSplitDecrease)),
      level_sup (level_mul neg_one_zpow_mul_self3 hPeriod2.1) (mul_comm N N' ▸ level_mul hPeriod2 neg_one_zpow_mul_self3.1) ((minLie D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, neg_one_zpow_mul_self3, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg hZLeRankSumSq _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)
end PureShimura2.GeometricPointStabilizers.R
