/- Reading edition
Defines alternatives between small level and bounded local products for Galois conjugate
points, and combines height, finiteness and arithmetic exponent estimates to prove such an
alternative with an explicit exponent.
-/

import P.SpecialSubvarieties.D.DiscriminantAndHeightComparisons
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.L.LocalProductHeightEstimates
import P.Shimura.M.MixedShimuraInputPackages
import P.PureShimura.E.EffectiveKillingAndDegreeBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura3.MatrixPresentation
open Matrix Module PureShimura2 PureShimura2.L PureShimura2.Datum2 PureShimura2.LinearGroup
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 LaurentPoly isInertConjugate IsInertiaOnAlgebraic HasBoundedDuplicationModel WeightedTensor GlobalSections2)
open CoordinateAgreement (add_le_pow_of_le_pows pow_le_pow_mul6)
section
variable {D : Datum2} (C : D.ThetaFamilyData)
def SmallOrLocalProduct (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : ComplexSubfield) [NumberField k] ξ, ThetaCoordinatesOver C y k ξ → C.Support2 k y' → H.Small2 D y (A ^ c) ∨
  LaurentPoly k (fun O => H.errorSubspace C y O ∨ (isInertConjugate (coordinateRatio (C.θ 3 y)) (coordinateRatio (C.θ 3 y')) O ∧ y' ∉ orbitSet (D.level2 3) {y})) (ht ξ / A + A ^ c)
def HeightBoundedByLocal (c : ℝ) : Prop := ∀ y (k : ComplexSubfield) [NumberField k] ξ (t : ℝ), ThetaCoordinatesOver C y k ξ → LaurentPoly k (H.errorSubspace C y) t →
  ht ξ ≤ c * (logRootDiscriminant2 k + t + (finrank ℚ k : ℝ) ^ 2)
def LevelOrLocalAlternative (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : ComplexSubfield) [NumberField k₀] [NumberField k], C.Support2 k₀ y → k₀ ≤ k → C.Support2 k y' →
  levelPowerOperator D (A ^ c) y y' ∨ LaurentPoly k (isInertConjugate (coordinateRatio (C.θ 3 y)) (coordinateRatio (C.θ 3 y'))) (logRootDiscriminant2 k₀ / A + (A + finrank ℚ k) ^ c)
theorem LevelOrLocalAlternative.up {c c' : ℕ} (h : LevelOrLocalAlternative C c) (l : c ≤ c') : LevelOrLocalAlternative C c' := fun A A2 y y' k₀ k _ _ a b d => (h A A2 y y' k₀ k a b d).imp
  (fun ⟨V, M, a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ => ⟨V, M, a1, a2, a3, hMulLeftLe.trans (pow_le_pow_right₀ (by linarith) l), ack_iterate_bound⟩)
  fun h => localProduct_mono h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _)) l))
end
open PureShimuraBounds2 PureShimuraBounds2.AlgebraicHeight in
theorem exists_uniform_level_of_height {R : ℕ} (exists_model_with_given_periods : ScaleAtLeast65536 R) {ζ : ℂ} (h : flagWeightsSatisfy R ζ) : ∃ N, 0 < N ∧ N ≤ A 4 R ∧ ∀ O σ, IsInertiaOnAlgebraic O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ := by
  refine ⟨R.factorial * (A 2 R).factorial, by positivity, Setup6.segmentProfile exists_model_with_given_periods (Setup6.toPoint2 exists_model_with_given_periods (Setup6.standardProductBasis le_rfl)) (Setup6.toPoint2 exists_model_with_given_periods le_rfl),
    fun O σ a => or_iff_not_imp_right.2 fun n => ?_⟩
  have b : 65536 ≤ R := exists_model_with_given_periods
  have i : ∀ x : ℂ, IsIntegral ℤ x → O.valuation x ≤ 1 := fun x u => (Valuation.integer.integers O.valuation).mem_of_integral u.tower_top
  have h1 : flagWeightsSatisfy (A 1 R) (((-1 : ℤ) : ℂ) * ζ) := alg_bound_mono (bounded_mul6 (of_int_cast_abs_le (by simp; omega) (by omega)) h (by omega)) ((K.hcLe3 exists_model_with_given_periods).intStep 0 4)
  have h2 : flagWeightsSatisfy (A 2 R) (σ ζ + ((-1 : ℤ) : ℂ) * ζ) := alg_bound_mono (bounded_add4 (alg_bound_mono ((K.everyAtom.algebraic_height_properties R ζ h).2.2.2.1 σ) (Setup6.standardProductBasis le_rfl)) h1
    (Setup6.constantLift exists_model_with_given_periods (by decide))) ((K.hcLe3 exists_model_with_given_periods).intStep 1 4)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h2
  have u := (K.everyAtom.algebraic_height_properties R ζ h).2.2.2.2.1
  have v := a _ (u.tower_top (A := ℚ)).isAlgebraic ((O.valuation_le_one_iff _).1 (i _ u))
  have w := i _ (K.everyAtom.algebraic_height_properties _ _ (bounded_inv h2)).2.2.2.2.1
  generalize (A 2 R).factorial = m at w ⊢
  rw [map_mul σ, map_natCast, ← mul_sub] at v
  rw [Nat.cast_mul, show (R.factorial : ℂ) * m = R.factorial * (σ ζ - ζ) * (m * (σ ζ - ζ)⁻¹) by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (sub_ne_zero.2 n), mul_one], map_mul]
  exact (mul_le_of_le_one_right' w).trans_lt v
theorem exponent_arith_bound {a κ W c₁ B c g q e : ℕ} (k1_2 : κ ≤ B) (hWidthBound : W ≤ B) (l1 : c₁ ≤ B) (b1 : 1 ≤ B) (g1 : 0 < g) (hq : q = (a + 1 + 1) * κ + 0 + 1)
    (he : e = W + q * 3 + 1) (hc : c ≤ (a + e * c₁ + 2) * g) :
    c + a + (W + q * 3 + (2 + e * c₁ + 1)) ≤ (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) := by
  have h1 : e ≤ (a + 2) * (4 * B + 4) := by nlinarith [Nat.mul_le_mul_left (a + 2) k1_2, Nat.zero_le (a * B)]
  have h2 := Nat.mul_le_mul h1 l1
  have h3 : a + e * c₁ + 2 ≤ (a + 2) * (2 * B + 1) ^ 2 := by nlinarith
  have h4 : e ≤ (a + 2) * (2 * B + 1) ^ 2 := h1.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have h5 := hc.trans (Nat.mul_le_mul_right g h3)
  have hLeMul := Nat.le_mul_of_pos_right ((a + 2) * (2 * B + 1) ^ 2) g1
  rw [show (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) = 3 * ((a + 2) * (2 * B + 1) ^ 2 * g) by ring]
  omega
attribute [local irreducible] PureShimuraBounds2.A
theorem exists_finite_conjugate_reps (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (exists_iterated_contraction : BoundedSymplecticDiagonalization) (m0 : FrobeniusNorm) (t1 : HeightSizeComparisons) (t2 : hMulLe17) {D : Datum2} (C : D.ThetaFamilyData)
    {A : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 A) (s : PureShimuraBounds2.Setup6.SizeAtMost2 D A) (gatherAt : PureShimuraBounds2.EffectiveBounds3.boundedReductionFamily D A) (pt : PureShimuraBounds2.EffectiveBounds3.boundedIntegralVector D A) :
    ∃ κ ≤ PureShimuraBounds2.A 99 A, ∃ R : Set (Vec2 D.n ℝ), (∀ y ∈ D.X, ∃ γ ∈ D.level2 3, act2 γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.IsMinimalLie U y → D.PrimePowerOrbitLocalSpec U X →
      ∃ x ∈ D.subspaceSlice U y, ∃ t, RationalSlTwoFrame D U t x ∧ ∃ Q : Finset (Vec2 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.GaloisCompatibleData σ y y u → ∃ x' ∈ Q, ∃ v, C.GaloisCompatibleData σ x x' v := by
  classical
  obtain ⟨t, tb, pt⟩ := pt
  obtain ⟨c, PP, ⟨c0, re⟩, _, hPP⟩ := gatherAt
  have hPairwise := fun P a P' b => EffectiveHeightBounds4.chart_pair_bound_of_witnesses exists_model_with_given_periods lv overflow_le_bucket_capacity energyBounds minLie map_arithmeticAction2 exists_iterated_contraction s (hPP P a).1 (hPP P' b).1 ((hPP P a).2 P' b) ((hPP P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := CoordinateAgreement.killing_quadratic_bound_effective exists_model_with_given_periods s tb
  have : A ≤ A := le_rfl
  have : PureShimuraBounds2.A 50 A ≤ PureShimuraBounds2.A 50 A := le_rfl
  have l : PP.card + (B * A ^ 2 + 4 + 1) * PureShimuraBounds2.A 50 A ≤ PureShimuraBounds2.A 99 A := by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
  generalize PureShimuraBounds2.A 50 A = K at *
  refine ⟨_, l, {y | ∃ P ∈ PP, D.IntegralChangeOfBasis P c y}, re, fun y ⟨P, hP, hr⟩ U X hUX de => ?_⟩
  obtain ⟨v, hv, hvSpec⟩ := (hPP P hP).1 U y X hr hUX.1 de
  obtain ⟨y₁, w, hwSpec⟩ := t1 D t U y X v pt hUX.1 ⟨de.1, hvSpec⟩
  choose! Q countable4 hQ using fun P' b => hPairwise P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr hUX de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast hv p q
  refine ⟨y₁, w, _, hwSpec, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ countable4).trans (CoordinateAgreement.le_pow_of_le_pow le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, hMulLeftLe⟩ := t2 D _ σ y u U _ y₁ mk hUX w hwSpec
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (hMulLeftLe ▸ tr) r'⟩, _, ((m0 D (correspondenceOfDatum C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem alternative_of_uniform_level (wt : WeightedTensor) (h0 : GlobalSections2) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (powAct : GaloisTransportOfLieDomains) (m0 : FrobeniusNorm) (hK : K) (commutatorPreimage_eq : SelfCorrespondencePreservesLeafSpace) (hSecondary3 : ShimuraComponentBounds.DiscriminantOfAdjoin) {S : Scheme2} {D : Datum2}
    {c₂ : ℝ} {N W : ℕ} (sz : HeightBoundedByLocal (S.C D) c₂) (hPos13 : 0 < N) (un : ∀ O σ, IsInertiaOnAlgebraic O σ → O.valuation (N : ℂ) < 1 ∨ σ ((S.C D).ζ 3) = (S.C D).ζ 3)
    (hW : 2 * (Fintype.card (Fin ((S.C D).r 3)) : ℝ) ^ 2 * |c₂| + 2 + |(2 : ℝ)| + Real.log N ≤ W) : ∀ y y' x (k₀ k : ComplexSubfield) [NumberField k₀] [NumberField k] b (Q : Finset (Vec2 D.n ℝ))
      (A A' B q : ℝ), (S.C D).Support2 k₀ y → k₀ ≤ k → (S.C D).Support2 k y' → D.IsMinimalLie b x → y ∈ D.subspaceSlice b x →
      (∀ σ u, (S.C D).GaloisCompatibleData σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).GaloisCompatibleData σ x x' v) →
      (∀ x' (k : ComplexSubfield) [NumberField k] ξ, ThetaCoordinatesOver (S.C D) x k ξ → (S.C D).Support2 k x' → LaurentPoly k (fun O => H.errorSubspace (S.C D) x O ∨
        (isInertConjugate (coordinateRatio ((S.C D).θ 3 x)) (coordinateRatio ((S.C D).θ 3 x')) O ∧ x' ∉ orbitSet (D.level2 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ orbitSet (D.level2 3) (D.subspaceSlice b x) ∨
        LaurentPoly k (isInertConjugate (coordinateRatio ((S.C D).θ 3 y)) (coordinateRatio ((S.C D).θ 3 y'))) (logRootDiscriminant2 k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  have hDProp := @restrictedStabilizer D
  set C := S.C D with hC
  obtain ⟨hBase, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have hrNonneg : 0 ≤ r := by rw [hr]; positivity
  rw [← hr] at hW
  intro y y' x k₀ k _ _ b Q A A' B q i₀ levelStepCount i' hiSpec hy hQ radius2 A1 hAProp hBProp hq hA
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := hiSpec.1.1
  let ρ := fun z => coordinateRatio (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := exists_galois_lift_of_theta_eq m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, galois_theta_value_transport h m'⟩
  have hGalProp : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have hGalMemImage : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((hGalProp σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ hGalMemImage
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, hFieldProp⟩ := numberField_of_le (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : ComplexSubfield) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.Support2 E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg hrNonneg (hPos12 _)) hAProp) hBProp
  have R : ∀ (E : ComplexSubfield) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      LaurentPoly E (fun O => H.errorSubspace C x O ∨ isInertConjugate (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine localProduct_mono (radius2 z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((theta_eq_iff_mem_congruence_orbit hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (hBase.model.ne x hx) fun _ => rfl).2.trans ?_) hAProp) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (hBase.model.ne x hx) fun _ => rfl).1 hrNonneg
  have hImageCardLe : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast hFieldProp.trans d₁) (mul_le_mul (Nat.cast_le.2 (numberField_of_le levelStepCount).2) ((le_add_of_nonneg_right zero_le_one).trans hImageCardLe)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := hSecondary3 k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ HasBoundedDuplicationModel k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ hGalMemImage σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := hGalProp σ a
    rw [← e] at h ne ⊢
    exact localProduct_mono (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (localProduct_mono (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have hHtXiLe : ht ξ ≤ |c₂| * (logRootDiscriminant2 k₀ + (|(2 : ℝ)| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg rootDiscriminant_nonneg t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self (2 : ℝ)) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ HasBoundedDuplicationModel k₀ (ρ x) \ {ρ x}))) le_rfl).trans hImageCardLe) t0
    linarith
  let autPred : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, hTCardLe, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, autPred σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, autPred σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨hFixZeta, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (hFixZeta.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have hWtFilter := (wt k).1 _ (T.filter fun η => ∃ σ, autPred σ ∧ η = fun i => σ (ρ x i)) (fun η => isInertConjugate (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, IsInertiaOnAlgebraic O σ ∧ autPred σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := galois_theta_value_transport s.1 m
      obtain ⟨E, _, l, hEProp, hEBound⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨hGalMemImage τ fun a ha => h a (levelStepCount ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (hEProp.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le hTCardLe)))))) (localProduct_mono (R E (levelStepCount.trans l)
          (fun i => hEBound (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => hEBound (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := exists_galois_lift_of_theta_eq m0 s.1 hx hx (o.symm.trans e)
      exact hDProp powAct m0 hK commutatorPreimage_eq hiSpec hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine localProduct_mono (localProduct_union wt hWtFilter ((wt k).2.1 N hPos13) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (mul_add_le_div_add_of_linear_bound hrNonneg (abs_nonneg _) (abs_nonneg _) (by linarith) A1 hBProp rootDiscriminant_nonneg t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) hW hA ht' hHtXiLe))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hTCardLe)).trans_eq (by ring)

theorem exists_alternative_exponent (wt : WeightedTensor) (h0 : GlobalSections2) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (exists_iterated_contraction : BoundedSymplecticDiagonalization) (powAct : GaloisTransportOfLieDomains)
    (m0 : FrobeniusNorm) (hK : K) (t1 : HeightSizeComparisons) (t2 : hMulLe17) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (commutatorPreimage_eq : SelfCorrespondencePreservesLeafSpace) (hSecondary3 : ShimuraComponentBounds.DiscriminantOfAdjoin) {S : Scheme2} {D : Datum2} {β c₁ c₂ : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 β)
    (s : PureShimuraBounds2.Setup6.SizeAtMost2 D β) (gatherAt : PureShimuraBounds2.EffectiveBounds3.boundedReductionFamily D β) (pt : PureShimuraBounds2.EffectiveBounds3.boundedIntegralVector D β) (az : PureShimuraBounds2.flagWeightsSatisfy β ((S.C D).ζ 3)) (r1 : (S.C D).r 3 ≤ β) (l1 : c₁ ≤ β)
    (routing_lower_bound : c₂ ≤ β) (radius2 : SmallOrLocalProduct (S.C D) c₁) (sz : HeightBoundedByLocal (S.C D) c₂) : ∃ c ≤ PureShimuraBounds2.A 120 β, LevelOrLocalAlternative (S.C D) c := by
  obtain ⟨κ, k1_2, R, hR, hKRSpec⟩ := exists_finite_conjugate_reps lv overflow_le_bucket_capacity energyBounds minLie map_arithmeticAction2 exists_iterated_contraction m0 t1 t2 (S.C D) exists_model_with_given_periods s gatherAt pt
  obtain ⟨M, M0, hMBound, un⟩ := exists_uniform_level_of_height exists_model_with_given_periods az
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (S.C D).r 3 ^ 2 * c₂ + 4 + M := ⟨_, rfl⟩
  have hWidthBound : W ≤ PureShimuraBounds2.A 99 β := hW.trans_le (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  have la := alternative_of_uniform_level wt h0 f1 powAct m0 hK commutatorPreimage_eq hSecondary3 (W := W) sz M0 un (by
    rw [hW, Fintype.card_fin, Nat.abs_cast, abs_two]
    push_cast
    linarith [Real.log_le_self M.cast_nonneg])
  have := s.1
  have : PureShimuraBounds2.A 99 β ≤ PureShimuraBounds2.A 99 β := le_rfl
  have g1 : (0 + 2) * (3 * (2 * PureShimuraBounds2.A 99 β + 1) ^ 2) ^ (D.n + 1) ≤ PureShimuraBounds2.A 120 β := by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
  replace l1 : c₁ ≤ PureShimuraBounds2.A 99 β := PureShimuraBounds2.Setup6.standardProductBasis l1
  have b1 : 1 ≤ PureShimuraBounds2.A 99 β := PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide)
  generalize PureShimuraBounds2.A 99 β = B at *
  clear hW
  have key : ∀ j a : ℕ, ∃ c ≤ (a + 2) * (3 * (2 * B + 1) ^ 2) ^ j, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : ComplexSubfield) [NumberField k₀] [NumberField k],
      (S.C D).Support2 k₀ y → k₀ ≤ k → (S.C D).Support2 k y' → ∀ b (N : ℕ), D.IsMinimalLie b y → b ≤ D.partner y → D.PrimePowerOrbitLocalSpec b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (Vec2 D.n ℚ) < finrank ℚ b + j → levelPowerOperator D (A ^ c) y y' ∨
        LaurentPoly k (isInertConjugate (coordinateRatio ((S.C D).θ 3 y)) (coordinateRatio ((S.C D).θ 3 y'))) (logRootDiscriminant2 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, hc, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), exponent_arith_bound (g := (3 * (2 * B + 1) ^ 2) ^ j) k1_2 hWidthBound l1 b1 (by positivity) hq he hc,
        fun A A2 y hy y' k₀ k _ _ i₀ levelStepCount i' b N tb lb hCond hN hj => ?_⟩
      clear hc
      obtain ⟨x, w, t, p, Q, countable4, hQ⟩ := hKRSpec y hy b N tb hCond
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases scaleChain : H.Small2 D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, hTU, hSubLe, hMem, hN'⟩ := scaleChain
        obtain ⟨s1, s2, hScaleBound, hScaleAux⟩ := isMinimalLie_sup_of_rationalSlTwoFrame overflow_le_bucket_capacity minLie exists_iterated_contraction tb lb w p hTU hSubLe ne hCond hMem
        refine (ih A A2 y hy y' k₀ k i₀ levelStepCount i' _ _ s1 s2 hScaleAux ?_ (by have := Submodule.finrank_lt_finrank_of_lt hScaleBound; omega)).imp
          (fun ⟨V, M, a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ => ⟨V, M, a1, a2, a3, hMulLeftLe.trans (pow_le_pow_right₀ A1 (by omega)), ack_iterate_bound⟩)
          fun h => localProduct_mono h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have hWLePow : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ levelStepCount i' (((minLie D b y).2 tb).1 x w)
        (PrimeFiltrationFamily.lie_domain_eq_of_admissible w.2 ▸ PrimeFiltrationFamily.mem_own_lie_domain tb.1.1) hQ (fun x' E _ ξ h h' => (radius2 _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left scaleChain)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, hCond, hN.trans (pow_le_pow_right₀ A1 (by omega)), PrimeFiltrationFamily.lie_domain_eq_of_admissible w.2 ▸ h⟩)
          fun h => localProduct_mono h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ add_le_pow_of_le_pows A2 (le_trans (by exact_mod_cast countable4) (pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := hWLePow A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (hWLePow _ p2) (by gcongr) (by positivity) (by positivity)) (add_le_pow_of_le_pows p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (pow_le_pow_mul6 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, hc, key⟩ := key (finrank ℚ (Vec2 D.n ℚ) + 1) 0
  refine ⟨c, le_trans (by rwa [finrank_fin_fun] at hc) g1, fun A A2 y y' k₀ k _ _ i₀ levelStepCount i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (zilber_pink_of_orthogonal_to_both D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ levelStepCount i' ⊥ 1 ⟨PrimeFiltrationFamily.bot_compatible i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(theta_eq_iff_mem_congruence_orbit i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := level_power_operator_arithmetic_action_left lv map_arithmeticAction2 (inv_mem hγ) h
  rwa [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply] at this

open PureShimuraBounds2 ShimuraComponentBounds in
theorem main_of_level_alternative (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (t2 : hMulLe17) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (pt : Ackermann2.IntegralVectorBoundsFromDefinability) : FieldHeightFromDiscriminant := fun hSecondary3 F S p logDetDefect radius2 sz D R sd => by
  have g := p.inducedMap.toMonotoneWithAckermannLowerBound
  have l : F R ≤ hxPolar F R := iterate_mono_count (m := 1) (n := 99) g (by norm_num) R
  have hBoundLe := (lt_growth_self g R).le.trans l
  have n := p.nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by norm_num) sd.1⟩
  obtain ⟨c, hc, h⟩ := exists_alternative_exponent a.wt a.h0 f1 x.lv x.overflow_le_bucket_capacity x.energyBounds x.minLie x.map_arithmeticAction2 y.exists_iterated_contraction y.conj y.m0 y.k y.t1 t2 zilber_pink_of_orthogonal_to_both y.self_correspondence_preserves_leaves hSecondary3 (le_trans sd.1 hBoundLe)
    (Ackermann2.size_at_most_mono (Ackermann2.size_at_most_of_bounded_datum sd) hBoundLe) (PureShimura2.LinearGroup.EffectiveHeightBounds4.cartan_embedding x.overflow_le_bucket_capacity F g p.red D R _ sd le_rfl) (pt F g logDetDefect D R _ sd le_rfl) (flagWeightsSatisfy_mono n.ζ l) (n.r.trans l) l l
    (radius2 D R sd) (sz D R sd)
  have b : 65536 ≤ R := sd.1
  exact h.up _ (hc.trans ((ackIterate_mono (n := 9 * 14) (by norm_num) _).trans ((ackIterate_le_iterate g 14 _).trans
    ((Function.iterate_add_apply F 14 99 R).ge.trans (iterate_le_tower_bound g (by omega))))))
end MixedShimura3.MatrixPresentation
