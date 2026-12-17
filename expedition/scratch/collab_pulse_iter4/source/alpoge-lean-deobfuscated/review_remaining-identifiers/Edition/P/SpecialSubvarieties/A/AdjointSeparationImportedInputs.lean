/- Reading edition
Packages imported field, degree and height inputs, bounds explicit tower constants, proves
subadditivity of logarithmic height and shows a three-term dichotomy between height bounds
and Galois-conjugate special points.
-/

import P.Shimura.R.RelationCoordinatesAndKernelBounds
import P.MixedShimura.T.TowerParameterAssembly
import P.SpecialSubvarieties.C.CoupledHeightInequalityBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Bridge
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MixedShimura3.RelationInput
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (GaloisRelated coordForm IsOptimalAt)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 isInertConjugate LaurentPoly specializationData4 smallAdmissibleCorrespondence hasSmallSubSpecial DiagonalTorsion HasBoundedDuplicationModel IsInertiaOnAlgebraic seq2 ratios_eq_of_proportional proportional_of_coordinate_ratios_eq ratios_eq_of_galois_translate ht_nonneg ht_eq mem_sup_adjoin_range numberField_sup_adjoin_range)
open ZilberPink3 (RelationInput RankPresentation StepFiber)
open ZilberPink3.P (logHeight2 degree_height_of_input input_of_height_bound ratio_heights_le_two_mul logHeight_eq_number_field)
open GrowthBounds (E Le le_E_one_of_Le)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} {B : MixedDatum g} (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲) (C : B.D.ThetaFamilyData) (C' : B.E.ThetaFamilyData)

structure BoundedData (U c c1 level15 : ℕ) {μ : ℕ} (α : Fin μ → ℂ) (ρ : ℂ) (V : Set (B.P r)) : Prop where
  hundred_le_lam : GrowthBounds.ScaleAtLeast65536 U
  le : c1 ≤ c ∧ c ≤ U ∧ Real.log level15 ≤ U ∧ 0 < level15 ∧ (∀ i, (𝒟.α i).degree ≤ U) ∧
    Fintype.card (Fin μ ⊕ (Fin 𝒟.n × Fin (C.r M)) × (Fin 𝒟.n × Fin (C.r M))) ≤ U
  fd : ∃ K : ComplexSubfield, (∀ k : ComplexSubfield, ρ ∈ k → K ≤ k) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ t ∈ K, σ t = t) ∧ CoordinateFieldData 𝒟 C C' K
  ar : RelationInput (fun _ : Unit => ρ) U U
  ne : ∀ p ∈ V, p ∈ B.X r ∧ (stateAt 𝒟.θ (C.θ M)) p ≠ 0
  cf : ∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → (∀ i, σ (α i) = α i) → ∀ q q', GaloisRelated (B.X r) (stateAt 𝒟.θ (C.θ M)) σ q q' → q ∈ V → ¬ IsOptimalAt (B.X r) (stateAt 𝒟.θ (C.θ M)) (toFamily2 M 𝔲) V q →
    q' ∈ V ∧ Siegel2.F.dim (B.X r) (coordForm (stateAt 𝒟.θ (C.θ M))) (toFamily2 M 𝔲 q') = Siegel2.F.dim (B.X r) (coordForm (stateAt 𝒟.θ (C.θ M))) (toFamily2 M 𝔲 q) ∧ ¬ IsOptimalAt (B.X r) (stateAt 𝒟.θ (C.θ M)) (toFamily2 M 𝔲) V q'
  li : ∀ p ∈ MixedShimura2.siegelBlockMatrices g r, ∃ T ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) p, MixedShimura2.Special2.IsPlaneNorm M 𝔲 T ∧ ∀ (k : ComplexSubfield) [NumberField k], seq2 M ∈ k → (∀ i, coordinateRatio (𝒟.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (coordinateRatio (MixedShimura2.co M T) i)) ∧ (HasBoundedDuplicationModel k (coordinateRatio (MixedShimura2.co M T))).ncard ≤ U
  radius2 : ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, U ≤ R' → A ≤ R' → ∀ (T T' : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y y', specializationData4 M T k y → specializationData4 M T' k y' →
    (LaurentPoly k (isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T'))) (ht y / A + A ^ c1) ∨ smallAdmissibleCorrespondence 𝔲 (A ^ c1) T T') ∧
    (LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧
      (T' ∉ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T) ∨ DiagonalTorsion M 𝔲 T' O)) (ht y / A + A ^ c1) ∨ hasSmallSubSpecial 𝔲 (E 170 R') T')
  reduction_input_holds : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : ComplexSubfield) [NumberField k] ξ, ThetaCoordinatesOver C y k ξ → C.Support2 k y' → PureShimura2.H.Small2 B.D y (A ^ c) ∨
    LaurentPoly k (fun O => PureShimura2.H.errorSubspace C y O ∨ (isInertConjugate (coordinateRatio (C.θ 3 y)) (coordinateRatio (C.θ 3 y')) O ∧ y' ∉ PureShimura2.orbitSet (B.D.level2 3) {y})) (ht ξ / A + A ^ c)
  height_step_of_bundles : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : ComplexSubfield) [NumberField k₀] [NumberField k], C'.Support2 k₀ y → k₀ ≤ k → C'.Support2 k y' →
    levelPowerOperator B.E (A ^ c) y y' ∨ LaurentPoly k (isInertConjugate (coordinateRatio (C'.θ 3 y)) (coordinateRatio (C'.θ 3 y'))) (logRootDiscriminant2 k₀ / A + (A + finrank ℚ k) ^ c)
  discriminant_estimate_of_inputs : ∀ y (k : ComplexSubfield) [NumberField k] ξ (t : ℝ), ThetaCoordinatesOver C y k ξ → LaurentPoly k (PureShimura2.H.errorSubspace C y) t → ht ξ ≤ c * (logRootDiscriminant2 k + t + (finrank ℚ k : ℝ) ^ 2)
  assemble_theta_level_estimates : ∀ y ∈ B.D.X, ∀ (k : ComplexSubfield) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k →
    (∀ i, (η i : ℂ) = coordinateRatio (C.θ M y) i) → (∃ ξ, ThetaCoordinatesOver C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ B.D.X, ∀ O : ValuationSubring ℂ,
      O.valuation (level15 : ℂ) = 1 → isInertConjugate (coordinateRatio (C.θ M y)) (coordinateRatio (C.θ M y')) O → isInertConjugate (coordinateRatio (C.θ 3 y)) (coordinateRatio (C.θ 3 y')) O ∧
        (¬ PureShimura2.H.errorSubspace C y O → y' ∈ PureShimura2.orbitSet (B.D.level2 3) {y} → y' ∈ PureShimura2.orbitSet (B.D.level2 M) {y})
  bounded_family_statement_holds : ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (T : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ Siegel2.F.dim (B.X r) (coordForm (stateAt 𝒟.θ (C.θ M))) (toFamily2 M 𝔲 p) = k ∧ smallAdmissibleCorrespondence 𝔲 N s.1 p.1 ∧ levelPowerOperator B.E N (B.flipFirstBlock p) (B.flipFirstBlock s)) →
    (∀ p ∈ T, ∀ q ∈ T, NonzeroScalarProportional ((stateAt 𝒟.θ (C.θ M)) p) ((stateAt 𝒟.θ (C.θ M)) q) → p = q) → U * N ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < T.card →
      ∃ p ∈ T, IsOptimalAt (B.X r) (stateAt 𝒟.θ (C.θ M)) (toFamily2 M 𝔲) V p
  hb : ∀ x ∈ V, ¬ IsOptimalAt (B.X r) (stateAt 𝒟.θ (C.θ M)) (toFamily2 M 𝔲) V x → ∀ (k k₁ : ComplexSubfield) [NumberField k] [NumberField k₁] (α' : Fin μ → k)
    (ω : Fin (C.r M) × Fin (C.r M) → k), (∀ i, (α' i : ℂ) = α i) → (∀ i, (ω i : ℂ) = coordinateRatio (C.θ M x.2) i) → ∀ y (t : ℝ), 0 ≤ t → seq2 M ∈ k →
      (∀ i, coordinateRatio (𝒟.θ x.1) i ∈ k) → specializationData4 M x.1 k₁ y → MixedShimura2.Special2.IsPlaneNorm M 𝔲 x.1 → LaurentPoly k (DiagonalTorsion M 𝔲 x.1) t →
        ht y ≤ U * (logRootDiscriminant2 k + t + finrank ℚ k + (ht α' + ht ω))

theorem level2 {U c β : ℕ} (hContains4 : GrowthBounds.ScaleAtLeast65536 U) (h1 : c ≤ U) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) : β ^ 2 ≤ E 1 U ∧
    (β ^ 2) ^ c ≤ E 1 U ∧ 2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧ U + 1 ≤ E 1 U := by
  subst hβ
  have h5 := le_refl U
  refine ⟨le_E_one_of_Le hContains4 ?_, le_E_one_of_Le hContains4 ?_, le_E_one_of_Le hContains4 ?_, le_E_one_of_Le hContains4 ?_, le_E_one_of_Le hContains4 ?_⟩ <;>
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (apply Le.of_nat2; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

theorem logHeight_mul_le5 (h0 : MixedShimura2.Special2.GlobalSections2) {k : ComplexSubfield} [NumberField k] {x y : ℂ} (a : x ∈ k) (b : y ∈ k) : logHeight2 (x * y) ≤ logHeight2 x + logHeight2 y := by
  have e := logHeight_eq_number_field h0 k (⟨x, a⟩ * ⟨y, b⟩)
  rw [show logHeight2 (x * y) = _ from e, show logHeight2 x = _ from logHeight_eq_number_field h0 k ⟨x, a⟩, show logHeight2 y = _ from logHeight_eq_number_field h0 k ⟨y, b⟩, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem discrRootHeight_nonneg (k : ComplexSubfield) [NumberField k] : 0 ≤ logRootDiscriminant2 k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)

variable {𝒟 C C'}
set_option maxHeartbeats 800000 in
attribute [local irreducible] GrowthBounds.E in
theorem relationInput_bound_or_exists_galoisRelated_small (a : OptimalSubvarietyInputs) {U c c1 level15 μ d : ℕ} {α : Fin μ → ℂ} {ρ : ℂ} {V : Set (B.P r)} (J : BoundedData 𝒟 C C' U c c1 level15 α ρ V) {H t : ℝ} {p : B.P r}
    (hp : p ∈ V) (A1 : RelationInput α d H) (A2 : RelationInput (Sum.elim α (coordinateRatio ((stateAt 𝒟.θ (C.θ M)) p))) d t) (hNotRegular : ¬ IsOptimalAt (B.X r) (stateAt 𝒟.θ (C.θ M)) (toFamily2 M 𝔲) V p) :
    RelationInput (Sum.elim α (coordinateRatio ((stateAt 𝒟.θ (C.θ M)) p))) d ((d + H + 2) ^ E 1 (E 1 U)) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ i, σ (α i) = α i) ∧
      GaloisRelated (B.X r) (stateAt 𝒟.θ (C.θ M)) σ p p' ∧ (hasSmallSubSpecial 𝔲 (E 170 (E 1 U)) p'.1 ∨ PureShimura2.H.Small2 B.D p'.2 (E 1 U : ℕ)) := by
  classical
  obtain ⟨hContains4, ⟨l1, cLift, hSubLe, hNonneg, hMem, hDefinable⟩, ⟨K, label, boundedForms, F⟩, hRhoSpec, ne, cf, li, radius2, reduction_input_holds, height_step_of_bundles, discriminant_estimate_of_inputs, assemble_theta_level_estimates, bounded_family_statement_holds, hb⟩ := J
  have A := Siegel2.ValuationGaloisDescent.isAut_of a.G.f.fieldTag
  have h0 := a.h0
  obtain ⟨q0, hBetaSq3, cartanForm_map_one, hQAux, hUSuccLeQ⟩ := level2 hContains4 cLift rfl
  have bQ := hContains4.E 1
  generalize E 1 U = Q at *
  have hOneLeU : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hContains4)
  obtain ⟨β, hβ, q0, hBetaSq3, cartanForm_map_one⟩ : ∃ β : ℝ, β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4 ∧ (β * 2 ^ 0) ^ 2 ≤ Q ∧ ((β * 2 ^ 0) ^ 2) ^ c ≤ Q ∧
      2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ Q :=
    ⟨_, rfl, by rw [pow_zero, mul_one]; exact_mod_cast q0, by rw [pow_zero, mul_one]; exact_mod_cast hBetaSq3, by exact_mod_cast cartanForm_map_one⟩
  have hTwoLeBeta : 2 ≤ β := by
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 1 + U + U ^ 3 * (1 + 4 * U) by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have hTwoLeBetaSq : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith only [hTwoLeBeta]
  have hRadiusBound := radius2 _ hTwoLeBetaSq Q (by omega) q0
  have lL := Real.log_natCast_nonneg level15
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have hWNonneg : 0 ≤ W := by rw [hW]; positivity
  rw [← hW] at cartanForm_map_one
  refine or_iff_not_imp_right.2 fun hNotRight => ?_
  obtain ⟨pm, p0⟩ := ne p hp
  obtain ⟨T, hTMem, nm, hn⟩ := li p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have hXMem : x ∈ B.X r := ⟨hTMem.1, ex ▸ pm.2⟩
  have hRefl : ∀ {κ : Type} (v : κ → ℂ), NonzeroScalarProportional v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have hThetaRelation : NonzeroScalarProportional ((stateAt 𝒟.θ (C.θ M)) p) ((stateAt 𝒟.θ (C.θ M)) x) := proportional_product2 ((𝒟.sep _ pm.1 _ hTMem.1).2 (MixedShimura2.mem_orbit_hull _ hTMem)) (ex ▸ hRefl _)
  obtain ⟨hXSpec, -, hXAux⟩ := cf (RingEquiv.refl ℂ) rfl (fun _ => rfl) p x ⟨pm, hXMem, hThetaRelation⟩ hp hNotRegular
  let a' : Option (Fin μ) → ℂ := fun o => o.elim ρ α
  have hConjugateSpec : ∀ (σ : ℂ ≃+* ℂ) x', (∀ o, σ (a' o) = a' o) → GaloisRelated (B.X r) (stateAt 𝒟.θ (C.θ M)) σ x x' →
      ¬ hasSmallSubSpecial 𝔲 (E 170 Q) x'.1 ∧ ¬ PureShimura2.H.Small2 B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c) := fun σ x' s powAct => not_or.1 fun u =>
    hNotRight ⟨σ, x', fun i => s (some i), ⟨pm, powAct.2.1, proportional_of_coordinate_ratios_eq (fun z => p0 (funext fun i => by simpa using congrFun z i))
      (by rw [ratios_eq_of_galois_translate powAct, ratios_eq_of_proportional hThetaRelation]; ext i; simp [coordinateRatio])⟩, u.imp_right fun ⟨U, Y, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2, hPeriod3⟩ => ⟨U, Y, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2, hPeriod3.trans hBetaSq3⟩⟩
  obtain ⟨hIdentitySpec, hIdentityExclusion⟩ := hConjugateSpec (RingEquiv.refl ℂ) x (fun _ => rfl) ⟨hXMem, hXMem, hRefl _⟩
  clear hNotRight
  obtain ⟨dg, -, -⟩ := degree_height_of_input h0 A2
  obtain ⟨-, Ha, H0⟩ := degree_height_of_input h0 A1
  obtain ⟨hRhoAux, hRhoAux15, -⟩ := degree_height_of_input h0 hRhoSpec
  rw [← ratios_eq_of_proportional hThetaRelation] at dg ⊢
  have hHeightAUpper : ∀ o, logHeight2 (a' o) ≤ H + U := by
    rintro (_ | i)
    exacts [(hRhoAux15 ()).trans (le_add_of_nonneg_left H0), (Ha i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))]
  let ξ := Sum.elim a' (coordinateRatio ((stateAt 𝒟.θ (C.θ M)) x))
  have nb : NumberField (⊥ : ComplexSubfield) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, hFinrankKLe⟩ : ∃ (k : ComplexSubfield) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧ finrank ℚ k ≤ U * d := by
    obtain ⟨k₀, _, d0, m0⟩ := hRhoAux.elim dg
    have hXiMem : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, numberField_sup_adjoin_range ⊥ fun i => Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base k₀ (hXiMem i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hXiMem)))).trans d0⟩
  have hFixBot : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → IsInertiaOnAlgebraic O σ → ∀ a ∈ (⊥ : ComplexSubfield), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ mem_sup_adjoin_range ⊥ ξ i
  replace label := label k (mk (.inl none))
  obtain ⟨m1, hMAux⟩ := F.mem_hom_iff_intertwines a hXMem label fun i => mk (.inr i)
  obtain ⟨hCoordsAlgebraic, hCardLe68⟩ := hn k (label F.z) m1
  replace hCoordsAlgebraic : ∀ i, IsAlgebraic ℚ (combinedThetaRatios 𝒟 C C' x i) := Sum.rec hCoordsAlgebraic fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, hMAux i⟩ : k))
  obtain ⟨k₁, _, hKLeExtension, hCoordsMemExtension, hCardLe68, hExtensionSpec⟩ : ∃ (k₁ : ComplexSubfield) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, combinedThetaRatios 𝒟 C C' x i ∈ k₁) ∧
      (HasBoundedDuplicationModel k (combinedThetaRatios 𝒟 C C' x)).ncard ≤ U ∧ finrank ℚ k₁ ≤ U * finrank ℚ k := by
    have := numberField_sup_adjoin_range k hCoordsAlgebraic
    have u : (HasBoundedDuplicationModel k (combinedThetaRatios 𝒟 C C' x)).ncard ≤ U := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (hMAux i)).trans (s' _ (hMAux i)).symm))
      (MixedShimura2.Special2.orbit_finite_and_card_le_finrank k _ fun i => mem_sup_adjoin_range k (combinedThetaRatios 𝒟 C C' x) (Sum.inl i)).1).trans hCardLe68
    exact ⟨_, this, le_sup_left, mem_sup_adjoin_range k _, u, MixedShimura2.Special2.finrank_sup_adjoin_le_of_orbit_bound A k hCoordsAlgebraic u⟩
  obtain ⟨y, periodPoints2⟩ : ∃ y, specializationData4 M x.1 k₁ y := ⟨_, (F.periodPoints2 hXMem (label.trans hKLeExtension) hCoordsMemExtension).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = coordinateRatio (C.θ M x.2) i := ⟨fun i => ⟨_, hMAux (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, hZMem, hZEq⟩, lv⟩ := assemble_theta_level_estimates _ hXMem.2 k ω (label F.hDetNe22) (label F.hZetaMem11) hω
  obtain ⟨hOrbitFinite, hOrbitCardLe⟩ := MixedShimura2.Special2.orbit_finite_and_card_le_finrank ⊥ k mk
  obtain ⟨𝒮, hCoeSDiff, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = HasBoundedDuplicationModel ⊥ ξ \ {ξ} ∧ 𝒮.card ≤ finrank ℚ k := ⟨hOrbitFinite.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ hOrbitFinite.diff]; exact (Set.ncard_le_ncard Set.diff_subset hOrbitFinite).trans hOrbitCardLe⟩
  have hFinrankPos : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, hFinrankLePow, hPowLeTwiceFinrank⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := MixedShimura2.Special2.exists_dyadic_scale_sum_le 𝒮 (fun i baseHom2 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧ GaloisRelated (B.X r) (stateAt 𝒟.θ (C.θ M)) σ x x') ∧
      Sum.elim a' (coordinateRatio ((stateAt 𝒟.θ (C.θ M)) x')) = baseHom2 ∧
      smallAdmissibleCorrespondence 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ levelPowerOperator B.E (((β * 2 ^ i) ^ 2) ^ c) (B.flipFirstBlock x') (B.flipFirstBlock x)) |(U : ℝ)| β I (by linarith)
    (abs_nonneg _) (fun i s _ hS => by
      have hTwoLe19 : 2 ≤ β * 2 ^ i := hTwoLeBeta.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun u hu u' hu' e => by
        obtain ⟨_, -, rfl, -⟩ := hS u hu
        obtain ⟨_, -, rfl, -⟩ := hS u' hu'
        exact congrArg _ e]
      refine card_image_le_of_large_finset hTwoLe19 (fun f => bounded_family_statement_holds x hXMem (Siegel2.F.dim (B.X r) (coordForm (stateAt 𝒟.θ (C.θ M))) (toFamily2 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans hTwoLe19)))) _ (Finset.forall_mem_image.2 fun t ht => ?_)
      obtain ⟨x', ⟨σ, hσ, powAct⟩, rfl, nb⟩ := hS t ht
      obtain ⟨v1, v2, v3⟩ := cf σ (hσ none) (fun i => hσ (some i)) x x' powAct hXSpec hXAux
      exact ⟨x', ⟨v1, v2, nb⟩, v3, rfl⟩)
    ((Nat.cast_le.2 cS).trans (hFinrankLePow.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  rw [Nat.abs_cast] at sj
  have hYBound := ht_nonneg y
  have z0 := ht_nonneg z
  have hFieldBound := discrRootHeight_nonneg k
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have hYNonneg : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + logRootDiscriminant2 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + logRootDiscriminant2 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s hWidthBound hExponentBound hShiftBound => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right hWidthBound (sq_nonneg _)) ((dyadic_scale_power_bounds hTwoLeBeta hPowLeTwiceFinrank u v).2.2.2 s hExponentBound hShiftBound)
  have hLeSpecial := fun i u c' v w hWidthBound => le i u c' v w 0 hWidthBound le_rfl (sq_nonneg _)
  simp only [add_zero] at hLeSpecial
  obtain ⟨heightScale, hl⟩ : ∃ heightScale, heightScale = 3 * (H + U) + 1 := ⟨_, rfl⟩
  have e1 := MixedShimura2.Special2.IsUniformizerLike.field_invariant_le_log_sum_of_local_weights a.G.f.fieldTag ⊥ 1 one_pos hFixBot _ ξ k 𝒮
    (fun t => heightScale + U ^ 3 * ((ht y + ht z + logRootDiscriminant2 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log level15 + Y))) hk hCoeSDiff fun baseHom2 h' k' _ hFieldInput hFieldAux => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := hCoeSDiff.le h'
      obtain ⟨hIndexLower, hIndexUpper⟩ := hj fun i => σ₀ (ξ i)
      show LaurentPoly k' _ (heightScale + U ^ 3 * ((ht y + ht z + logRootDiscriminant2 k) * (1 / (β * 2 ^ j fun i => σ₀ (ξ i)) ^ 2) + (Real.log level15 + Y)))
      generalize j _ = i at hIndexLower hIndexUpper ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (MixedShimura2.Special2.place_bound_of_conjugate_ne a.wt h0 k' (hFieldInput (mk (.inl o))) (hFieldAux (.inl o)) ho (hHeightAUpper o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (MixedShimura2.Special2.conjugate_place_bound_of_orbit_card A a.wt ⊥ k k' hk one_pos hFixBot hCoordsAlgebraic hCardLe68 s0 hFieldInput hFieldAux
        (t := (ht y + ht z + logRootDiscriminant2 k) * (1 / (β * 2 ^ i) ^ 2) + (Real.log level15 + Y)) (by positivity) fun σ hSigmaFixBot s2 k₃ _ hFieldSpec hFieldBound2 hMul => ?_).mono
        (fun _ u => u) (add_le_add (by rw [Nat.cast_one, Real.log_one, hl]; positivity) le_rfl)
      have hSigmaFixA : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      have s1 := boundedForms σ (hSigmaFixA none)
      obtain ⟨x', powAct, e⟩ := F.powAct a s1 hXMem
      have e' : Sum.elim a' (coordinateRatio ((stateAt 𝒟.θ (C.θ M)) x')) = fun i => σ₀ (ξ i) :=
        funext (Sum.rec (fun o => (fx o).symm) fun i => (congrFun (ratios_eq_of_galois_translate powAct) i).trans (s2 (.inr i)))
      obtain ⟨p1, r1⟩ := F.periodPoints2 hXMem (label.trans hFieldSpec) hFieldBound2
      obtain ⟨p2, r2⟩ := F.periodPoints2 powAct.2.1 (label.trans hFieldSpec) (e ▸ hMul)
      have hy := (ht_eq h0 fun i => (p1.2.2 i).trans (periodPoints2.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + logRootDiscriminant2 k by linarith only [z0, hFieldBound])
      have hz := (ht_eq h0 fun i => (r1.2 i).trans (hZMem.2 i).symm).trans_le (show ht z ≤ ht y + ht z + logRootDiscriminant2 k by linarith only [hYBound, hFieldBound])
      have A2 := (dyadic_scale_power_bounds hTwoLeBeta hPowLeTwiceFinrank hIndexLower l1).2.1.trans' hTwoLeBeta
      rw [← e]
      rcases hIndexUpper with rfl | hPolar
      · by_cases o : x'.1 ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) x.1)
        · refine MixedShimura2.Special2.LaurentPoly.mono (valuation_bound_add_log a.wt hNonneg ((reduction_input_holds _ hTwoLeBetaSq _ _ k₃ _ r1 r2.1).resolve_left hIdentityExclusion) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨inertConj_comp m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.snd_not_mem_orbit_of_theta_ratios_ne hXMem powAct.2.1 (fun w => ne (e'.symm.trans (congrArg (Sum.elim a') w))) o
                ((lv _ powAct.2.1.2 O v (inertConj_comp m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith only [hLeSpecial 0 hIndexLower _ le_rfl _ hz]
        · exact ((hRadiusBound _ _ k₃ _ _ p1 p2).2.resolve_right (hConjugateSpec _ _ hSigmaFixA powAct).1).mono (fun O m => ⟨inertConj_comp m .inl, .inl o⟩)
            (by linarith only [lL, hLeSpecial 0 hIndexLower _ l1 _ hy])
      rcases (radius2 _ A2 (U + ⌈(β * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))
        _ _ k₃ _ _ p1 p2).1 with w | ⟨𝔮, N₁, hWidthBound, w⟩
      · exact w.mono (fun O m => inertConj_comp m .inl) (by linarith only [lL, hLeSpecial i hIndexLower _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, hFieldTransfer, hTransferAux⟩ := exists_conjugate_field_bounded σ hk (k₃ := k₃) (fun t u => (hSigmaFixBot t u).symm ▸ bot_le (a := k₃) u)
        (Sum.rec (fun o => Set.mem_of_eq_of_mem (hSigmaFixA o) (hFieldSpec (mk (.inl o)))) fun i => hMul (.inr (.inl i)))
      rcases height_step_of_bundles _ A2 _ _ k₀ (k ⊔ k₀) ⟨flip_mem_domain powAct.2.1, inferInstance, s1 _ F.hZetaThreeMem ▸ hFieldTransfer _ (label F.hZetaThreeMem), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.hCompat7 s1 powAct) (s, t)) (hFieldTransfer _ (hMAux (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨flip_mem_domain hXMem, inferInstance,
          le_sup_left (a := k) (label F.hZetaThreeMem), fun s t => le_sup_left (a := k) (hMAux (.inr (.inr (.inr (s, t)))))⟩ with v | v
      · exact (hPolar ⟨x', ⟨σ, hSigmaFixA, powAct⟩, e', ⟨𝔮, N₁, hWidthBound.trans (dyadic_scale_power_bounds hTwoLeBeta hPowLeTwiceFinrank hIndexLower l1).2.2.1, w⟩, v⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le hFieldSpec hTransferAux)).1 v).mono (fun O m => inertConj_symm (inertConj_comp m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith only [lL, le i hIndexLower _ le_rfl (logRootDiscriminant2 k₀) _ (by linarith only [f1, hYBound, z0]) (Nat.cast_nonneg _) f2])
  have hSumLe : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + logRootDiscriminant2 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + logRootDiscriminant2 k) / β + Y :=
    fun c' v u w => (hLeSpecial 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (two_pos.trans_le hTwoLeBeta) (dyadic_scale_power_bounds hTwoLeBeta hPowLeTwiceFinrank (Nat.zero_le _) v).2.1) le_rfl)
  have hBetaPos := two_pos.trans_le hTwoLeBeta
  have e2 := (discriminant_estimate_of_inputs _ k z _ hZMem (((reduction_input_holds _ hTwoLeBetaSq _ _ k z hZMem hZMem.1).resolve_left hIdentityExclusion).mono (fun _ => .inl)
    (hSumLe _ le_rfl _ (by linarith only [hYBound, hFieldBound])))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cLift) (by positivity))
  have hHeightBound := hb x hXSpec hXAux k k₁ (fun i => ⟨α i, mk (.inl (some i))⟩) ω (fun _ => rfl) hω y (U * ((ht y + ht z + logRootDiscriminant2 k) / β + Y)) (by positivity) (label F.z) m1 periodPoints2 nm
    (((a.wt k).2.2.2 k₁ _ _ U hKLeExtension).2 hExtensionSpec (((hRadiusBound _ _ k₁ y y periodPoints2 periodPoints2).2.resolve_right hIdentitySpec).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, .inr u⟩) (hSumLe _ l1 _ (by linarith only [z0, hFieldBound]))))
  have ha : ht (k := k) (fun i => ⟨α i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (ht_eq h0 fun i => (b i).symm).trans_le c
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  rw [hl] at e1
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have hUSuccLeQReal : (U : ℝ) + 1 ≤ Q := by exact_mod_cast hUSuccLeQ
  obtain ⟨hFirstEstimate, hSecondEstimate⟩ := le_mul_pow_of_coupled_ineqs (X := d + H + 2) hYBound z0 hFieldBound hOneLeU hWNonneg H0 (Nat.cast_nonneg _) (Nat.cast_le.2 cS) (Nat.one_le_cast.2 hFinrankPos)
    (le_trans (by exact_mod_cast hFinrankKLe) (mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ _ by linarith only [H0]) (Nat.cast_nonneg U)))
    (by linarith only [d0]) hSubLe (by
      rw [Nat.cast_one, Real.log_one, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_right zero_le_two (Real.log_two_lt_d9.le.trans (by norm_num))) ha hY hβ sj cartanForm_map_one hQAux hUSuccLeQReal e1 e2
    (hZEq.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cLift) (by positivity))) hHeightBound
  have hTwoLe19 : (2 : ℝ) ≤ d + H + 2 := by linarith only [d0, H0]
  have hHLeX : H ≤ d + H + 2 := by linarith only [d0]
  generalize d + H + 2 = X at hTwoLe19 hHLeX hFirstEstimate hSecondEstimate ⊢
  have hOneLeQ : (1 : ℝ) ≤ Q := by linarith only [hUSuccLeQReal, hOneLeU]
  have hXLePow : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith only [hTwoLe19]) hOneLeQ).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeQ (by linarith only [hTwoLe19])) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨n1, neg_one_zpow_mul_self3⟩ := MixedShimura2.Special2.monomial_degree_height_bound h0 𝒟.α (x := Siegel2.F.embed2 (MixedShimura2.co M) (none, cc none) x.1) ⟨k₁, inferInstance, le_rfl, fun i => hCoordsMemExtension (.inl (i, _))⟩
    (fun i => ((degree_height_of_input h0 ⟨k₁, inferInstance, y, le_rfl, periodPoints2.2.2, hFirstEstimate⟩).2.1 (i, _) :)) (hYBound.trans hFirstEstimate) hMem
  have hSubLe7 := ratio_heights_le_two_mul h0 n1 neg_one_zpow_mul_self3
  rw [MixedShimura2.Special2.ratio_monomial_eq_of_orthogonal 𝒟 (ZilberPink3.P.proportional_normalized n0)] at hSubLe7
  have hPeriod2 := (degree_height_of_input h0 ⟨k, inferInstance, ω, le_rfl, hω, hSecondEstimate⟩).2.1
  have hCombinedBound := hYBound.trans hFirstEstimate
  have hPeriod3 := mul_le_mul_of_nonneg_right hUSuccLeQReal hCombinedBound
  have hLeQMul := le_mul_of_one_le_left hCombinedBound hOneLeQ
  obtain ⟨k₂, n₂, w, hWitnessMem, hWitnessBound, hWitnessSpec⟩ := input_of_height_bound h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    · exact (Ha i).trans (by linarith only [hHLeX, hXLePow, hLeQMul, hCombinedBound])
    · exact (congrArg logHeight2 (mul_div_mul_comm _ _ _ _)).trans_le ((logHeight_mul_le5 h0 (m1 (i.1.1, i.2.1)) (hMAux (.inr (.inl (i.1.2, i.2.2))))).trans
        ((add_le_add (hSubLe7 _) (hPeriod2 (i.1.2, i.2.2))).trans (by linarith only [hPeriod3, hCombinedBound])))) (by positivity) (by omega)
  exact ⟨k₂, n₂, w, hWitnessMem, hWitnessBound, hWitnessSpec.trans (ZilberPink3.P.discriminant_estimates_le_bound bQ hTwoLe19 (by linarith only [hOneLeQ]))⟩
end ShimuraComponentBounds.Bridge
