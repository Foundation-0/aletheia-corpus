/- Reading edition
Combines bounded equations for families, theta coordinate comparisons, and a common
coefficient field to construct polynomial maps to a principal congruence model.
-/

import P.SpecialPoints.P.ProjectiveModelTransportAndReplacement
import P.SpecialPoints.C.CompatibleProjectiveModelPairs

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.ProjectiveModelReduction.CongruenceCountingBounds
open PureShimura2 PureShimuraBounds2.K PureShimuraBounds2.U.isDefinedAtLevel Closure3 ThetaEval U.CoordPolynomial MvPolynomial
attribute [local irreducible] A

theorem hOrderAux {σ : Type} {P : MvPolynomial σ ℂ} {x y : ℕ} (p : productCoeff x P) (l : x ≤ y) : productCoeff y P := ⟨p.1.trans l, fun i => bounded_polynomial_root_mono (p.2 i) l⟩
section
variable {D : Datum2} {M k r j N m c : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (IntGL D.n)}
theorem model_reduction_of_scaled_pair_bounds (g2 : scaledPairBoundTransfer) (hInversePoly : boundedProjectiveInversePolynomials) (hGenerator4 : commonModelFieldGenerator) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R : ℕ} (b : ScaleAtLeast65536 R) {ι : Type} {_ : Fintype ι} {Z : Vec2 D.n ℝ → ι → ℂ}
    {η : Vec2 D.n ℝ → Fin m → ℂ} {r' l n : ℕ} {thetas : Fin r' → Frame2 D.L D.y₀ → ℂ} {θ' : Fin n → Frame2 D.L D.y₀ → ℂ} {thetaLin a ζ ζ₁}
    (d1 : coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading 20) (scaledThetaPairs D.X η Z)) (ch : ThetaCoordinateChange D η thetas thetaLin 1 l a) (alpha_add_three_le_two_pow_I_two : IsAdmissible14 D.X η fun y => evalFamily4 a (η y)) (one_le_second_constant : IsAdmissible14 D.X Z thetaLin) (x : FunctionalTranscendence.ThetaCoordinateChange D)
    (li : AnalyticOnNhd ℂ (fun v => η (x.pt v)) x.Ω ∧ hasLocalProjectiveInverse x.Ω (fun v => η (x.pt v)) ∧ hasAnalyticFiberTransitions x.Ω fun v => η (x.pt v))
    (d2 : coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading 20) (· ∈ natSmulCancels D.X fun y => evalFamily4 a (η y))) (n1 : m ≤ (scaleOfGrowthBound g b).affineLineGrading 20) (neg_one_zpow_mul_self3 : Fintype.card ι ≤ (scaleOfGrowthBound g b).affineLineGrading 20)
    (hSubLe7 : l ≤ (scaleOfGrowthBound g b).affineLineGrading 20) (mG : ProjectiveModel2 D.L D.y₀ thetas Γ ((scaleOfGrowthBound g b).affineLineGrading 20) ζ) (f : Fin n ≃ ι) (hModel20 : ProjectiveModel2 D.L D.y₀ θ' (D.level2 M) ((scaleOfGrowthBound g b).affineLineGrading 20) ζ₁)
    (hThetaAgree : ∀ y ∈ D.X, cone2 D.L D.y₀ θ' {y} = natSmulCancels {y} fun x => Z x ∘ f) : ExplicitAbc D.L D.y₀ thetas Γ M ((scaleOfGrowthBound g b).affineLineGrading 40) := by
  have e1 : A 1 ((scaleOfGrowthBound g b).affineLineGrading 20) ≤ (scaleOfGrowthBound g b).affineLineGrading 25 := (ack_iterate_le g b 20 1 le_rfl).trans (scaleOfGrowthBound g b).up
  have e2 : A 90 ((scaleOfGrowthBound g b).affineLineGrading 25) ≤ (scaleOfGrowthBound g b).affineLineGrading 35 := (ack_iterate_le g b 25 10 le_rfl).trans (scaleOfGrowthBound g b).up
  have e3 : A 9 ((scaleOfGrowthBound g b).affineLineGrading 35) ≤ (scaleOfGrowthBound g b).affineLineGrading 36 := (ack_iterate_le g b 35 1 le_rfl).trans (scaleOfGrowthBound g b).up
  have eventually_chart_bound : A 20 ((scaleOfGrowthBound g b).affineLineGrading 36) ≤ (scaleOfGrowthBound g b).affineLineGrading 39 := (ack_iterate_le g b 36 3 le_rfl).trans (scaleOfGrowthBound g b).up
  have hScaleStep : A 9 ((scaleOfGrowthBound g b).affineLineGrading 39) ≤ (scaleOfGrowthBound g b).affineLineGrading 40 := (ack_iterate_le g b 39 1 le_rfl).trans (scaleOfGrowthBound g b).up
  have : levelPowerOperator (scaleOfGrowthBound g b) m 20 := ⟨n1⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card ι) 20 := ⟨neg_one_zpow_mul_self3⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) l 20 := ⟨hSubLe7⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) r' 20 := ⟨mG.card⟩
  obtain ⟨a', x1, hA⟩ := bounded_representative_of_chart_data x li.1 li.2.1 li.2.2 ch.hom.1 ch.hom.2 alpha_add_three_le_two_pow_I_two ((scaleOfGrowthBound g b).exists_model_with_given_periods 25) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _)
    (P.predicate_bound_mono (consequence_of_common_and_shared ((scaleOfGrowthBound g b).exists_model_with_given_periods 20) (le_affineLineGrading_of_le _ _ _) neg_one_zpow_mul_self3 d1) e1) (P.predicate_bound_mono d2 (scaleOfGrowthBound g b).up)
  have d3 := hInversePoly _ ι (Fin r') D.X Z thetaLin _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 36) (le_affineLineGrading_of_le _ _ _) (P.predicate_bound_mono (g2 D (Fin m) ι r' η thetas thetaLin 1 l a' Z _ ⟨ch.cone,
    ⟨one_pos, fun m => (x1 m).1⟩, fun y u => G.projectively_equivalent_trans (ch.par y u) (hA y u), ch.inv⟩ ((scaleOfGrowthBound g b).exists_model_with_given_periods 35) (le_affineLineGrading_of_le _ _ _) (fun m => hOrderAux (x1 m).2 e2)
    (P.predicate_bound_mono d1 (scaleOfGrowthBound g b).up)) e3) one_le_second_constant
  obtain ⟨ξ, hXi, hXiAux⟩ := hGenerator4 _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 39)
  refine ⟨n, θ', ξ, {P | (∀ i, productCoeff ((scaleOfGrowthBound g b).affineLineGrading 39) (P i)) ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, evalFamily4 P (t • thetaLin y) = t' • (Z y ∘ f)},
    projective_model_mono (hXiAux _ _ _ _ _ _ _ (projective_model_mono mG (scaleOfGrowthBound g b).up)) hScaleStep, congruence_model_iff_imported_model.1 (projective_model_mono (hXiAux _ _ _ _ _ _ _ (projective_model_mono hModel20 (scaleOfGrowthBound g b).up)) hScaleStep),
    fun P h i => ⟨hOrderAux (h.1 i) (scaleOfGrowthBound g b).up, fun d => hXi _ ((h.1 i).2 d)⟩, fun y u x v => ?_⟩
  obtain ⟨z, rfl : z = y, t, t0, rfl⟩ := (ch.cone y u).le v
  obtain ⟨P, p1, p2, hP⟩ := d3 _ ⟨z, u, t, t0, rfl⟩
  exact ⟨fun P h => (h.2 z u t t0).elim fun t' e => (eq_or_ne t' 0).imp (fun o => by rw [e, o, zero_smul]) fun o => (hThetaAgree z u).ge ⟨z, rfl, t', o, e⟩,
    P ∘ f, ⟨fun i => hOrderAux (p1 _) eventually_chart_bound, fun y u t o => by
      obtain ⟨t', e⟩ := hP y u t o
      exact ⟨t', funext fun i => congrFun e (f i)⟩⟩,
    fun h => p2 (funext (f.surjective.forall.2 fun i => congrFun h i))⟩
variable (M0 : 0 < M) (hCubeMul : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : HasLocalProductExpansion.LaurentPoly D M θ k)
include M0 hCubeMul B wt
theorem exists_augmented_projective_model (hFlatRep : AugmentedCoordinateModelBound) (re : GramDeterminantAndGenerationBounds) (hFinMod : ProjectiveModelOfCoordinates) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.level2 M ≤ D.level2 1) (z : ScaleAtLeast65536 c) (l : r + 1 + 0 ≤ c) (l' : k ≤ c)
    (redMap : coeffBound2 c (· ∈ natSmulCancels D.X θ)) : ∃ (n : ℕ) (f : Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin 0)) (θ' : Fin n → Frame2 D.L D.y₀ → ℂ) (ζ : ℂ),
      ProjectiveModel2 D.L D.y₀ θ' (D.level2 M) (A 20 (A 1 c)) ζ ∧ ∀ y ∈ D.X, cone2 D.L D.y₀ θ' {y} = natSmulCancels {y} fun x => augmentedCoords 𝒯 1 (θ x) Fin.elim0 ∘ f := by
  obtain ⟨c2, p2, hC⟩ := ThetaEval.CongruenceCountingBounds.triv (D := D) (M := M) (k := k) (j := 1) (θ := θ) z
  have hAckLarge : 65536 ≤ A 1 c := Nat.le_trans z (ThetaEval.CongruenceCountingBounds.lA2 c)
  obtain ⟨ζ, hFinMod⟩ := hFinMod (A 1 c) hAckLarge
  obtain ⟨n, l₂, ⟨e⟩⟩ := ThetaEval.CongruenceCountingBounds.exists_bounded_augmented_index (𝒯 := 𝒯) (j := 1) (m := 0) z l l'
  obtain ⟨θ', hModel20, hThetaAgree⟩ := @hFinMod D (D.level2 M) le (k * (1 + 1)) _ (_) (fun y => augmentedCoords 𝒯 1 (θ y) Fin.elim0) n e (Nat.mul_pos wt.1 two_pos) l₂
    (hFlatRep D M k r θ 𝒯 M0 hCubeMul B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 _ c one_pos z l redMap p2 c2 hC)
    (re D M k r θ 𝒯 M0 hCubeMul B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 one_pos c2)
  exact ⟨n, e, θ', ζ, hModel20, hThetaAgree⟩
theorem cast_val_of_dvd (aevalTower_aeval_scaled : SeparatingFormsExist) (sh : separatingBasisConstruction) {F : ℕ → ℕ} {R R' : ℕ} (Q : ThetaCoordinateBounds.BoundedFormData F D R) (h : R ≤ R') (v : SubdataAndModularForms.GradingRep D Γ R') (le : Γ ≤ D.level2 M)
    (i0 : Γ.relIndex (D.level2 M) ≠ 0) (z : ScaleAtLeast65536 c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.domainComplexDimension D, ∃ (u : _ → Fin (Γ.relIndex (D.level2 M)) → Fin m → ℂ), ∃ o,
      ApproximableFamily D M (k * j) u Γ o ∧ IntegralBasisChange D Γ (k * j) (u · o) :=
  sh D M (k * j) _ Γ le hCubeMul i0 (fun n f => Q.dim R' h Γ _ n f v)
    (aevalTower_aeval_scaled D M k r θ 𝒯 M0 hCubeMul B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (aevalTower_aeval_scaled : SeparatingFormsExist) (hFlatRep : AugmentedCoordinateModelBound) (re : GramDeterminantAndGenerationBounds) (hFinMod : ProjectiveModelOfCoordinates) (sh : separatingBasisConstruction) (scaleChain : boundedFamilyEquationReplacement) (hChartInverse : basisChartInverseConditions) (hThetaCompare : linearThetaCoordinateComparison) (g1 : scaledPairBoundFromFamilyEquation) (g2 : scaledPairBoundTransfer)
    (hInversePoly : boundedProjectiveInversePolynomials) (hGenerator4 : commonModelFieldGenerator) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R : ℕ} (b : ScaleAtLeast65536 R) (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.level2 M ≤ D.level2 a)
    (Q : ThetaCoordinateBounds.BoundedFormData F D ((scaleOfGrowthBound g b).affineLineGrading 1)) (finiteIndex : Index2 D.L D.y₀ Γ R) (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (scaleOfGrowthBound g b).affineLineGrading 2) (neg_one_zpow_mul_self3 : k ≤ (scaleOfGrowthBound g b).affineLineGrading 2)
    (redMap : coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading 9) (· ∈ natSmulCancels D.X θ)) {s r' : ℕ} {Θ : Fin r' → Frame2 D.L D.y₀ → ℂ} {ζ : ℂ} (hs : s ≤ R)
    (mG : ProjectiveModel2 D.L D.y₀ Θ (Γ ⊓ D.level2 M) s ζ) : ExplicitAbc D.L D.y₀ Θ (Γ ⊓ D.level2 M) M ((scaleOfGrowthBound g b).affineLineGrading 40) := by
  have e0 : A 1 ((scaleOfGrowthBound g b).affineLineGrading 2) ≤ (scaleOfGrowthBound g b).affineLineGrading 3 := (ack_iterate_le g b 2 1 le_rfl).trans (scaleOfGrowthBound g b).up
  have e1 : A 20 ((scaleOfGrowthBound g b).affineLineGrading 12) ≤ (scaleOfGrowthBound g b).affineLineGrading 15 := (ack_iterate_le g b 12 3 le_rfl).trans (scaleOfGrowthBound g b).up
  have e2 : A 9 ((scaleOfGrowthBound g b).affineLineGrading 15) ≤ (scaleOfGrowthBound g b).affineLineGrading 20 := (ack_iterate_le g b 15 1 le_rfl).trans (scaleOfGrowthBound g b).up
  have e3 : A 1 ((scaleOfGrowthBound g b).affineLineGrading 15) ≤ (scaleOfGrowthBound g b).affineLineGrading 16 := (ack_iterate_le g b 15 1 le_rfl).trans (scaleOfGrowthBound g b).up
  have eventually_chart_bound : A 20 (A 1 ((scaleOfGrowthBound g b).affineLineGrading 15)) ≤ (scaleOfGrowthBound g b).affineLineGrading 20 := (ack_iterate_le g b 16 3 e3).trans (scaleOfGrowthBound g b).up
  have hScaleProp : coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading 15) (· ∈ natSmulCancels D.X θ) := P.predicate_bound_mono redMap (scaleOfGrowthBound g b).up
  obtain ⟨T, t1, t2⟩ := finiteIndex.2
  obtain ⟨i0, hIndexSpec⟩ := stepIndex (Λ := D.level2 M) fun γ u => t2 γ (((PureShimura2.L.canonical_heights_holds3 D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 hIndexSpec
  have v := SubdataAndModularForms.J.grading_rep (D := D) PureShimura2.L.canonical_heights_holds3 M0
  rw [inf_eq_left.2 (le 3 hCubeMul)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.level2 M) (D.level2 M) (D.level2 3) inf_le_right (le 3 hCubeMul)
  obtain ⟨j, hJ⟩ : ∃ j, j = s.factorial * A 1 ((scaleOfGrowthBound g b).affineLineGrading 2) := ⟨_, rfl⟩
  have ja : A 1 ((scaleOfGrowthBound g b).affineLineGrading 2) ≤ j := (Nat.le_mul_of_pos_left _ s.factorial_pos).trans hJ.ge
  have hJPos : 0 < j := (Nat.zero_le _).trans_lt ((ThetaEval.CongruenceCountingBounds.lt_ack_iterate_one _).trans_le ja)
  have : levelPowerOperator (scaleOfGrowthBound g b) s 0 := ⟨hs⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) r' 0 := ⟨mG.card.trans hs⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) M 0 := ⟨l⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) D.n 0 := ⟨l'⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) r 2 := ⟨n1⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) k 2 := ⟨neg_one_zpow_mul_self3⟩
  have a0 : s.factorial * (scaleOfGrowthBound g b).affineLineGrading 3 ≤ (scaleOfGrowthBound g b).affineLineGrading 4 := le_affineLineGrading_of_le _ _ _
  have : levelPowerOperator (scaleOfGrowthBound g b) j 4 := ⟨hJ.le.trans ((Nat.mul_le_mul_left _ e0).trans a0)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (scaleOfGrowthBound g b).affineLineGrading 3 := le_affineLineGrading_of_le _ _ _
  obtain ⟨m, m1, u, q, hQ, hQAux⟩ := cast_val_of_dvd M0 hCubeMul B wt aevalTower_aeval_scaled sh Q (R' := (scaleOfGrowthBound g b).affineLineGrading 3) (scaleOfGrowthBound g b).up ⟨inf_le_right.trans (le 3 hCubeMul),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (hIndexSpec.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((scaleOfGrowthBound g b).exists_model_with_given_periods 2) (le_affineLineGrading_of_le _ _ _) n1 neg_one_zpow_mul_self3 ja
  generalize (Γ ⊓ D.level2 M).relIndex (D.level2 M) = N at u q hQ hQAux hIndexSpec
  have : levelPowerOperator (scaleOfGrowthBound g b) N 0 := ⟨hIndexSpec.trans t1⟩
  have a2 : (scaleOfGrowthBound g b).affineLineGrading 4 * (k * j + 1) ^ D.n ≤ (scaleOfGrowthBound g b).affineLineGrading 9 := le_affineLineGrading_of_le _ _ _
  have : levelPowerOperator (scaleOfGrowthBound g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((scaleOfGrowthBound g b).succ_of_scale_by_q 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (scaleOfGrowthBound g b).affineLineGrading 12 := le_affineLineGrading_of_le _ _ _
  have hSumLe2 : r + j + m ≤ (scaleOfGrowthBound g b).affineLineGrading 15 := le_affineLineGrading_of_le _ _ _
  have hFScale : F ((scaleOfGrowthBound g b).affineLineGrading 1) ≤ (scaleOfGrowthBound g b).affineLineGrading 12 := ((scaleOfGrowthBound g b).succ_of_scale_by_q 1).ge.trans (scaleOfGrowthBound g b).up
  obtain ⟨Φ, u', q', p1, c1, hPhi, hPhiAux⟩ := scaleChain D M k r θ 𝒯 M0 hCubeMul B wt j N m u _ q _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 12) a3
    (ThetaCoordinateBounds.congruence_generation_mono (Q.gen _ le_rfl M ⟨M0, hCubeMul, le_affineLineGrading_of_le _ _ _⟩) hFScale) (P.predicate_bound_mono redMap (scaleOfGrowthBound g b).up) hQ hQAux
  have hSumLe : s + k * j ≤ (scaleOfGrowthBound g b).affineLineGrading 15 := le_affineLineGrading_of_le _ _ _
  have a7 : r + 1 ≤ (scaleOfGrowthBound g b).affineLineGrading 15 := le_affineLineGrading_of_le _ _ _
  obtain ⟨thetaLin, t, a, l1, ch, alpha_add_three_le_two_pow_I_two, d2, one_le_second_constant⟩ := hThetaCompare D M k r θ 𝒯 M0 hCubeMul B wt one _ inf_le_right j m (u' · q') r' Θ s _ ζ hJPos ⟨_, hJ⟩ ((scaleOfGrowthBound g b).exists_model_with_given_periods 15) hSumLe hPhiAux
    (hPhi.2.imp fun _ h y u => (norm_le_pi_norm _ q').trans (h y u)) mG
  obtain ⟨n, f, θ', ζ₁, hModel20, hThetaAgree⟩ := exists_augmented_projective_model M0 hCubeMul B wt hFlatRep re hFinMod one (le 1 (one_dvd M)) ((scaleOfGrowthBound g b).exists_model_with_given_periods 15) a7 (le_affineLineGrading_of_le _ _ _) hScaleProp
  obtain ⟨x, -⟩ := height_bound_of_offdiag D
  have d1 := P.predicate_bound_mono (g1 D M k r θ 𝒯 M0 hCubeMul B wt j N m u' _ q' Φ _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 15) hSumLe2 hScaleProp (hOrderAux p1 e1) c1 hPhi) e2
  exact model_reduction_of_scaled_pair_bounds g2 hInversePoly hGenerator4 g b d1 ch alpha_add_three_le_two_pow_I_two one_le_second_constant x (hChartInverse D M k r θ 𝒯 M0 hCubeMul B wt j N m u' _ q' hJPos c1 hPhiAux x) (P.predicate_bound_mono d2 e2) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _)
    (l1.trans (scaleOfGrowthBound g b).up) (projective_model_mono mG (le_affineLineGrading_of_le _ _ _)) f (projective_model_mono hModel20 eventually_chart_bound) hThetaAgree
end
theorem eq_zero_of_zsmul_eq_zero (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : principalModelReductionFromInputs := fun aevalTower_aeval_scaled hFlatRep re hFinMod sh scaleChain hChartInverse hThetaCompare g1 g2 hInversePoly hGenerator4 F ok al n L J M s m sl M0 hCubeMul l Γ finiteIndex r' Θ ζ mG => by
  have g := ok.inducedMap.1.toMonotoneWithAckermannLowerBound
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (scaleOfGrowthBound g b).affineLineGrading i := fun i => le_self_add.trans ((scaleOfGrowthBound g b).up (Nat.zero_le i))
  have hGradingOk : ∀ i, Small2 L ((scaleOfGrowthBound g b).affineLineGrading i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', hFirstCond, hSum⟩ := ok.hyPos n L _ b (hGradingOk 0) J m
  rw [← congruence_subgroup_eq_of_domain_eq (hermitian_domain_eq_of_mem L hFirstCond)] at mG ⊢
  obtain ⟨thetas, hIff, back⟩ := modularAction hFirstCond Θ
  replace mG := (hIff ..).2 mG
  have a0 : (scaleOfGrowthBound g b).affineLineGrading 40 + 1 ≤ (scaleOfGrowthBound g b).affineLineGrading 99 := le_affineLineGrading_of_le _ _ _
  refine ⟨(scaleOfGrowthBound g b).affineLineGrading 40, a0.trans (G.scale_at_ninety_nine_le_ack_bound g ok.inducedMap.2 s b), o 40, (scaleOfGrowthBound g b).exists_model_with_given_periods 40, back _ _ _ ?_⟩
  clear hIff back a0
  replace finiteIndex : Index2 L J' Γ s := by
    unfold Index2 at finiteIndex ⊢
    rwa [is_aut_eq_of_domain_eq (hermitian_domain_eq_of_mem L hFirstCond)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ hFirstCond⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : isBoundedDatum D ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨(scaleOfGrowthBound g b).exists_model_with_given_periods 1, hGradingOk 1, hSum⟩
  have lv : logT M ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨M0, hCubeMul, l.trans (o 1)⟩
  obtain ⟨S, N, hSNSpec⟩ := exists_choice_with_source ok.hFinMod
  have e2 := (scaleOfGrowthBound g b).succ_of_scale_by_q 1
  have u0 : hFirstFamily ((scaleOfGrowthBound g b).affineLineGrading 1) ≤ (scaleOfGrowthBound g b).affineLineGrading 2 := (ok.inducedMap.1.hAtZero3 _).trans e2.ge
  obtain ⟨n1, ⟨k, neg_one_zpow_mul_self3, -, hFstProp, hCoordForm, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : levelPowerOperator (scaleOfGrowthBound g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.coordinate_map_of_bracket_preserving (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.inducedMap D D α 0 M M _ sd sd lv lv a1 (fun _ => bounded_polynomial_root_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have redMap : coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading 9) (· ∈ natSmulCancels D.X ((S.C D).θ M)) := P.predicate_bound_mono ((((IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g b) (P.predicate_bound_mono gp u0)).comp _
    (fun x => (x, x)) _).isFormula_congr fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((scaleOfGrowthBound g b).up (by decide))
  have B := ((S.C D).base M M0 hCubeMul).1
  have projMem := fun γ => ((PureShimura2.L.canonical_heights_holds3 D M).1 γ).1
  have le : ∀ a, a ∣ M → D.level2 M ≤ D.level2 a := fun a d γ u =>
    ((PureShimura2.L.canonical_heights_holds3 D a).1 γ).2 ⟨(projMem γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((projMem γ u).2 i j)⟩
  have wt : HasLocalProductExpansion.LaurentPoly D M ((S.C D).θ M) k := ⟨hFstProp, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn (Coordinates3.homogeneous_coefficients_eval hCoordForm p).1 e, fun γ u y v => by
    rw [e y v, e _ ((projMem γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (Coordinates3.homogeneous_coefficients_eval hCoordForm p).2 γ u y v⟩⟩⟩
  exact mid M0 hCubeMul B wt height_bound_of_offdiag aevalTower_aeval_scaled hFlatRep re hFinMod sh scaleChain hChartInverse hThetaCompare g1 g2 hInversePoly hGenerator4 g b one le (al D _ sd).1 ⟨finiteIndex.1, finiteIndex.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩
    (l.trans (o 0)) (hGradingOk 0).1 (n1.trans u0) (neg_one_zpow_mul_self3.trans u0) redMap (o 0) mG

end PureShimuraBounds2.ProjectiveModelReduction.CongruenceCountingBounds
