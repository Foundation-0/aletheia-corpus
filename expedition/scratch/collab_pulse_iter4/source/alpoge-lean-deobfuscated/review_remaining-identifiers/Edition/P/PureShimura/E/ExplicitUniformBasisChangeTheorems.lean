/- Reading edition
Gives explicit-exponent forms of the norm-product and subspace arithmetic hypotheses and
proves explicit graded family existence, assembling them into the final further-properties
statement.
-/

import P.PureShimura.U.UniformBasisChangeAssembly
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitUnitDropReduction
import P.PureShimura.T.ThetaHeightAndGradedFamilyStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.Ab.H
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn FrameworkConditions HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance)
open Siegel2 (CoordinateFamily MatrixFamily)
def normProductExplicit (g M : ℕ) : Prop := ∀ D₀ n q p b c₁, isIrreducibleDatum D₀ → HasNonscalarAdjointCommutant D₀ → 0 < b → 0 < p → choices g M b → PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition p).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c₁)))))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 64) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) =>
  ∀ D ι r τ B 𝒥 Γ d k, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι B B → ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 → GradingRep D Γ B → d ≤ B →
    SeparatedByPoints D 1 τ (fun _ => Γ) D.X d → TransformationBound D τ M p b 𝒥 Γ B c₁ → IntegralBasisChange D τ M p b 𝒥 Γ B c 1 k
def uniformSubspaceArithmeticDataExplicit (g M : ℕ) : Prop := ∀ q p b c₁, 0 < b → choices g M b → uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 88)) (Sₜ := (PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition p).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c₁)))))) fun c D B _ t => ∀ r τ 𝒥 Γ k,
  ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 → GradingRep D Γ B → TransformationBound D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, HasCompatibleGaloisLift D B' (t i) l → IntegralBasisChange D τ M p b 𝒥 Γ (B + B') c₁ l k) → IntegralBasisChange D τ M p b 𝒥 Γ B c 1 k
variable {D₀ : Datum2} {y₀ : Vec2 D₀.n ℝ} {t₀ : Fin 2 → SquareMatrix D₀.n ℚ} (W : AuxiliaryBounds D₀ t₀)
variable (hStepBound19 : subdatumConstructionExplicit) (adic_lift_theorem : automorphyFactorPullbackExplicit) (uniform_bound_assembly : approximableRestrictionExplicit) (C : CutOutInWeight2 D₀ y₀ t₀) (n : ℕ)
include hStepBound19 adic_lift_theorem uniform_bound_assembly C
theorem index_branch_basis_change_explicit (i : Fin 2) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 68) PureShimuraBounds2.WeightedTensor.Condition fun π => π > 0 ∧ ∀ g M N q a b c, normProductExplicit g M → uniformSubspaceArithmeticDataExplicit g M → ThetaCharacteristicBound n g N → 0 < N → 0 < a → 0 < b → choices g M (N * b) → PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition N).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition a).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))))))))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 89) PureShimuraBounds2.WeightedTensor.Condition fun e =>
    ∀ D ι X (t : Fin 2 → _) α l r τ 𝒥 M' k, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → neatCompatibleMonoid D X α → l * α = α * t i → 0 < M' →
      M' ≤ X → withinBounds (g := g) M N b c (π * a) q D l r τ 𝒥 (D.level2 M') X → separatedImageBound W i (α * ι) l τ X c →
        IntegralBasisChange D τ M (N * (π * a)) (N * b) (𝒥 ^ N) (D.level2 M') X e l k := by
  obtain ⟨u₀, C', u₁⟩ := W.ok i
  obtain ⟨q₁, b1, d1⟩ := (drop_unit_explicit hStepBound19 adic_lift_theorem uniform_bound_assembly C.chartData2.1 (C.inv i).1 (C.inv i).2.1 u₀ n).ex
  obtain ⟨p₁, b2, d1⟩ := d1.ex
  obtain ⟨p₁', hFirstIndexCard, hOneLeI, hThreeLePow, d1⟩ := d1.ex
  choose H₀ φ₀ z₀ u₁ traceOrthogonalCenter using fun j => PureShimuraBounds2.WeightedTensor.exists_subdatum_bounded (u₁ j)
  have : ∀ j, PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition W) (PureShimuraBounds2.WeightedTensor.Condition (H₀ j)) 0 := fun j => ⟨fun R s => ((traceOrthogonalCenter j).le R ((s i).2 j)).1⟩
  have : ∀ j, PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition W) (PureShimuraBounds2.WeightedTensor.Condition (φ₀ j)) 0 := fun j => ⟨fun R s => ((traceOrthogonalCenter j).le R ((s i).2 j)).2.1⟩
  clear traceOrthogonalCenter
  have : PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition W) (PureShimuraBounds2.WeightedTensor.Condition (W.H i)) 0 := ⟨fun R s => (s i).1.1.1.1⟩
  have : PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition W) (PureShimuraBounds2.WeightedTensor.liePresentationBlock (W.H i)) 0 := ⟨fun R s => (s i).1.1.1.2⟩
  have : PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition W) (PureShimuraBounds2.WeightedTensor.pointwiseTest (W.y i)) 0 := ⟨fun R s => (s i).1.1.2.1⟩
  have : PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition W) (PureShimuraBounds2.WeightedTensor.Condition (W.s i)) 0 := ⟨fun R s => (s i).1.1.2.2⟩
  have : PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition W) (PureShimuraBounds2.WeightedTensor.Condition (W.φ i)) 0 := ⟨fun R s => (s i).1.2.2.1⟩
  have : ∀ j, PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition W) (PureShimuraBounds2.WeightedTensor.Condition (W.s i j)) 0 := fun j => ⟨fun R s => (s i).1.1.2.2 j⟩
  have : PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition t₀) (PureShimuraBounds2.WeightedTensor.Condition (t₀ i)) 0 := ⟨fun R s => s i⟩
  choose q₂ hHeightQ3 d2 using fun j => (drop_unit_explicit hStepBound19 adic_lift_theorem uniform_bound_assembly C'.chartData2.1 (C'.inv j).1 (C'.inv j).2.1 (u₁ j) n).ex
  choose p₂ hHeightP d2 using fun j => (d2 j).ex
  choose p₂' hHeightPPrime one_le_Co K_mul_Co_le_first_aux_constant d2 using fun j => (d2 j).ex
  replace b1 : PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)))) (PureShimuraBounds2.WeightedTensor.Condition q₁) (PureShimuraBounds2.WeightedTensor.affineLineGrading 66) := inferInstance
  replace b2 : PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)))) (PureShimuraBounds2.WeightedTensor.Condition p₁) (PureShimuraBounds2.WeightedTensor.affineLineGrading 66) := inferInstance
  replace hFirstIndexCard : PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)))) (PureShimuraBounds2.WeightedTensor.Condition p₁') (PureShimuraBounds2.WeightedTensor.affineLineGrading 66) := inferInstance
  replace hHeightQ3 : ∀ j, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)))) (PureShimuraBounds2.WeightedTensor.Condition (q₂ j)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 66) := fun j => inferInstance
  replace hHeightP : ∀ j, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)))) (PureShimuraBounds2.WeightedTensor.Condition (p₂ j)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 66) := fun j => inferInstance
  replace hHeightPPrime : ∀ j, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)))) (PureShimuraBounds2.WeightedTensor.Condition (p₂' j)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 66) := fun j => inferInstance
  have : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)))) (PureShimuraBounds2.WeightedTensor.Condition (∏ j, p₂ j)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 67) := ⟨PureShimuraBounds2.WeightedTensor.FieldInequalityAt.le⟩
  have pp := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => one_le_Co j
  refine ⟨p₁ * ∏ j, p₂ j, mul_pos hOneLeI pp, fun g M N q a b c hFinMod inner_frame_apply_eq_matrix_sum hCSpec hPos13 a0 exists_injective_family_of_distinct_fibers hPosB => ?_⟩
  choose a₂ hEq53 using fun j => (((Finset.dvd_prod_of_mem p₂ (Finset.mem_univ j)).mul_right a).mul_left p₁')
  have a1 : ∀ j, 0 < a₂ j := fun j => Nat.pos_of_mul_pos_left (hEq53 j ▸ mul_pos hThreeLePow (mul_pos pp a0))
  have : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition N).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition a).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))))))))))) (PureShimuraBounds2.WeightedTensor.Condition (∏ j, p₂ j)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 67) := ⟨PureShimuraBounds2.WeightedTensor.FieldInequalityAt.le⟩
  have hTensor := fun j => PureShimuraBounds2.WeightedTensor.FieldInequalityAt.logDetDefect ((Nat.le_mul_of_pos_left _ (one_le_Co j)).trans (hEq53 j).ge)
  replace hTensor : ∀ j, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition N).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition a).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))))))))))) (PureShimuraBounds2.WeightedTensor.Condition (a₂ j)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 68) := fun j => inferInstance
  obtain ⟨e₁, hE, d1⟩ := (d1 g q c).ex
  replace hE : PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition N).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition a).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))))))))))) (PureShimuraBounds2.WeightedTensor.Condition e₁) (PureShimuraBounds2.WeightedTensor.affineLineGrading 68) := inferInstance
  choose e₂ hHeightE d2 using fun j => (d2 j g (q * q₁) e₁).ex
  replace hHeightE : ∀ j, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition N).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition a).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))))))))))) (PureShimuraBounds2.WeightedTensor.Condition (e₂ j)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 69) := fun j => inferInstance
  choose m hHeightM2 hFinMod using fun j => (hFinMod (H₀ j) n (q * q₁ * q₂ j) (N * (p₂' j * a₂ j)) (N * b) (e₂ j) (u₁ j).hom.1 (hundred_le_lam C'.chartData2.1 C'.chartData2.2.1 (u₁ j))
    (mul_pos hPos13 exists_injective_family_of_distinct_fibers) (mul_pos hPos13 (mul_pos (K_mul_Co_le_first_aux_constant j) (a1 j))) hPosB).ex
  replace hHeightM2 : ∀ j, PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition N).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition a).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))))))))))) (PureShimuraBounds2.WeightedTensor.Condition (m j)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 70) := fun j => inferInstance
  obtain ⟨v, hWitness⟩ := PureShimuraBounds2.WeightedTensor.of_exists (P := fun e => ∀ X : ℕ, X + (X * 2 + 2) ^ c * X ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using eval_le_pow (.X + (.X * 2 + 2) ^ c * .X))
  simp only [mul_comm _ 2] at hWitness
  have : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition N).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition a).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))))))))))) (PureShimuraBounds2.WeightedTensor.Condition v) (PureShimuraBounds2.WeightedTensor.affineLineGrading 70) := ⟨PureShimuraBounds2.WeightedTensor.FieldInequalityAt.le⟩
  have : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition N).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition a).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))))))))))) (PureShimuraBounds2.WeightedTensor.Condition (∑ j, (v + 2) * ((e₂ j + 2) * m j))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 71) := ⟨PureShimuraBounds2.WeightedTensor.FieldInequalityAt.le⟩
  have : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition N).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition a).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))))))))))) (PureShimuraBounds2.WeightedTensor.Condition (N * (p₁' * ((∏ j, p₂ j) * a)))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 71) := ⟨PureShimuraBounds2.WeightedTensor.FieldInequalityAt.le⟩
  obtain ⟨e₃, _, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum (q * q₁) (N * (p₁' * ((∏ j, p₂ j) * a))) (N * b) (e₁ + ∑ j, (v + 2) * ((e₂ j + 2) * m j)) (mul_pos hPos13 exists_injective_family_of_distinct_fibers)
    hPosB _ _ _ C' n
  refine ⟨(e₁ + 2) * e₃, fun D ι X t α l r τ 𝒥 M' k s down2 hLeY ex ia la M0 MX o isFormula_set_eq => ?_⟩
  rw [mul_assoc p₁] at o ⊢
  obtain ⟨H, φ, ι', r', hRepresentationData2, Γ', u, f1, f2, hn, x1, hConstApproach, -, o', g1, up⟩ :=
    d1 M N b _ D ι X _ α l l r τ 𝒥 _ s down2 hLeY (fun _ => ex i) ia la (.inl rfl) o
  generalize (X + 2) ^ e₁ = Y at *
  obtain ⟨t', ex'⟩ := exists_commuting_lifts _ H ι' _ _ (W.s i) C'.chartData2.1 u.hom.1 hConstApproach fun j => (C'.inv j).2.2.1
  refine up k e₃ (inner_frame_apply_eq_matrix_sum H ι' Y t' u.hom.1 hn hConstApproach ex' r' _ _ Γ' k o'.intCast_mulVec_eq (hCSpec H 1 r' _ _ _ _ _ _ hn u.hom.1 o'.intCast_mulVec_eq ⟨_, _, _, bounded_subspace_datum u.hom.1⟩ o'.hProd5)
    o'.lv (o'.mono le_rfl (Nat.le_add_right _ _)).to_transformation_bound fun j B l' hL => ?_)
  obtain ⟨d, dl, d0, isFormula_set_eq⟩ := isFormula_set_eq H φ ι' t' (Y + B) j l' u f1 f2 (mono42 hConstApproach (by omega)) ex' (mono25 hL (by omega))
  have h1 := hWitness (Y + B)
  have h2 : d * M' ≤ (2 * (Y + B) + 2) ^ c * (Y + B) := Nat.mul_le_mul (dl.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
  obtain ⟨α', hAlphaBound, la'⟩ := mono25 hL (show B ≤ (Y + B + 2) ^ v by omega)
  rw [hEq53 j] at o' ⊢
  obtain ⟨G, χ, ι₂, r₂, hRepresentationData, Γ₂, w, -, -, gaussValuation, scaled_C_zero_add_beta_le_C_zero_aux, hcTwoBound, hInterleave, o₂, g2, hFinalBound⟩ := d2 j M N b _ H ι' _ _ α' l' 1 r' _ hRepresentationData2 Γ' u.hom.1 hn
    (mono42 hConstApproach (by omega)) (fun _ => ex' j) hAlphaBound la' (.inr rfl) (o'.mono (by omega) le_rfl)
  refine integralBasisChange_mono (hFinalBound k _ (hFinMod j G ι₂ r₂ _ _ _ Γ₂ (d * M') k w.hom.1 gaussValuation hcTwoBound o₂.intCast_mulVec_eq (hCSpec G 1 r₂ _ _ _ _ _ _ gaussValuation w.hom.1 o₂.intCast_mulVec_eq
    ⟨_, _, _, bounded_subspace_datum w.hom.1⟩ o₂.hProd5) o₂.lv (by omega) ⟨mul_pos d0 M0, fun K K0 hKDvd x hx x' hx' δ cg e => ?_⟩ o₂.to_transformation_bound)) le_rfl
      ((Finset.single_le_sum (f := fun j => (v + 2) * ((e₂ j + 2) * m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _))
  have fx := fun x hx => w.commutant_bound_of_pow_sub.le ⟨x, hx, rfl⟩
  obtain ⟨γ, m1, c1, a1, a2, a3⟩ := isFormula_set_eq (M' * K) (mul_pos M0 K0) (hKDvd.mul_left _) _ ⟨_, fx x hx, rfl⟩ _ ⟨_, fx x' hx', rfl⟩ δ
    (mul_assoc d M' K ▸ cg) e
  obtain ⟨γ', hGammaMem, b1⟩ := g1 γ (congruenceSubgroup_antitone (dvd_mul_right _ _) m1) c1
  have inj : ∀ {D H : Datum2} {l φ z}, FixedLocusEmbedding D l H φ z → Function.Injective fun x => reindexRat φ x + z := fun u =>
    let ⟨_, k⟩ := exists_inverse3 u; Function.LeftInverse.injective (g := fun x => reindexRat _ x + _) k
  obtain ⟨γ₂, hGammaTwoMem, b2⟩ := g2 γ' hGammaMem (stabilizer_proj_eq_of_cond_indep u.hom.1 hInterleave.1 hInterleave.2 (o'.lv.1 hGammaMem) ((inj u).image_injective (by
    rw [← a1, Set.image_image, Set.image_image]; simp only [b1])) (fx x hx))
  refine ⟨γ₂, hGammaTwoMem, by rw [mul_one, one_mul], (isAut_unipotent_real (o₂.lv.1 hGammaTwoMem)).2, inj w (inj u ?_), fun y hy => ?_⟩
  · exact (congrArg (reindexRat φ · + _) (b2 x)).trans ((b1 _).trans a2)
  · exact (congrArg τ ((congrArg (reindexRat φ · + _) (b2 y)).trans (b1 _))).trans (a3 _ (u.commutant_bound_of_pow_sub.le ⟨_, (fx y hy.1).1, rfl⟩))
theorem graded_family_exists_explicit (cn : ProjectiveThetaImageInvariance) (mu : nearIntegerCongruenceMembership) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (canonical_height_bound_proof : periodImagDetFactorIdentity) (weight_basis_from_core_statements : jacobianPowerRepresentationExplicit) (reduction_chain : PureShimura2.FurtherProperties.thetaCharScaledColumnBound) (weight_basis_assembly : PureShimura2.FurtherProperties.thetaRatioActionHeightBound) (hFinMod : PureShimura2.FurtherProperties.integralBasisChangeOfIrreducible) (inr : PureShimura2.FurtherProperties.integralBasisChangeInduction)
    (c g : ℕ) (q : ℚ) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition c).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Condition q))))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 89) PureShimuraBounds2.WeightedTensor.Condition fun w => w > 0 ∧ PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition W).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition c).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Condition q))))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 90) PureShimuraBounds2.WeightedTensor.Condition fun (e : ℕ) => ∀ η D ι X t B (α : Fin 2 → SquareMatrix D.n ℚ → SquareMatrix D.n ℚ) (r : Fin 2 → SquareMatrix D.n ℚ → Fin D.n → MatrixFamily g ℚ)
      (τ : Fin 2 → SquareMatrix D.n ℚ → Vec2 D.n ℝ → CoordinateFamily g) M k T, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → 0 < M → 3 ∣ M →
      (∀ l T x, (∀ i, HasCompatibleGaloisLift D B (t i) (l i)) → nearTwistedFixedPoint D (reindexRat ι y₀) t η T l x → ∃ φ, IsBoundedIsogeny2 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) →
      (∀ i l, HasCompatibleGaloisLift D B (t i) l → neatCompatibleMonoid D B (α i l) ∧ l * α i l = α i l * t i ∧ ApproximableFamily D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧
        (∀ γ ∈ D.level2 3, ∀ T y, reindexRat l y = y → IsReduced2 D T y → ∃ φ, IsBoundedIsogeny2 ((X + B + T + 2) ^ c) (τ i l y)
          (τ i (queryKey γ * l * queryKey γ⁻¹) (act2 γ y)) φ) ∧ separatedImageBound W i (α i l * ι) l (τ i l) (X + B) c) →
      ∀ β : ℝ, ((X + M + k + B + T + 2 : ℕ) : ℝ) ^ e ≤ β → ∃ F, StructuralData D (reindexRat ι y₀) t η (D.level2 M) B T (w * k) β F := by
  choose π _ hPos54 index_branch_basis_change_explicit using fun i => (index_branch_basis_change_explicit W hStepBound19 adic_lift_theorem uniform_bound_assembly C n i).ex
  obtain ⟨M₀, m0, h⟩ := PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples.conj2 (PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples.conj2 (mu g) (weight_basis_assembly g)) (PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples.conj2 (hFinMod g) (inr g))
  obtain ⟨⟨⟨⟨b₁, b1, hPosB⟩, -⟩, weight_basis_assembly⟩, hFinMod, inr⟩ := h M₀ m0 dvd_rfl
  obtain ⟨p₀, b₀, p0, exists_injective_family_of_distinct_fibers, canonical_height_bound_proof⟩ := canonical_height_bound_proof n g q
  obtain ⟨N, hPos13, weight_basis_from_core_statements⟩ := weight_basis_from_core_statements n g
  replace weight_basis_from_core_statements : ThetaCharacteristicBound n g N := fun D l r τ B q p b 𝒥 a s h u ⟨v, C, C0, e⟩ => weight_basis_from_core_statements D l r τ B q p b 𝒥 C a s h v u C0 e
  have pp := mul_pos b1 (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hPos54 j)
  choose a hEq53 using fun j => (((Finset.dvd_prod_of_mem π (Finset.mem_univ j)).mul_left b₁).mul_left p₀)
  replace hPosB : choices g M₀ (N * (b₀ * (b₁ * ∏ j, π j))) := fun δ s τ u v w => by
    rw [show N * (b₀ * (b₁ * ∏ j, π j)) = b₁ * (N * b₀ * ∏ j, π j) by ring, ← mul_assoc, pow_mul, hPosB δ s τ u v w, ← pow_mul]
  generalize hε : b₁ * ∏ j, π j = ε at pp hEq53 hPosB
  have := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.logDetDefect hε.ge
  have := fun j => PureShimuraBounds2.WeightedTensor.FieldInequalityAt.logDetDefect ((Nat.le_mul_of_pos_left _ (hPos54 j)).trans (hEq53 j).ge)
  clear hε
  have p1 := mul_pos p0 pp
  obtain ⟨c₁, reduction_chain⟩ := reduction_chain (N * (p₀ * ε)) (N * (b₀ * ε)) n g q
  obtain ⟨c₂, weight_basis_assembly⟩ := weight_basis_assembly n q (N * (p₀ * ε)) (N * (b₀ * ε)) c₁
  choose e _ index_branch_basis_change_explicit using fun i => (index_branch_basis_change_explicit i g M₀ N q (a i) (b₀ * ε) ((c + 2) * c₂ + c) hFinMod inr weight_basis_from_core_statements hPos13 (Nat.pos_of_mul_pos_left (hEq53 i ▸ p1))
    (mul_pos exists_injective_family_of_distinct_fibers pp) hPosB).ex
  simp only [← hEq53] at index_branch_basis_change_explicit
  obtain ⟨u, hu⟩ := PureShimuraBounds2.WeightedTensor.of_exists (P := fun e => ∀ X : ℕ, X + X ^ n ^ 2 + (X + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using eval_le_pow (.X + .X ^ n ^ 2 + (.X + 2) ^ c))
  obtain ⟨v, hWitness⟩ := PureShimuraBounds2.WeightedTensor.of_exists (P := fun e' => ∀ X : ℕ, (X + 1) * ((X + 2) ^ u + X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i) ≤ (X + 2) ^ e') (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using eval_le_pow ((.X + 1) * ((.X + 2) ^ u + .X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i)))
  refine ⟨_, mul_pos hPos13 p1, v, fun η D ι X t B α r τ M k T s down2 hLeY ex M0 hCubeMul hkLe3 pl β hβ => ?_⟩
  obtain ⟨Y, x1, scaled_C_zero_add_beta_le_C_zero_aux, hMPowLe, hYRest⟩ : ∃ Y, X + M + B ≤ Y ∧ M ^ D.n ^ 2 ≤ Y ∧ (X + B + 2) ^ c ≤ Y ∧
      ∀ j ≤ k + 1, ∀ f ≤ (c + 2) * c₂ + c + ∑ i, e i, (j : ℝ) * ((Y : ℝ) + T + k + 2) ^ f ≤ β := by
    have := hu (X + M + B)
    refine ⟨(X + M + B + 2) ^ u, by omega, le_trans (by gcongr <;> omega) (show (X + M + B) ^ n ^ 2 ≤ _ by omega),
      le_trans (by gcongr; omega) (show (X + M + B + 2) ^ c ≤ _ by omega), fun j a f b => le_trans ?_ hβ⟩
    have : (X + M + B + 2) ^ u ≤ (X + M + k + B + T + 2) ^ u := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast le_trans (by gcongr ?_ * ?_ ^ ?_ <;> omega) (hWitness (X + M + k + B + T))
  obtain ⟨B₀, fr⟩ := eventual_base_mem (D := D)
  have intCast_mulVec_eq := fun i l h => mono43 (pl i l h).2.2.1 hMPowLe
  have hConstApproach := mono42 hLeY (show X ≤ Y by omega)
  have : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∃ 𝒥, FormAlgebra (b₀ * ε) (p₀ * ε) D l (τ i l) 𝒥 ∧ (∀ y ∈ IsTrivialOn D (realSquareMatrix l), (𝒥 ^ N) y ≠ 0) ∧
      ∀ T y, reindexRat l y = y → SubFamily D T y → ∀ T' ≥ (Y + T + 2) ^ c₁,
        JointCoefficientBound D (τ i l) B₀ (N * (p₀ * ε)) (N * (b₀ * ε)) (𝒥 ^ N) y T' ((T' + 2) ^ c₁) := fun i l h => by
    obtain ⟨𝒥, hJSpec, hJProp⟩ := canonical_height_bound_proof D l _ _ _ down2 s (intCast_mulVec_eq i l h)
    obtain ⟨_, _, ld⟩ := hStepBound19 D₀ _ _ _ _ C.chartData2.1 (C.inv i).1 (C.inv i).2.1 (W.ok i).1 n
    obtain ⟨H, φ, -, u, -⟩ := ld D ι X _ B _ l s down2 hLeY (fun _ => ex i) (pl i l h).1 (pl i l h).2.1
    have hProd5 : ∀ ζ : ℂ, ζ ≠ 0 → FormAlgebra (b₀ * ε) (p₀ * ε) D l (τ i l) fun x => ζ * 𝒥 x ^ ε := fun ζ z =>
      ⟨mul_pow2 ((relMatrix D).algebraMap_mem ζ).1 hJSpec ε, ‖ζ‖ ^ 2, by positivity, fun y m => by
        rw [pow_mul, pow_mul, ← hJProp y m, norm_mul, norm_pow]; ring⟩
    obtain ⟨σ, hSigmaSpec, hSigmaProp⟩ := reduction_chain D l _ _ Y down2 s hConstApproach.2.2.2.2.1 (intCast_mulVec_eq i l h) _ B₀ fr (weight_basis_from_core_statements D l _ _ _ _ _ _ _ down2 s (intCast_mulVec_eq i l h) ⟨H, φ, _, u⟩
      (hProd5 1 one_ne_zero))
    obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq σ hPos13
    have z := ne_zero_pow hPos13.ne' hSigmaSpec
    obtain ⟨_, _, -, -, sg⟩ := (intCast_mulVec_eq i l h).lieCenter
    refine ⟨_, hProd5 ζ z, fun y m => pow_ne_zero N (mul_ne_zero z (pow_ne_zero _ fun o => (pow_pos (sg y m).1.2.det_pos b₀).ne (by
      rw [← hJProp y m, o]; simp))), ?_⟩
    simpa only [Pi.pow_def, mul_pow, one_mul] using hSigmaProp
  choose! 𝒥 hProd5 hInvJNonneg hSigmaProp using this
  have hTransfer : ∀ i i' l l' γ T y φ, HasCompatibleGaloisLift D B (t i) l → HasCompatibleGaloisLift D B (t i') l' → γ ∈ D.level2 3 → reindexRat l y = y → reindexRat l' (act2 γ y) = act2 γ y → SubFamily D T y →
      IsBoundedIsogeny2 ((X + B + T + 2) ^ c) (τ i l y) (τ i' l' (act2 γ y)) φ → HasBoundedRepresentative ((Y + T + 2) ^ ((c + 2) * c₂ + c)) (Sum.elim
        (totalVariationDistance D (τ i' l') M₀ (N * (b₀ * ε)) (𝒥 i' l' ^ N) (act2 γ y)) (D.idx5 (domainActionMatrix D γ) y ^ (N * (p₀ * ε)) •
          totalVariationDistance D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y)) := fun i i' l l' γ T y φ h h' m f f' sp is => by
    have o : (X + B + T + 2) ^ c ≤ (X + B + T + 2) ^ c + (Y + T) := Nat.le_add_right _ _
    refine uniform_basis_bound_of_scaled (weight_basis_assembly D l l' _ _ _ _ ((X + B + T + 2) ^ c + (Y + T)) B₀ _ _ γ φ y down2 s (mono42 hConstApproach (by omega)).2.2.2.2.1 fr
      (mono43 (intCast_mulVec_eq i l h) (by omega)) (mono43 (intCast_mulVec_eq i' l' h') (by omega)) m f f' (mono27 sp (by omega)) ⟨is.1, is.2.1.imp fun _ a =>
        ⟨a.1, a.2.1.trans o, a.2.2⟩, is.2.2.1.trans (Nat.cast_le.2 o), is.2.2.2⟩ (hInvJNonneg i l h y ⟨sp.1.1, f⟩)
      (hInvJNonneg i' l' h' _ ⟨(subFamily_action m sp).1.1, f'⟩) fun T' a => ?_) ?_ one_ne_zero one_ne_zero fun _ => rfl
    · replace a := (Nat.pow_le_pow_left (show Y + T + 2 ≤ _ by omega) c₁).trans a
      exact ⟨hSigmaProp i l h T y f sp T' a, hSigmaProp i' l' h' T _ f' (subFamily_action m sp) T' a⟩
    · exact_mod_cast budget (t := Y + T) (Nat.pow_le_pow_left (show X + B + T + 2 ≤ _ by omega) c) (Nat.zero_le _) le_rfl (Nat.le_add_right _ c)
  have hImgMem := congruenceSubgroup_antitone (D := D) hCubeMul
  have ok : ∀ i l, HasCompatibleGaloisLift D B (t i) l → withinBounds M₀ N (b₀ * ε) ((c + 2) * c₂ + c) (p₀ * ε) q D l (r i l) (τ i l) (𝒥 i l) (D.level2 M) Y :=
    fun i l h => ⟨intCast_mulVec_eq i l h, hProd5 i l h, (grading_rep M0 hCubeMul).imp_right (.imp_right (le_trans' scaled_C_zero_add_beta_le_C_zero_aux)), fun γ m a T y f sp => by
      obtain ⟨φ, is⟩ := (pl i l h).2.2.2.1 γ (hImgMem m) T y f sp.1
      have := (action_mem_fixedLocus (hImgMem m) ⟨sp.1.1, f⟩).2
      rw [conj_action_eq2 a] at is this
      exact hTransfer i i l l γ T y φ h h (hImgMem m) f this sp is⟩
  choose selectByKeyOrder hLocal59 using fun x : Siegel2.LayeredIndex g M₀ → ℂ => show ∃ a, x ≠ 0 → a ≠ 0 ∧ ∃ j, a = x j from
    (em (x = 0)).elim (fun o => ⟨0, absurd o⟩) fun o => (Function.ne_iff.1 o).elim fun j h => ⟨_, fun _ => ⟨h, j, rfl⟩⟩
  replace hLocal59 := fun i l h y f (sp : SubFamily D T y) => hLocal59 (totalVariationDistance D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) fun o =>
    ((ok i l h).fr 1 (one_mem _) (by simp [queryKey]) T y f sp).1 (by
    rw [EntrywiseAnalyticAt.P.arithmeticAction_one_apply, o]; simp)
  have hMulLe := (mul_le_mul_of_nonneg_left (add_two_pow_le_add_two_pow (by positivity) (le_add_of_nonneg_right k.cast_nonneg) le_rfl) k.cast_nonneg).trans
    (hYRest k (by omega) _ (Nat.le_add_right _ _))
  refine ⟨fun i l y => selectByKeyOrder (totalVariationDistance D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) ^ k, fun l x h kt => ?_, fun i l h => ?_⟩
  · obtain ⟨φ, is⟩ := hkLe3 l T x h kt
    have := hTransfer 0 1 _ _ 1 T x φ (h 0) (h 1) (one_mem _) (kt.2.1 0) (by rw [EntrywiseAnalyticAt.P.arithmeticAction_one_apply, kt.2.1]) kt.1 (by rwa [EntrywiseAnalyticAt.P.arithmeticAction_one_apply])
    rw [EntrywiseAnalyticAt.P.arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from cast_integral_matrix_one, matrixPointMap_one cn kt.1.1.1, one_pow, one_smul] at this
    have o := fun i => hLocal59 i _ (h i) x (kt.2.1 i) kt.1
    exact uniform_basis_bound_of_pow this k hMulLe (Function.ne_iff.2 ⟨0, pow_ne_zero _ (o 0).1⟩) (Fin.forall_fin_two.2
      ⟨(o 0).2.elim fun j a => ⟨.inr j, congrArg (· ^ k) a⟩, (o 1).2.elim fun j a => ⟨.inl j, congrArg (· ^ k) a⟩⟩)
  obtain ⟨hOneLeITwo, hAlphaLe, -, hPlBound, hPlSpec⟩ := pl i l h
  obtain ⟨m, o, φ, sp, hφ⟩ := index_branch_basis_change_explicit i D ι Y t _ l _ _ _ M k s down2 hConstApproach ex ⟨hOneLeITwo.1, hOneLeITwo.2.1, denomBound_mono hOneLeITwo.2.2 (by omega)⟩ hAlphaLe M0 (by omega) (ok i l h)
    fun H φ ι' s B' j l' a b d e f h => (hPlSpec H φ ι' s B' j l' a b d e f h).imp fun _ => .imp_left (le_trans' (by gcongr <;> omega))
  have hYBound := hYRest 1 (by omega) _ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  refine ⟨m, φ, le_trans (by exact_mod_cast o.trans (by rw [one_mul]; gcongr; omega)) hYBound, sp, fun y f s' => ?_⟩
  obtain ⟨n1, j, a⟩ := hLocal59 i l h y f s'
  refine ⟨pow_ne_zero _ n1, uniform_basis_bound_of_pow (hφ T y f s') 1 hYBound (Function.ne_iff.2 ⟨none, pow_ne_zero _ n1⟩) ?_, fun γ m => ?_⟩
  · rintro (_ | j')
    exacts [⟨.inl j, (congrArg (· ^ k) a).trans (pow_one _).symm⟩, ⟨.inr j', (pow_one _).symm⟩]
  obtain ⟨ψ, is⟩ := hPlBound γ (hImgMem m) T y f s'.1
  have h' := conj3 A.fourPermutations inner_frame_apply_eq_matrix_sum s (hImgMem m) h
  have f' := (action_mem_fixedLocus (hImgMem m) ⟨s'.1.1, f⟩).2
  obtain ⟨hIdx, j', a'⟩ := hLocal59 i _ h' _ f' (subFamily_action (hImgMem m) s')
  exact uniform_basis_bound_of_pow (hTransfer i i _ _ γ T y ψ h h' (hImgMem m) f f' s' is) k hMulLe (Function.ne_iff.2 ⟨0, pow_ne_zero _ hIdx⟩) (Fin.forall_fin_two.2
    ⟨⟨.inl j', congrArg (· ^ k) a'⟩, .inr j, (congrArg₂ (· * · ^ k) (pow_mul _ _ _) a).trans (mul_pow _ _ _).symm⟩)
omit C in
theorem further_properties_assembly (cn : ProjectiveThetaImageInvariance) (mu : nearIntegerCongruenceMembership) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (symplecticPeriodLift_holds : boundedFieldConstructionExplicit) (canonical_height_bound_proof : periodImagDetFactorIdentity) (weight_basis_from_core_statements : jacobianPowerRepresentationExplicit) (reduction_chain : PureShimura2.FurtherProperties.thetaCharScaledColumnBound) (weight_basis_assembly : PureShimura2.FurtherProperties.thetaRatioActionHeightBound) (hFinMod : PureShimura2.FurtherProperties.integralBasisChangeOfIrreducible)
    (inr : PureShimura2.FurtherProperties.integralBasisChangeInduction) : PureShimura2.FurtherProperties.gradedFamilyExistence := fun D₀ y₀ t₀ cr n => by
  obtain ⟨W, symplecticPeriodLift_holds⟩ := symplecticPeriodLift_holds D₀ y₀ t₀ cr
  obtain ⟨c, q, η, hEtaSpec, symplecticPeriodLift_holds⟩ := symplecticPeriodLift_holds n
  obtain ⟨_, _, _, _, _, _, C⟩ := cr
  choose w _ w0 h using fun g => (graded_family_exists_explicit W hStepBound19 adic_lift_theorem uniform_bound_assembly C.cut n cn mu inner_frame_apply_eq_matrix_sum canonical_height_bound_proof weight_basis_from_core_statements reduction_chain weight_basis_assembly hFinMod inr c g q).ex
  choose e _ h using fun g => (h g).ex
  have p := Finset.prod_pos fun g (_ : g ∈ Finset.range (c + 1)) => w0 g
  refine ⟨(∏ g ∈ Finset.range (c + 1), w g + 1 + 2) * ∑ g ∈ Finset.range (c + 1), e g, .intro (∏ g ∈ Finset.range (c + 1), w g, η)
    (b := show PureShimuraBounds2.WeightedTensor.FieldInequalityAt _ ((PureShimuraBounds2.WeightedTensor.Condition (∏ g ∈ Finset.range (c + 1), w g)).conj2 (PureShimuraBounds2.WeightedTensor.Lower η)) _ from inferInstance) ⟨⟨p, hEtaSpec⟩,
    fun D ι X t s down2 hLeY ex M k B T M0 hCubeMul => ?_⟩⟩
  obtain ⟨g, gc, α, r, τ, hkLe3, pl⟩ := symplecticPeriodLift_holds D ι X t B s down2 hLeY ex
  replace gc := Finset.mem_range_succ_iff.2 gc
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem w gc
  have l : u ≤ ∏ g ∈ Finset.range (c + 1), w g := Nat.le_of_dvd p (Dvd.intro_left _ hu.symm)
  have := budget (x := u * k) (t := X + M + k + B + T) (by
    rw [pow_succ]; exact Nat.mul_le_mul (l.trans (scale_le_level_bound _ _)) (by omega)) (Nat.zero_le _) le_rfl (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) gc))
  refine (congrArg (fun a => ∃ F, StructuralData D _ t η _ B T a _ F) ((congrArg (· * k) hu).trans (mul_assoc _ _ _))).mpr
    (h g η D ι X t B α r τ M (u * k) T s down2 hLeY ex M0 hCubeMul hkLe3 pl _ (le_trans ?_ (this.trans_eq (by push_cast; rfl))))
  exact_mod_cast Nat.pow_le_pow_left (by omega) _
end PureShimura2.ModularFunctionBounds.Ab.H
