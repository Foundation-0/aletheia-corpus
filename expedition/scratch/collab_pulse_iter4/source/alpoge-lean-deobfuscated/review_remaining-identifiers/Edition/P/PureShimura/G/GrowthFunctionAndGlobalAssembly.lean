/- Reading edition
Constructs a monotone growth function dominating iterated compositions by a polynomial,
and combines many framework hypotheses into the final global statement.
-/

import P.PureShimura.E.EquivariantConjugatorsAndPeriodAssembly
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.R.RationalBoundsAndUniformTransfer
import P.PureShimura.U.UniformisationStatementVariants
import P.PureShimura.E.ExplicitWeightBasisStatements
import P.PureShimura.E.ExplicitModularApproximationStatements
import P.PureShimura.C.CompositeFiltrationTransportStatement
import P.PureShimura.S.SymplecticSplittingHeightBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.WeightProof
open Matrix SubmoduleModel GradedRelations
open W (reindexRat realSquareMatrix FrameworkConditions IsTrivialOn hasBoundedDenominator isIrreducibleDatum AdmissibleExtension)
open SubdataAndModularForms (Db neatCompatibleMonoid HasCompatibleGaloisLift queryKey AuxiliaryPolynomialExistence4 boundedSymplecticBasisChange)
variable {m X Y B : ℕ} {D D₀ : Datum2} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {y : Vec2 D.n ℝ} {q : ℚ} {α : SquareMatrix D.n ℚ} {γ : IntGL D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem exists_monotone_growth_function (C : ℕ) : ∃ (u : ℕ → ℕ), PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition C) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), ((((1 + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4), ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (GaloisTransferData.scale_le_level_bound _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem global_assembly_holds (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (hyPolar : boundedSymplecticBasisChange) (hBridge5 : GlobalPositivityFromOnePoint) (channelSide : localNetworkTransferExplicit) (exists_int_lift_of_reduction : boundedResidueBasisDegreeExplicit) (rank_gap_of_global_positivity : rankDropBoundExplicit) (bounded_equiv_of_indep_specialization : ClassificationStatement) (exists_bounded_choice : symplecticPeriodRealizationExplicit) (reduction_framework_holds : CenterConfigurationExplicitStatement) (hStab2 : CommutantLifting.CompositeTransportStatement) :
    boundedFieldConstructionExplicit := by
  intro D₀ y₀ t₀ cr
  obtain ⟨m₀, ρ₀, hRhoSpec, a₀, z₀, e₀, chartData2, hLocalSpec, sub⟩ := PureShimuraBounds2.WeightedTensor.exists_reduction_data_bounded cr
  choose H φ₀ c₀ y' s₀ h1 h2 hLtBound3 H₁ φ₁ c₁ e₁ h4 h5 h6 h7 hStrictBound9 using sub
  replace hLocalSpec := hLocalSpec.le
  replace hLtBound3 := fun i => (hLtBound3 i).le
  replace hStrictBound9 := fun i j => (hStrictBound9 i j).le
  refine .intro ⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩ (b := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.mono (j := 0) ⟨fun R s i =>
    ⟨hLtBound3 i R s.2, fun j => ⟨R, le_rfl, _, _, _, h4 i j, (hStrictBound9 i j R s.2).1⟩⟩⟩ (Nat.zero_le _)) fun n => ?_
  have hModelRel : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound D₀ y₀ t₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.residualTerm2 ρ₀ hRhoSpec a₀ y₀ z₀ t₀ e₀) 0 := ⟨fun R s => hLocalSpec R s.1.2⟩
  have hBlockRel : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound D₀ y₀ t₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.Condition m₀) 0 := ⟨fun R s => (hLocalSpec R s.1.2).2.1⟩
  obtain ⟨c1, q, channelSide⟩ := channelSide _ _ _ _ _ _ _ _ _ chartData2 (hBridge5 _ _ _ _ _ _ _ _ _ chartData2) n
  obtain ⟨η, hEtaSpec, rank_gap_of_global_positivity⟩ := rank_gap_of_global_positivity _ _ _ _ _ _ _ _ _ chartData2
  obtain ⟨c2, _, -, reduction_framework_holds⟩ := reduction_framework_holds _ _ _ chartData2.cut n
  choose finiteness_branch_of_auxiliary_results hTrace2 exists_int_lift_of_reduction using fun m => (exists_int_lift_of_reduction n m).ex
  choose slotLabels hGammaBounds exists_bounded_choice using fun m => (exists_bounded_choice m).ex
  choose widthFactor hGammaAux10 hyPolar using fun m => (symplectic_splitting_height_bound hyPolar m).ex
  choose hPowerLower2 hChooseSpec hStab2 using fun i j => (hStab2 _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ chartData2 (h1 i) (h2 i) (h4 i j) (h5 i j) (h6 i j) (h7 i j) n).ex
  replace hChooseSpec : ∀ i j, PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound D₀ y₀ t₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.Condition (hPowerLower2 i j)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 72) := fun i j => ⟨fun R s => (hChooseSpec i j).le R
    ⟨hLocalSpec R s.1.2, (hLtBound3 i R s.1.2).1, (hLtBound3 i R s.1.2).2.2.1, (hStrictBound9 i j R s.1.2).1.1, (hStrictBound9 i j R s.1.2).1.2.1, (hStrictBound9 i j R s.1.2).2, s.2⟩⟩
  obtain ⟨C, hC⟩ := PureShimuraBounds2.WeightedTensor.Decomposition3.exists_uniform_bound_of_fintype ((PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound D₀ y₀ t₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 73) (fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + finiteness_branch_of_auxiliary_results x.1 + slotLabels x.1 + widthFactor x.1 + hPowerLower2 x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1) fun _ => inferInstance
  obtain ⟨u, c, hUProp, hCProp, u1, hLeMul⟩ := exists_monotone_growth_function C
  refine ⟨c, q, η, hEtaSpec, fun D ι X t B s l quarterMin ex => ?_⟩
  clear hLocalSpec hLtBound3 hStrictBound9 hModelRel hBlockRel hTrace2 hGammaBounds hGammaAux10 hChooseSpec
  obtain ⟨m, ρ, ψ, a, z, e, R, hRSpec⟩ := channelSide D ι X t s l quarterMin ex
  replace hC := fun i j => hC (⟨m, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero fun z => chartData2.cut.chartData2.1.1
    (funext fun i => (i.cast z).elim0))).trans (hRSpec.elim fun _ k => k.2.le.trans (Nat.mul_le_mul_left _ l)))⟩, i, j)
  have hc := hC 0 0
  simp only at hC hc
  obtain ⟨-, -, hBoundCore, reduction_framework_holds⟩ := reduction_framework_holds D ι X t s l quarterMin ex
  have hFirstStep := (u1 (X + B)).2.1
  have y2 := (u1 (u (X + B))).2.1
  have hThirdStep := (u1 (u (u (X + B)))).2.1
  have hSecondMono := (u1 (u (X + B))).1
  have fin : ∀ T {k}, k ≤ C → (u (u (u (X + B))) + 2) ^ k ≤ (X + B + T + 2) ^ c := fun T k h => (hLeMul (Nat.le_add_right _ _) h).trans
    ((hCProp (hCProp (hCProp (hCProp (Nat.le_add_right _ T))))).trans (u1 _).2.2.2)
  replace R := mono29 R (hLeMul (Y := X + B) (by omega) (by omega))
  replace hRSpec := periodComparison_mono hRSpec (hLeMul (Y := X + B) (by omega) (by omega))
  replace quarterMin := datumEmbedding_mono quarterMin (show X ≤ u (X + B) by omega)
  have p := R.pair.1
  obtain ⟨-, -, hLowerSpec, hUpperSpec⟩ := exists_int_lift_of_reduction m D _ _ _ _ _ _ _ _ _ l R
  obtain ⟨w, hWSpec, bounded_equiv_of_indep_specialization⟩ := (bounded_equiv_of_indep_specialization n m).choose_spec D _ _ _ _ _ _ _ _ _ l R hBoundCore
  obtain ⟨g', hGSpec, σ, Z, hTraceBounds, exists_bounded_choice⟩ := exists_bounded_choice m ψ a _ w p.cm.1 p.cm.2.1 p.cm.2.2.1 p.cm.2.2.2.1 R.den.2.1 R.den.2.2.1 R.den.2.2.2.1
    R.den.2.2.2.2.1 hWSpec ⟨_, hOrderAux R R.cut.2.1, (mem_adjoin R R.cut.2.1).trans (mul_neg _ _)⟩
  obtain ⟨g, hg⟩ := even_rank_of_symplectic_projection (p.inv 0).2.2.2.1 p.cm.1 p.cm.2.1 (p.inv 0).2.2.2.2.1
  have rk : ∀ i, (e i).rank = 2 * g := Fin.forall_fin_two.2 ⟨by omega, by rw [← p.cross.1]; omega⟩
  have hRankLe := rank_le_width (e 0)
  choose α hα using fun i => exists_conjugation_section inner_frame_apply_eq_matrix_sum s B (t i)
  have key : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∃ e' S S', HasIntertwiningLift ρ ψ a (realSquareMatrix (α i l)) (e i) e' ∧ hasBoundedDenominator (u (u (X + B))) e' ∧ (∀ γ ∈ D.level2 3,
      queryKey γ * α i l * t i * (α i l)⁻¹ = α i l * t i * (α i l)⁻¹ * queryKey γ → HasIntertwiningLift ρ ψ a (realSquareMatrix (queryKey γ * α i l)) (e i) e') ∧
      logT ρ ψ a e' z e (reindexRat ι y₀) q i l ∧ IsLiftCompatible (g := g + g') (g' := g') ψ e' S S' ∧ Db (u (u (u (X + B)))) S ∧ Db (u (u (u (X + B)))) S' :=
    fun i l h => by
    obtain ⟨e', b1, b2, first_index_card_le_two_pow_T⟩ := hLowerSpec B _ i (hα i l h).1
    have o := ((reduction_framework_holds i).2.2.2.2 B l h).1
    have V := affineLineGrading R (hα i l h).1 (hα i l h).2.1 ⟨⟨isUnit_det_of_right_inverse (GaloisTransferData.cast_isAutomorphism o).e, (GaloisTransferData.cast_isAutomorphism o).h⟩, o.2.2.2⟩ b1
    replace b2 := mono44 b2 (hLeMul (Y := u (X + B)) (by omega) (by omega))
    obtain ⟨S, S', F, d, d'⟩ := hyPolar m ψ e' g g' _ p.cm.1 p.cm.2.1 (mono44 R.den.2.1 (by omega)) (mono44 R.den.2.2.1 (by omega)) b2 V.id.1
      V.id.2.1 (V.id.2.2.2.trans (rk i))
    exact ⟨e', S, S', b1, b2, first_index_card_le_two_pow_T, V, F, mono44 d (hLeMul (by omega) (by omega)), mono44 d' (hLeMul (by omega) (by omega))⟩
  choose! e' S S' k1_2 k2 hLower8 V F hPowEq19 hMulLe18 using key
  refine ⟨g + g', by omega, α, fun i l k => exceptionRateNNReal (S i l) (S' i l) (ρ k, 0), fun i l => periodPoint2 ρ z (S i l) (S' i l) (σ i), fun l T x h k => ?_,
    fun i l h => ⟨(hα i l h).1, (hα i l h).2.1, ?_, fun γ hGlConj T y f k => ?_, fun H' φ ι' s' B' j l' b1 b2 first_index_card_le_two_pow_T hCostLeSize hSizeLePow hFirstBound => ?_⟩⟩
  · have hx : ∀ i, x ∈ IsTrivialOn D (realSquareMatrix (l i)) := fun i => ⟨k.1.1.1, k.2.1 i⟩
    have r := rank_gap_of_global_positivity D ι _ t m ρ ψ a z e q quarterMin ex R hRSpec B T (fun i => α i (l i)) l (fun i => e' i (l i)) x
      (fun i => ⟨(hα i _ (h i)).1, (hα i _ (h i)).2.1, k1_2 i _ (h i)⟩) k
    choose f f1 using fun i => ((V i _ (h i)).mv x (hx i)).1
    obtain ⟨φ, φ', a1, a2, a3, hMulLeftLe, hUniform⟩ := exists_bounded_choice _ _ (fun i => e' i (l i)) _ (hOrderAux R k.1.1.1) (commute_doubledPeriodMatrix p (.refl _) (commute_productMultiplicity_a p x).symm).symm
      (intertwining_neg_iff.1 (doubledPeriod_isAntiIntertwining p x)) (fun i => let ⟨_, b, c, d, _⟩ := (V i _ (h i)).mv x (hx i); let ⟨b', c', d', _⟩ := (V i _ (h i)).id
        ⟨b', c', d', k2 i _ (h i), c.symm, b, d⟩) (by rw [(V _ _ (h 0)).id.2.2.2, (V _ _ (h 1)).id.2.2.2, rk, rk]) r (bounded_equiv_of_indep_specialization f _ x f1 r)
    have hBlockIdem : ∀ i, fromBlocks (e' i (l i)) 0 0 (1 : Siegel2.MatrixFamily g' ℚ) * fromBlocks (e' i (l i)) 0 0 1 = fromBlocks (e' i (l i)) 0 0 1 :=
      fun i => by simp [fromBlocks_multiply, (V i _ (h i)).id.1]
    have b := hLeMul (A := u (X + B) + u (u (X + B))) (Y := u (u (X + B))) (c' := slotLabels m) (by omega) (by omega)
    refine ⟨_, period_points_close R (V _ _ (h 0)) (F _ _ (h 0)) (hTraceBounds 0).1 (V _ _ (h 1)) (F _ _ (h 1)) (hTraceBounds 1).1 (hx 0) (hx 1) (hPowEq19 _ _ (h 1)) (hMulLe18 _ _ (h 0))
      (mono44 a1 b) a2 (by rw [a3, ← mul_assoc, ← mul_assoc, hBlockIdem]) (by rw [a3, mul_assoc, hBlockIdem]) hMulLeftLe ?_
      (hUniform.trans (by exact_mod_cast b)) (fin T (by omega))⟩
    rw [coordIndex5, mul_assoc, mul_nonsing_inv_cancel_left _ _ (by
      rw [det_fromBlocks_zero₂₁, ← J_transpose, det_transpose]; exact p.cm.2.1.isUnit.mul (isUnit_det_J _ _))]
  · obtain ⟨hFirstPart, hSecondPart, hThirdPart⟩ := (reduction_framework_holds i).2.2.2.2 B l h
    have := hLeMul (A := X + B) (Y := X + B) (c' := c2) (by omega) (by omega)
    have b := hLeMul (A := u (X + B)) (Y := u (u (X + B))) (c' := slotLabels m) (by omega) (by omega)
    exact intCast_mulVec_eq R (V i l h) (F i l h) (hTraceBounds i).1 ⟨hFirstPart, hSecondPart, mono44 hThirdPart (by omega)⟩ (hPowEq19 i l h) (hMulLe18 i l h) (by omega) (hTraceBounds i).2.1
      (fun A v => ⟨((hTraceBounds i).2.2 A v).1.trans (by exact_mod_cast b), ((hTraceBounds i).2.2 A v).2⟩) (fin 0 (by omega))
  · have h' := conj_congruence SubdataAndModularForms.A.fourPermutations inner_frame_apply_eq_matrix_sum s hGlConj h
    obtain ⟨γ', m', v⟩ := (hα i l h).2.2 γ hGlConj
    obtain ⟨A, a1, a2, a3, hMulLeftLe⟩ := hUpperSpec γ hGlConj
    have o := GaloisTransferData.mul_inv_cancel2 (hα i _ h').1.1
    have b := hLeMul (A := u (X + B)) (Y := u (X + B)) (c' := finiteness_branch_of_auxiliary_results m) (by omega) (by omega)
    have := hLower8 i _ h' γ' m' (by
      rw [← (hα i _ h').2.1, mul_assoc _ (α i _) _⁻¹, o, mul_one, ← v, mul_assoc (queryKey γ) (α i l), ← (hα i l h).2.1, ← mul_one (queryKey γ'), ← o,
        ← mul_assoc (queryKey γ'), ← v]
      simp only [mul_assoc, ← mul_assoc (queryKey γ⁻¹), (mul_inv_cast2 γ).2, one_mul])
    rw [← v, realCast_mul2] at this
    have hy := arithmeticAction_mem_conj_locus hGlConj (show y ∈ IsTrivialOn D (realSquareMatrix l) from ⟨k.1, f⟩)
    rw [← reindex_eq_action] at hy ⊢
    exact indicatorWeight R (V i l h) (F i l h) (hTraceBounds i).1 (V i _ h') (F i _ h') ⟨k.1, f⟩ hy (hPowEq19 i _ h') (hMulLe18 i l h) (mono44 (k2 i l h) (by omega)) a1
      ((add_le_add_left a2 _).trans (by exact_mod_cast (by omega : (u (X + B) + 2) ^ finiteness_branch_of_auxiliary_results m + (g' + g') ≤ u (u (u (X + B)))))) a3
      (fun x => (hMulLeftLe x).trans (by rw [← reindex_eq_action]; rfl)) (k1_2 i l h) this (fin T (by omega))
  obtain ⟨d₀, d0, d1, hStab2⟩ := hStab2 i j D ι (u (u (X + B)) + B') t m ρ ψ a z e q _ l _ H' φ ι' s' l' ‹_› (datumEmbedding_mono quarterMin (by omega)) ex
    (mono29 R (by omega)) (periodComparison_mono hRSpec (by omega)) ⟨(hα i l h).1.1, (hα i l h).1.2.1, mono44 (hα i l h).1.2.2 (by omega)⟩ (hα i l h).2.1
    (k1_2 i l h) (mono44 (k2 i l h) (by omega)) b1 b2 first_index_card_le_two_pow_T (datumEmbedding_mono hCostLeSize (by omega)) hSizeLePow (mono28 hFirstBound (by omega))
  obtain ⟨d, d2, d3⟩ := sector_and_auxiliary_inputs R (V i l h) (F i l h) (hTraceBounds i).1 (hPowEq19 i l h) (hMulLe18 i l h) ((Set.image_mono fun _ v => And.left v).trans b1.commutant_bound_of_pow_sub.le) d0
    fun N G n0 => hStab2 N G _ n0 rfl
  have v1 := hCProp (hCProp (Nat.le_add_right (X + B) B'))
  have v2 := (u1 (X + B + B')).2.1
  have v3 := (u1 (u (X + B + B'))).2.1
  have hThirdMono := (u1 (u (u (X + B + B')))).1
  have := hC i j
  exact ⟨d, d2.trans ((Nat.mul_le_mul (Nat.mul_le_mul (d1.trans (hLeMul (by omega) (by omega))) (Nat.mul_le_mul (hCProp v1) (hCProp v1)))
    (by omega)).trans ((u1 _).2.2.1.trans (u1 _).2.2.2)), d3⟩
end PureShimura2.ModularFunctionBounds.WeightProof
