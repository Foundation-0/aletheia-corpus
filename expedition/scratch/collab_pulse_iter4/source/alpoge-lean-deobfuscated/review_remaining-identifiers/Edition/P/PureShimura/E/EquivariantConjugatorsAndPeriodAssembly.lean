/- Reading edition
Establishes bound monotonicity for period-comparison and datum-embedding predicates,
constructs congruence-equivariant rational conjugators and iterated polynomial-growth
envelopes, and combines them to prove the main period-lift statement.
-/

import P.PureShimura.S.SymplecticIsogenyAndCongruenceLift
import P.PureShimura.U.UniformConjugatorBoundStatement

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.WeightProof
open Matrix SubmoduleModel GradedRelations
open W (reindexRat realSquareMatrix FrameworkConditions IsTrivialOn hasBoundedDenominator isIrreducibleDatum AdmissibleExtension)
open SubdataAndModularForms (Db neatCompatibleMonoid HasCompatibleGaloisLift queryKey AuxiliaryPolynomialExistence4)
variable {m X Y B : ℕ} {D D₀ : Datum2} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {y : Vec2 D.n ℝ} {q : ℚ} {α : SquareMatrix D.n ℚ} {γ : IntGL D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem mono29 (R : HasLocalFactorNetwork ρ ψ a z y t e X q) (l : X ≤ Y) : HasLocalFactorNetwork ρ ψ a z y t e Y q :=
  let ⟨b, c, d, f, g, h⟩ := R.den
  { R with
    cut := ⟨R.cut.1, R.cut.2.1, R.cut.2.2.1.trans (Nat.cast_le.2 l), R.cut.2.2.2⟩
    den := ⟨fun k => mono44 (b k) l, mono44 c l, mono44 d l, f, g.trans (Nat.cast_le.2 l), fun i => ⟨mono44 (h i).1 l, mono44 (h i).2 l⟩⟩
    trace_height_bound := ⟨R.trace_height_bound.1, R.trace_height_bound.2.1, fun v => (R.trace_height_bound.2.2 v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (GaloisTransferData.domainPairMatrix_nonneg R.cut.2.1 v))⟩ }
theorem periodComparison_mono {m₀ ρ₀ backMap a₀ z₀ e₀} (h : shareChannel (m₀ := m₀) ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e X) (l : X ≤ Y) : shareChannel ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e Y :=
  h.imp fun _ k => ⟨fun b => ⟨(k.1 b).1, fun d => mono44 ((k.1 b).2.1 d) l, (k.1 b).2.2⟩, k.2⟩
theorem datumEmbedding_mono (h : AdmissibleExtension D₀ D ι X X) (l : X ≤ Y) : AdmissibleExtension D₀ D ι Y Y :=
  ⟨mono44 h.1 l, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 l), h.2.2.2.2.2⟩
theorem boundedConjugator_left_mul (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (s : isIrreducibleDatum D) (h : γ ∈ D.level2 3) (n : neatCompatibleMonoid D B α) : neatCompatibleMonoid D B (queryKey γ * α) := by
  choose A hA using (((L.canonical_heights_holds3 D 3).1 γ).1 h).2
  refine ⟨GaloisTransferData.basisChange_mul (isAutomorphism_of_congruence h) n.1, realCast_mul2 _ α ▸ SubdataAndModularForms.A.mul_mem_component (inner_frame_apply_eq_matrix_sum D _ 1 s (isAutomorphism_of_congruence h) (Nat.coprime_one_left 3) ?_) n.2.1,
    one_mul B ▸ heightDominated_mul (GaloisTransferData.denomBound_intCast _) n.2.2⟩
  convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
  simp only [Matrix.sub_apply, Matrix.one_apply] at this
  push_cast at this
  simp [queryKey, Matrix.one_apply, this]
theorem exists_conjugation_section (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (s : isIrreducibleDatum D) (B : ℕ) (t : SquareMatrix D.n ℚ) : ∃ α : SquareMatrix D.n ℚ → SquareMatrix D.n ℚ, ∀ l, HasCompatibleGaloisLift D B t l → neatCompatibleMonoid D B (α l) ∧
    l * α l = α l * t ∧ ∀ γ ∈ D.level2 3, ∃ γ' ∈ D.level2 3, queryKey γ * α l = queryKey γ' * α (queryKey γ * l * queryKey γ⁻¹) := by
  let P := fun l α => neatCompatibleMonoid D B α ∧ ∃ γ ∈ D.level2 3, l * (queryKey γ * α) = queryKey γ * α * t
  have c : ∀ γ (M : SquareMatrix D.n ℚ), queryKey γ⁻¹ * (queryKey γ * M) = M := fun γ M => by rw [← mul_assoc, (mul_inv_cast2 γ).2, one_mul]
  have p : ∀ l, ∀ γ ∈ D.level2 3, P (queryKey γ * l * queryKey γ⁻¹) = P l := fun l γ h => funext fun α => propext (and_congr_right fun _ =>
    ⟨fun ⟨δ, u, v⟩ => ⟨γ⁻¹ * δ, mul_mem (inv_mem h) u, by simpa only [intMatrixToRat_mul, mul_assoc, c] using congrArg (queryKey γ⁻¹ * ·) v⟩,
      fun ⟨δ, u, v⟩ => ⟨γ * δ, mul_mem h u, by simpa only [intMatrixToRat_mul, mul_assoc, c] using congrArg (queryKey γ * ·) v⟩⟩)
  have k : ∀ l, HasCompatibleGaloisLift D B t l → P l (Classical.epsilon (P l)) := fun l ⟨α, u, v⟩ => Classical.epsilon_spec (p := P l)
    ⟨α, u, 1⁻¹ * 1, mul_mem (inv_mem (one_mem _)) (one_mem _), by rwa [intMatrixToRat_mul, mul_assoc, c]⟩
  choose! δ u v using fun l h => (k l h).2
  exact ⟨fun l => queryKey (δ l) * Classical.epsilon (P l), fun l h => ⟨boundedConjugator_left_mul inner_frame_apply_eq_matrix_sum s (u l h) (k l h).1, v l h, fun γ m =>
    ⟨γ * δ l * (δ _)⁻¹, mul_mem (mul_mem m (u l h)) (inv_mem (u _ (conj_congruence SubdataAndModularForms.A.fourPermutations inner_frame_apply_eq_matrix_sum s m h))), by
      simp only [p l γ m]; simp only [intMatrixToRat_mul, mul_assoc, c]⟩⟩⟩
theorem expTower (C : ℕ) : ∃ (u : ℕ → ℕ) (c : ℕ), C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), _, ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (GaloisTransferData.scale_le_level_bound _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem symplecticPeriodLift_holds (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (hyPolar : AuxiliaryPolynomialExistence4) (hBridge5 : GlobalPositivityFromOnePoint) (channelSide : linearGrowth) (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (rank_gap_of_global_positivity : rankDropBound) (bounded_equiv_of_indep_specialization : ClassificationStatement) (exists_bounded_choice : symplecticPeriodRealization) (reduction_framework_holds : BoundedCenterConfiguration) (hStab2 : CommutantLifting.UniformConjugatorBound) :
    boundedFieldConstruction := by
  rintro D₀ y₀ t₀ ⟨m₀, ρ₀, backMap, a₀, z₀, e₀, chartData2⟩
  choose H φ₀ c₀ y' s₀ h1 h2 H₁ φ₁ c₁ e₁ h4 h5 h6 h7 using chartData2.sub
  refine ⟨⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩, fun n => ?_⟩
  obtain ⟨c1, q, channelSide⟩ := channelSide _ _ _ _ _ _ _ _ _ chartData2 (hBridge5 _ _ _ _ _ _ _ _ _ chartData2) n
  obtain ⟨η, hEtaSpec, rank_gap_of_global_positivity⟩ := rank_gap_of_global_positivity _ _ _ _ _ _ _ _ _ chartData2
  obtain ⟨c2, _, -, reduction_framework_holds⟩ := reduction_framework_holds _ _ _ chartData2.cut n
  choose finiteness_branch_of_auxiliary_results exists_int_lift_of_reduction using exists_int_lift_of_reduction n
  choose slotLabels exists_bounded_choice using exists_bounded_choice
  choose widthFactor hyPolar using sym hyPolar
  choose hPowerLower2 hStab2 using fun i j => hStab2 _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ chartData2 (h1 i) (h2 i) (h4 i j) (h5 i j) (h6 i j) (h7 i j) n
  obtain ⟨C, hC⟩ := Finite.exists_le fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + finiteness_branch_of_auxiliary_results x.1 + slotLabels x.1 + widthFactor x.1 + hPowerLower2 x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1
  obtain ⟨u, c, hUProp, weightedMonomial, u1, hCProp⟩ := expTower C
  refine ⟨c, q, η, hEtaSpec, fun D ι X t B s l quarterMin ex => ?_⟩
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
  have fin : ∀ T {k}, k ≤ C → (u (u (u (X + B))) + 2) ^ k ≤ (X + B + T + 2) ^ c := fun T k h => (hCProp (Nat.le_add_right _ _) h).trans
    ((weightedMonomial (weightedMonomial (weightedMonomial (weightedMonomial (Nat.le_add_right _ T))))).trans (u1 _).2.2.2)
  replace R := mono29 R (hCProp (Y := X + B) (by omega) (by omega))
  replace hRSpec := periodComparison_mono hRSpec (hCProp (Y := X + B) (by omega) (by omega))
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
    replace b2 := mono44 b2 (hCProp (Y := u (X + B)) (by omega) (by omega))
    obtain ⟨S, S', F, d, d'⟩ := hyPolar m ψ e' g g' _ p.cm.1 p.cm.2.1 (mono44 R.den.2.1 (by omega)) (mono44 R.den.2.2.1 (by omega)) b2 V.id.1
      V.id.2.1 (V.id.2.2.2.trans (rk i))
    exact ⟨e', S, S', b1, b2, first_index_card_le_two_pow_T, V, F, mono44 d (hCProp (by omega) (by omega)), mono44 d' (hCProp (by omega) (by omega))⟩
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
    have b := hCProp (A := u (X + B) + u (u (X + B))) (Y := u (u (X + B))) (c' := slotLabels m) (by omega) (by omega)
    refine ⟨_, period_points_close R (V _ _ (h 0)) (F _ _ (h 0)) (hTraceBounds 0).1 (V _ _ (h 1)) (F _ _ (h 1)) (hTraceBounds 1).1 (hx 0) (hx 1) (hPowEq19 _ _ (h 1)) (hMulLe18 _ _ (h 0))
      (mono44 a1 b) a2 (by rw [a3, ← mul_assoc, ← mul_assoc, hBlockIdem]) (by rw [a3, mul_assoc, hBlockIdem]) hMulLeftLe ?_
      (hUniform.trans (by exact_mod_cast b)) (fin T (by omega))⟩
    rw [coordIndex5, mul_assoc, mul_nonsing_inv_cancel_left _ _ (by
      rw [det_fromBlocks_zero₂₁, ← J_transpose, det_transpose]; exact p.cm.2.1.isUnit.mul (isUnit_det_J _ _))]
  · obtain ⟨hFirstPart, hSecondPart, hThirdPart⟩ := (reduction_framework_holds i).2.2.2.2 B l h
    have := hCProp (A := X + B) (Y := X + B) (c' := c2) (by omega) (by omega)
    have b := hCProp (A := u (X + B)) (Y := u (u (X + B))) (c' := slotLabels m) (by omega) (by omega)
    exact intCast_mulVec_eq R (V i l h) (F i l h) (hTraceBounds i).1 ⟨hFirstPart, hSecondPart, mono44 hThirdPart (by omega)⟩ (hPowEq19 i l h) (hMulLe18 i l h) (by omega) (hTraceBounds i).2.1
      (fun A v => ⟨((hTraceBounds i).2.2 A v).1.trans (by exact_mod_cast b), ((hTraceBounds i).2.2 A v).2⟩) (fin 0 (by omega))
  · have h' := conj_congruence SubdataAndModularForms.A.fourPermutations inner_frame_apply_eq_matrix_sum s hGlConj h
    obtain ⟨γ', m', v⟩ := (hα i l h).2.2 γ hGlConj
    obtain ⟨A, a1, a2, a3, hMulLeftLe⟩ := hUpperSpec γ hGlConj
    have o := GaloisTransferData.mul_inv_cancel2 (hα i _ h').1.1
    have b := hCProp (A := u (X + B)) (Y := u (X + B)) (c' := finiteness_branch_of_auxiliary_results m) (by omega) (by omega)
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
  have v1 := weightedMonomial (weightedMonomial (Nat.le_add_right (X + B) B'))
  have v2 := (u1 (X + B + B')).2.1
  have v3 := (u1 (u (X + B + B'))).2.1
  have hThirdMono := (u1 (u (u (X + B + B')))).1
  have := hC i j
  exact ⟨d, d2.trans ((Nat.mul_le_mul (Nat.mul_le_mul (d1.trans (hCProp (by omega) (by omega))) (Nat.mul_le_mul (weightedMonomial v1) (weightedMonomial v1)))
    (by omega)).trans ((u1 _).2.2.1.trans (u1 _).2.2.2)), d3⟩

end PureShimura2.ModularFunctionBounds.WeightProof
