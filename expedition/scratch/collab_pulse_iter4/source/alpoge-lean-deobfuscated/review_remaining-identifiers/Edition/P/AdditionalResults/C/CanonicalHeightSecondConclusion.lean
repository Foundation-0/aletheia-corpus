/- Reading edition
Combines four auxiliary hypotheses to derive the second intermediate conclusion in the
canonical height argument.
-/

import P.Heights.P.PeriodRepresentationsAndHeightTransfer
import P.Heights.C.ComplexUniformizationAndGaloisAction
import P.Heights.A.AdditionLawDescentByDensity
import P.Periods.T.ThetaJetSeriesConvergence
import P.AdditionalResults.L.LevelFourThetaTorsionRealization
set_option autoImplicit false

open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix CanonicalHeights2.P.ComplexUniformization2 in
open ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm (ValuesConjugate) in
open PeriodLatticeRealization.UniformExplicitBoundsForm (levelFourTheta) in
theorem CanonicalHeights2.P.snd (period_matrices_of_integral_pairing : CanonicalHeights2.IntegralPolarizationPeriodReduction) (level_four_theta_of_hermitian_lifts : CanonicalHeights2.ThetaGaloisLawOnTorsion) (eight_block_decomp_of_endomorphism_push : CanonicalHeights2.EightBlockHomDecomposition) (preserves_pairing_of_additivity : CanonicalHeights2.GaloisCompatibleHomCoordinates) : CanonicalHeights2.EquivariantPeriodProjectionAndLift := by
  intro K _ A m c s
  have hPeriodSg := s.hFinMod.sg
  have hEmbSg := s.emb.tr.sg
  obtain ⟨Λ, hΛ, hParametrization⟩ := exists_level_four_parametrization hPeriodSg
  obtain ⟨P, hP⟩ := hPeriodSg.exists_differential_equiv_rat
  obtain ⟨P₀, hP₀⟩ := InducedByPeriodMap.ofList2 hEmbSg
  have on : ∀ z, ∃ b, remaining_condition s.W b = z := hP ▸ P.surjective
  have ad : ∀ a b, remaining_condition s.W (a + b) = remaining_condition s.W a + remaining_condition s.W b := hP ▸ map_add P
  have hRemainingSub : ∀ a b, remaining_condition s.W (a - b) = remaining_condition s.W a - remaining_condition s.W b := hP ▸ map_sub P
  have hTensorSub : ∀ a b : RatCharSpace (Fin (8 * A.dim)), withTensor (a - b) = withTensor a - withTensor b := map_sub (InducedByPeriodMap.progression2 _)
  have hD : Dense (Set.range fun a => remaining_condition s.W (withTensor a)) := hP ▸ P.surjective.denseRange.comp (DenseAdditionLawDescent.den _) P.continuous
  obtain ⟨minorSize, Θ, hThetaBound, hThetaAux14, hThetaFix, hΘ⟩ := exists_uniformization_with_galois_action period_matrices_of_integral_pairing c s.emb.tr
  obtain ⟨ψ, h1, h2, -⟩ := eight_block_decomp_of_endomorphism_push K A m c s
  obtain ⟨a, sh⟩ := s.shearMatrix
  obtain ⟨χ, hχ, hChiTrivial⟩ := exists_linear_map_sub_sum_with_matrix (P₀.toLinearMap.toAddMonoidHom.comp (InducedByPeriodMap.progression2 _).toAddMonoidHom) (fun b => remaining_condition s.W (withTensor b)) s.φ
    (fun i => (s.un.iso.lin i).imp fun N o b => (hP₀ _).symm.trans (o b)) ((0 : Fin 4).natAdd 4) (fun j : Fin 4 => j.castAdd 4) (a 0)
  obtain ⟨X, N, x1, hXSpec⟩ := ComplexUniformization2.ext hPeriodSg hEmbSg (f := χ) (hChiTrivial.imp fun N o b => (hP₀ _).trans (o b))
  obtain ⟨Y, N', hYSpec, y2⟩ := ComplexUniformization2.ext hEmbSg hPeriodSg (h1 4).1.1
  have hXYInverse : ∀ v, X (Y v) = v := InducedByPeriodMap.den (X ∘ₗ Y) .id fun v => by
    obtain ⟨b, hb⟩ := s.un.jet_block_map_eq_top (Pi.single 4 v)
    have e := h2 b
    simp only [hb] at e
    rw [ComplexUniformization2.one2] at e
    show X (Y (withTensor v)) = withTensor v
    rw [hYSpec, x1, ← e, hχ]
    simp only [hb]
    rw [single_nat_add_sub_sum_cast_add]
  have jx : ∀ b, s.j (X (withTensor b)) = Hypotheses.CoordinateFamily.map (mollify A) s.e rfl (s.π (χ b)) := fun b => by rw [x1, s.hAnalytic2]
  have hJXVanish : ∀ b ∈ standardLattice2 _, s.j (X b) = 0 := fun b o => by
    obtain ⟨b, rfl⟩ := InducedByPeriodMap.exists_rat_lift_of_mem_lattice o
    rw [jx, hχ, AddMonoidHom.mem_ker.1 ((sh b).1 (InducedByPeriodMap.with_tensor_mem_lattice_iff.1 o) 0).2, map_zero]
  have hYMemBl : ∀ v, s.j v = 0 → Y v ∈ standardLattice2 _ := fun v o => by
    obtain ⟨b, rfl⟩ := InducedByPeriodMap.exists_rat_lift_of_mem_lattice (s.emb.tr.ker.1 o)
    rw [hYSpec]
    exact InducedByPeriodMap.with_tensor_mem_lattice_iff.2 ((h1 4).1.2 b (Hypotheses.map_injective_of_field (mollify A) s.e rfl ((s.hAnalytic2 b).trans (o.trans (map_zero _).symm))))
  choose hasCompatibleGaloisLift hl using minorSize
  refine ⟨X, fun a => Y (hasCompatibleGaloisLift a), fun a => (congrArg s.j (hXYInverse _)).trans (hl a), fun v => ⟨Y v, hXYInverse v⟩, fun σ fx => ?_⟩
  obtain ⟨γ, hγ⟩ := upper_companion s.k s.e fx
  have k : ∀ z ∈ K, σ (s.e z) = s.e z := fun z o => fx ⟨z, s.le o⟩
  have v1 : ∀ b b', IsConjugateProportional σ (Transcendence.K.scaledTranslatedThetaChar 4 s.W b) (Transcendence.K.scaledTranslatedThetaChar 4 s.W b') ↔ IsConjugateProportional σ (thetaLevel 4 s.W (remaining_condition s.W b)) (thetaLevel 4 s.W (remaining_condition s.W b')) := fun b b' => by
    rw [hPeriodSg.shifted_eq_exp_smul, hPeriodSg.shifted_eq_exp_smul]
    exact conjProportional_smul_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have lv : levelFourTheta s.W = Transcendence.K.scaledTranslatedThetaChar 4 s.W := funext fun b => funext fun i => PeriodLatticeRealization.trivialAbelianVariety_eq_translate hPeriodSg.1 4 _ i
  have v2 : ∀ b b', ValuesConjugate (levelFourTheta s.W) σ b b' ↔ IsConjugateProportional σ (thetaLevel 4 s.W (remaining_condition s.W b)) (thetaLevel 4 s.W (remaining_condition s.W b')) := fun b b' => by
    rw [lv]
    exact v1 b b'
  have v3 : ∀ b b', NonzeroScalarProportional (levelThetaCoord 4 s.ε s.θ b') (γ ∘ levelThetaCoord 4 s.ε s.θ b) → IsConjugateProportional σ (thetaLevel 4 s.W (remaining_condition s.W (withTensor b))) (thetaLevel 4 s.W (remaining_condition s.W (withTensor b'))) := fun b b' o => by
    have e : ∀ b, Transcendence.K.scaledTranslatedThetaChar 4 s.W (withTensor b) = s.κ • (s.e ∘ levelThetaCoord 4 s.ε s.θ b) := fun b => funext (diagonalEqualizer.RowIndex.level_four_coord_eq_embedded_value s.hFinMod b)
    have hKappaNeZero : s.κ ≠ 0 := left_ne_zero_of_smul ((e b).symm.trans_ne ((level_four_addition_law hPeriodSg).ne _))
    rw [← v1, e, e, conjProportional_smul_iff hKappaNeZero hKappaNeZero]
    exact curve_valuation_ratio_cases hγ o
  have tor : ∀ n : ℕ, n ≠ 0 → ∃ U : RatCharSpace (Fin (8 * A.dim)) →ₗ[ℚ] RatCharSpace (Fin (8 * A.dim)), ∀ b, n • b ∈ intLattice _ →
      IsConjugateProportional σ (thetaLevel 4 s.W (remaining_condition s.W (withTensor b))) (thetaLevel 4 s.W (remaining_condition s.W (withTensor (U b)))) ∧ CanonicalHeights2.toAbsoluteGaloisGroup s.le γ • s.π (χ b) = s.π (χ (U b)) := fun n n0 => by
    obtain ⟨U, u1, hULawFirst, hULawSecond⟩ := s.law γ n n0
    refine ⟨U, fun b o => ⟨v3 _ _ ⟨1, one_ne_zero, ((level_four_theta_of_hermitian_lifts _ _ _ _ _ _ s.hFinMod s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ n U _ n0 u1 hULawFirst o).symm.trans
      (one_smul _ _).symm⟩, ?_⟩⟩
    rw [hχ, hχ]
    exact torsion_eq_iff_mod_eq s.π (AddMonoidHom.mk' (fun P : GeometricPoint2 A => CanonicalHeights2.toAbsoluteGaloisGroup s.le γ • P) (smul_add _)) (a 0) (hULawSecond b o _) fun j => hULawSecond b o _
  have g1 : IsNondegenerateTheta Λ fun z => Θ (N *ᵥ z) := ⟨hThetaBound.comp (differentiable_mulVec N), fun _ => hThetaAux14 _, fun z l o => by
    obtain ⟨z, rfl⟩ := on z
    obtain ⟨l, rfl⟩ := on l
    show ∃ c : ℂ, Θ (N *ᵥ _) = c • Θ (N *ᵥ _)
    rw [← ad, ← hXSpec, ← hXSpec]
    exact hThetaFix _ _ (by rw [map_add, map_add, hJXVanish l ((hΛ l).1 o), add_zero])⟩
  have g2 : IsNondegenerateTheta Λ fun z => thetaLevel 4 s.W (N' *ᵥ (N *ᵥ z)) := ⟨hParametrization.diff.comp ((differentiable_mulVec N').comp (differentiable_mulVec N)), fun _ => hParametrization.ne _, fun z l o => (hParametrization.inj _ _).2 (by
    obtain ⟨l, rfl⟩ := on l
    rw [mulVec_add, mulVec_add, add_sub_cancel_left, ← hXSpec, ← y2]
    exact (hΛ _).2 (hYMemBl _ (hJXVanish l ((hΛ l).1 o))))⟩
  have hWeightBoundOne := extend_conjugate_relation_from_dense (σ := σ) (extended_group_law_consequences hParametrization) hParametrization.diff hParametrization.ne hParametrization.inj hD g1 g1 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := RationalLattice.exists_int_matrix_multiple b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show IsConjugateProportional σ (Θ (N *ᵥ remaining_condition s.W (withTensor b))) (Θ (N *ᵥ remaining_condition s.W (withTensor (U b))))
    rw [← hXSpec, ← hXSpec, hΘ σ k, jx, jx, complex_action_map_geometric_point (mollify A) k (CanonicalHeights2.toAbsoluteGaloisGroup s.le γ) hγ, (hU b o).2])
  have hWeightBoundTwo := extend_conjugate_relation_from_dense (σ := σ) (extended_group_law_consequences hParametrization) hParametrization.diff hParametrization.ne hParametrization.inj hD g2 g2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := RationalLattice.exists_int_matrix_multiple b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show IsConjugateProportional σ (thetaLevel 4 s.W (N' *ᵥ (N *ᵥ remaining_condition s.W (withTensor b)))) (thetaLevel 4 s.W (N' *ᵥ (N *ᵥ remaining_condition s.W (withTensor (U b)))))
    rw [← hXSpec, ← hXSpec, ← y2, ← y2, x1, x1, hYSpec, hYSpec]
    exact v3 _ _ (preserves_pairing_of_additivity K A m c s _ (h1 4).1 γ _ _ (hU b o).2))
  have c1 : ∀ b, ∃ b', ValuesConjugate (levelFourTheta s.W) σ b b' := fun b => by
    obtain ⟨z, hz⟩ := (hWeightBoundOne (remaining_condition s.W b)).1
    obtain ⟨b', rfl⟩ := on z
    exact ⟨b', (v2 _ _).2 hz⟩
  have hJXCompat : ∀ b b', ValuesConjugate (levelFourTheta s.W) σ b b' → conjugateMap (mollify A) k (s.j (X b)) = s.j (X b') := fun b b' o => by
    rw [← hΘ σ k, hXSpec, hXSpec]
    exact (hWeightBoundOne _).2 _ ((v2 _ _).1 o)
  refine ⟨c1, fun b b' d d' o o' => ?_, fun b b' o => ⟨RingHom.ext fun z => k z z.2, hJXCompat b b' o⟩, fun p p' ⟨_, o⟩ => ?_⟩
  · rw [v2, hRemainingSub, hRemainingSub]
    refine ComplexUniformization2.sub2 (extended_group_law_consequences hParametrization) hParametrization.diff hParametrization.ne hParametrization.inj hD ?_ ((v2 _ _).1 o) ((v2 _ _).1 o')
    rintro _ ⟨b, rfl⟩ _ ⟨d, rfl⟩
    obtain ⟨n, n0, o⟩ := RationalLattice.exists_int_matrix_multiple b
    obtain ⟨n', hNPrimeNeZero, o'⟩ := RationalLattice.exists_int_matrix_multiple d
    obtain ⟨U, hU⟩ := tor (n * n') (mul_ne_zero n0 hNPrimeNeZero)
    have w : (n * n') • b ∈ intLattice _ := by rw [mul_comm n, mul_smul]; exact nsmul_mem o _
    have w' : (n * n') • d ∈ intLattice _ := by rw [mul_smul]; exact nsmul_mem o' _
    have := (hU (b - d) (by rw [smul_sub]; exact sub_mem w w')).1
    rw [map_sub, hTensorSub, hTensorSub, hRemainingSub, hRemainingSub] at this
    exact ⟨_, _, (hU b w).1, (hU d w').1, this⟩
  · obtain ⟨b', q⟩ := c1 (Y (hasCompatibleGaloisLift p))
    have e0 := hJXCompat _ _ q
    rw [hXYInverse] at e0
    have e := (congrArg (conjugateMap (mollify A) k) (hl p)).symm.trans e0
    have r : IsConjugateProportional σ (thetaLevel 4 s.W (N' *ᵥ (N *ᵥ remaining_condition s.W (Y (hasCompatibleGaloisLift p))))) (thetaLevel 4 s.W (N' *ᵥ (N *ᵥ remaining_condition s.W b'))) := (hWeightBoundTwo _).2 _ ((v2 _ _).1 q)
    rw [← hXSpec, ← hXSpec, hXYInverse, ← y2, ← y2] at r
    refine (v2 _ _).2 (r.right ((hParametrization.inj _ _).2 ?_))
    show remaining_condition s.W (Y (X b')) - remaining_condition s.W (Y (hasCompatibleGaloisLift p')) ∈ Λ
    rw [← hRemainingSub, hΛ, ← map_sub]
    exact hYMemBl _ ((map_sub s.j _ _).trans (sub_eq_zero.2 (e.symm.trans (Eq.trans o (hl p').symm))))
