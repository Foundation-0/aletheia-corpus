/- Reading edition
Constructs number field extensions of bounded degree controlling Galois actions on torsion
coordinates and combines period model inputs to obtain the base witness.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.A.ActionDescentAndSizeBound
import P.AdditionalResults.T.TorsionAndRootOfUnityFields
import P.AdditionalResults.R.RationalTorusTorsionBound
import P.AdditionalResults.A.AlgebraicLiftsOfRationalExponentials
import P.AdditionalResults.F.FiniteTorsionAndCommonGaloisSupport
import P.AdditionalResults.A.AbelianVarietyTorsionTheorem
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.CongruenceLevel
open AbelianVarietyArithmetic Hypotheses Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Module
variable {K M : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g l h : ℕ}

theorem exists_bounded_degree_torsion_field [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : Hypotheses.dim A = g) : ∃ (k : ComplexSubfield) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * 16) ∧ ∀ γ : absoluteGaloisGroup k, diagonalEqualizer.stepFiber.FixingAutomorphisms A ε (AbelianVarietyArithmetic.upper_companion le γ) := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, hK1Aux, -⟩ := FieldOfDefinitionBounds.exists_root_of_unity_field (K := K) (by norm_num) one
  have hEightNe : 8 ≠ 0 := by norm_num
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion A hEightNe
  obtain ⟨K₂, i, le₂, hK2Aux, hK2Prop⟩ := FieldOfDefinitionBounds.exists_torsion_field_degree_bound
    ((DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 A)).comp (AbelianVarietyArithmetic.upper_companion le₁)) fin (d ▸ (Torsion5.geometric_divisibility_and_torsion _ A _ hEightNe).2.le)
    ((GeometricPointStabilizers.exists_common_finite_support fin).imp fun S k γ => k (AbelianVarietyArithmetic.upper_companion le₁ γ))
  exact ⟨K₂, i, le₁.trans le₂, hK2Aux.trans (Nat.mul_le_mul_left _ hK1Aux), fun γ =>
    ⟨(hK2Prop (AbelianVarietyArithmetic.upper_companion le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩⟩

theorem level2 {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin g)} (z : IsLevelStructure X π W φ l) {k : ComplexSubfield} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : absoluteGaloisGroup k) a, ∃ a', (∀ i, AbelianVarietyArithmetic.upper_companion le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ Torsion5.intLattice _ → a' ∈ Torsion5.intLattice _)) :
    ∃ (k' : ComplexSubfield) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (32 ^ (2 * h)).factorial * finrank ℚ k ∧
      ∀ (γ : absoluteGaloisGroup k') a a', 32 • a ∈ Torsion5.intLattice _ → (∀ i, AbelianVarietyArithmetic.upper_companion (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ Torsion5.intLattice _ := by
  obtain ⟨w, hw⟩ := ActionDescent.act2 ((DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Fin 8 → Hypotheses.GeometricPoint2 A)).comp (AbelianVarietyArithmetic.upper_companion le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (Torsion5.intLattice _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have h32 : 32 ≠ 0 := by norm_num
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion A (mul_ne_zero z.iso.ne h32)
  obtain ⟨S, hS⟩ := GeometricPointStabilizers.exists_common_finite_support (X := A) (s := {P | (l * 32) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := FieldOfDefinitionBounds.exists_torsion_field_degree_bound w (quotient_torsion_finite_and_card_le h32).1 (quotient_torsion_finite_and_card_le h32).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have m : 32 • a ∈ Torsion5.intLattice _ := (QuotientAddGroup.eq_zero_iff _).1 o
    refine hw γ a a (funext fun i => hS (AbelianVarietyArithmetic.upper_companion le γ) f (π (φ i a)) ?_)
    have := z.up _ m i
    rw [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
    exact this⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_⟩
  exact (hw (AbelianVarietyArithmetic.upper_companion le' γ) a a' (funext q)).symm.trans
    ((fx (AbelianVarietyArithmetic.upper_companion le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (32 • a)).2 m))
end CanonicalHeights2.P.CongruenceLevel

open AbelianVarietyArithmetic Module in
theorem CanonicalHeights2.P.base_witness_of_siegel_input (t : CanonicalHeights2.TowerGrowthBounds) (exists_period_and_coordinate_data : CanonicalHeights2.CoordinateRankEmbeddingExists) (exists_model_with_given_periods : CanonicalHeights2.ArithmeticPeriodModelExists) (sh : ArithmeticCore.AbelianHeights2.Dual.TorsionUniformizationLevel) : CanonicalHeights2.PeriodSetupExists := by
  intro K _ A m c
  have e : CanonicalHeights2.Q →+* ℂ := (IsAlgClosed.lift : CanonicalHeights2.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := exists_period_and_coordinate_data K A m c e
  obtain ⟨M, i, X, π, rfl, b, hBasisSpec⟩ := exists_model_with_given_periods K (CanonicalHeights2.mollify A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, hZSpec, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, hThetaSpec, lw⟩ := z.extendedGroupLaw
  obtain ⟨k, _, le, deg, fx⟩ := CongruenceLevel.exists_bounded_degree_torsion_field hε em.tr.dim
  obtain ⟨k', _, le', hDegPrime, fx'⟩ := CongruenceLevel.level2 z le fun γ a => by
    obtain ⟨N, hNNeZero7, hN⟩ := Torsion5.RationalLattice.exists_int_matrix_multiple a
    obtain ⟨U, ac, hU⟩ := lw _ (hZSpec _ (fx γ)) N hNNeZero7
    exact ⟨U a, hU a hN, ac.1 a⟩
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, binaryEquiv := i, emb := em, hAnalytic2 := hBasisSpec, un := z, shearMatrix := s, hFinMod := hThetaSpec, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (CanonicalHeights2.toAbsoluteGaloisGroup le' σ)).1 P o, law := fun σ N hNNeZero7 => ?_ }⟩
  · have q := (ActionDescent.size A.dim _ (t.2.1 0 A.dim)).trans (t.2.2.1 0 A.dim _ le_rfl)
    refine hDegPrime.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ 16, ← mul_assoc _ 16, ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (hZSpec _ (fx (CanonicalHeights2.toAbsoluteGaloisGroup le' σ))) (32 * N) (mul_ne_zero (by norm_num) hNNeZero7)
    refine ⟨U, ac, fun a o => fx' (CanonicalHeights2.toAbsoluteGaloisGroup le_rfl σ) a _ o (hU a ?_), fun a o => hU a ?_⟩
    · rw [mul_comm 32 N, mul_smul]
      exact nsmul_mem o N
    · rw [mul_smul]
      exact nsmul_mem o 32
