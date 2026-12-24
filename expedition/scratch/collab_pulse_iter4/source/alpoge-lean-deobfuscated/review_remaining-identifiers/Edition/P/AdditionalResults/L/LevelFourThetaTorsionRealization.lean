/- Reading edition
Relates level-four theta coordinates to algebraic values and constructs an abelian variety
whose torsion points admit a Galois-equivariant parametrization by rational lattice
classes.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.M.MultihomogeneousLawGaloisDescent
import P.AdditionalResults.C.ComplexTorusEmbeddingProperties
import P.AdditionalResults.P.ProjectiveModelFromConeIdeal
import P.AdditionalResults.A.AbelianVarietyFromGaloisPoints
import P.AdditionalResults.L.LevelFourThetaParametrization
import P.AdditionalResults.A.AlgebraicThetaRealizationData
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates
import P.AdditionalResults.T.ThetaTorsionAutRealization

set_option linter.unusedSectionVars false
namespace diagonalEqualizer.RowIndex

open AbelianVarietyArithmetic Hypotheses Torsion5 Jacobian2 Transcendence.K Matrix diagonalEqualizer.K
variable {g : ℕ} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {L : ComplexSubfield} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : RatCharSpace (Fin g) → AlgNumbers} {Φ : GaloisTorsionAction L (Fin g)}

noncomputable def periodLattice (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => remaining_condition Ω (localShiftPoint l)) fun l l' => by rw [PiIExponential.latticePoint_add, periodMap_add]).range

theorem level_four_coord_eq_embedded_value (h : ArithmeticThetaValues e Ω c ε θ) (a : RatCharSpace (Fin g)) (b : LayeredIndex (Fin g) 4) :
    Transcendence.K.scaledTranslatedThetaChar 4 Ω (withTensor a) b = c * e (levelThetaCoord 4 ε θ a b) := by
  rw [← ThetaArithmetic.T.LevelFourTheta.rational_theta_coords_eq_complex, levelThetaCoord, levelThetaCoord, map_mul, h.ex, h.exceptionRateNNReal, mul_left_comm]

theorem level_four_eq_smul_embedded_values (h : ArithmeticThetaValues e Ω c ε θ) (a : RatCharSpace (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    thetaLevel 4 Ω (remaining_condition Ω (withTensor a)) = t • fun b => e (levelThetaCoord 4 ε θ a b) := by
  have k := h.sg.shifted_eq_exp_smul 4 (withTensor a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (ex_ne_zero2 _)) fun z : c = 0 => h.sg.thetaTorsion_ne_zero (m := 4) (by decide)
    four_ne_zero (withTensor a) (funext fun b => by rw [level_four_coord_eq_embedded_value h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (ex_ne_zero2 _)).2 k.symm).trans (Eq.trans (congrArg _ ?_) (mul_smul _ _ _).symm)⟩
  exact funext (level_four_coord_eq_embedded_value h a)

theorem exists_rat_period_of_torsion (h : CellAssignment Ω) (z : Fin g → ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ periodLattice Ω) :
    ∃ a, remaining_condition Ω (withTensor a) = z := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := RationalLattice.exists_rational_preimage (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem tor (h : ArithmeticThetaValues e Ω c ε θ) : ThetaCoordinateProperties e (periodLattice Ω) (thetaLevel 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.exists_differential_equiv_rat
  obtain ⟨Λ, m, k⟩ := ThetaArithmetic.T.exists_level_four_parametrization h.sg
  obtain rfl : Λ = periodLattice Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((periodLattice Ω).comap (P : V (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.hFderivInj, k.hCompact2, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := exists_rat_period_of_torsion h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := level_four_eq_smul_embedded_values h a
  exact ⟨t, _, ht⟩

theorem exists_abelian_variety_uniformization (h : ArithmeticThetaValues e Ω c ε θ) (co : IsThetaCompatibleAction ε θ Φ) :
    ∃ (A : AbelianVariety3 L) (d u : _) (π : RatCharSpace (Fin g) ⧸ intLattice (Fin g) →+ GeometricPoint2 A),
      ProjectiveUniformization e A d (periodLattice Ω) (thetaLevel 4 Ω) u ∧ (∀ a : RatCharSpace (Fin g), CoordinateFamily.map A e rfl (π a) = u (remaining_condition Ω (withTensor a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.exists_differential_equiv_rat
  refine exists_torsion_uniformization (tor h) (.mk' (fun a => remaining_condition Ω (withTensor a)) fun a b => by
    rw [← periodMap_add]
    refine congrArg (remaining_condition Ω) ?_
    ext <;> simp [Torsion5.withTensor]) (fun a => ?_) (exists_rat_period_of_torsion h.sg) RationalLattice.exists_int_matrix_multiple Φ fun τ σ s a a' q => ?_
  · refine (exists_congr fun l => ?_).trans RationalLattice.mem_lattice_iff_eq_shift_point.symm
    change remaining_condition Ω _ = remaining_condition Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := level_four_eq_smul_embedded_values h a
    obtain ⟨t', t0, ht'⟩ := level_four_eq_smul_embedded_values h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (thetaLevel 4 Ω (remaining_condition Ω (withTensor a)) b) = _ * thetaLevel 4 Ω (remaining_condition Ω (withTensor a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end diagonalEqualizer.RowIndex
