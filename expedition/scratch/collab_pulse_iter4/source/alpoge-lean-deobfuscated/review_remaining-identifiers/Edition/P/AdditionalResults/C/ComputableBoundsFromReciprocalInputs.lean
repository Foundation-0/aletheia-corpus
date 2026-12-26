/- Reading edition
Constructs explicit bounds from inputs at reciprocal parameters, proves their validity and
computability, and derives existence results for several related inequalities.
-/

module
public import P.AdditionalResults.U.UniformAbcConstantsAndExponentBounds
public import P.AdditionalResults.T.ThreeSquaresFromUnitEquations
public import P.AdditionalResults.T.ThreeSquaresToCubicSquareBound
public import P.AdditionalResults.H.HyperellipticFromCubicSquares
public import P.AdditionalResults.S.SquarefreePowerHeightsFromTwoRoots
public import P.AdditionalResults.T.ThueMahlerFromHeightConductor
public import P.AdditionalResults.E.EllipticIntegralPointsFromHyperelliptic
public import P.AdditionalResults.T.ThueOverIntegersFromNumberFields
public import P.AdditionalResults.T.ThueMahlerOverIntegersFromNumberFields
public import P.AdditionalResults.P.PolynomialPowerExponentFromTwoRoots
public import P.Consequences.S.SUnitBoundFromHeightConductor
public import P.Consequences.H.HeightConductorToTwoShiftEstimate
public import P.Consequences.G.GeneralizedFermatFromHeightConductor

@[expose] public section

namespace ReciprocalBoundConsequences

open StatementData ArithmeticResults Polynomial

def unitBound (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := A d 0 + 5

def quarterBound (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 20 * A d 3 + 100

def fiftiethBound (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 1000 * A d 49 + 5000

def iteratedUnitBound (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  hyperellipticConst (cubicSquareConst (threeSquaresConst (unitBound A))) d k

def derivedQuarterBound (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  squarefreePowerHeightBound (quarterBound A) d k

def specializedUnitBound (A : ℕ → ℕ → ℕ) : ℕ := ellipticConst (iteratedUnitBound A 1 3)

def primarySequenceBound (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := thueIntConst (fun n => thueMahlerConst A 1 n 0) n

def companionSequenceBound (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  thueMahlerIntConst (fun n => thueMahlerConst A 1 n 0) n

def powerExponentBound (A : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  polynomialPowerExponentBound (quarterBound A) k H

private theorem input_at_reciprocal {A : ℕ → ℕ → ℕ} (hA : heightConductorFamily A) (d n : ℕ) {ε : ℝ}
    (h : 1 / ((n : ℝ) + 1) = ε) : FieldInequalityAt d ε (A d n) :=
  h ▸ hA d n

theorem bound_of_unit_input {a : ℕ → ℕ} (ha : ∀ d, FieldInequalityAt d 1 (a d)) : unitEquationFamily (fun d => a d + 5) := by
  intro d
  have h := s_unit_bound_of_height_conductor d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem bound_of_quarter_input {a : ℕ → ℕ} (ha : ∀ d, FieldInequalityAt d (1 / 4) (a d)) :
    twoRootSuperellipticFamily (fun d => 20 * a d + 100) := by
  intro d
  have h := two_shift_bound_of_height_conductor d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem bound_of_fiftieth_input {a : ℕ → ℕ} (ha : ∀ d, FieldInequalityAt d (1 / 50) (a d)) :
    generalizedFermatFamily (fun d => 1000 * a d + 5000) := by
  intro d
  have h := fermat_bound_of_height_conductor d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

variable {A : ℕ → ℕ → ℕ}

theorem unit_bound_valid (hA : heightConductorFamily A) : unitEquationFamily (unitBound A) :=
  bound_of_unit_input (a := fun d => A d 0) fun d => input_at_reciprocal hA d 0 (by norm_num)

theorem quarter_bound_valid (hA : heightConductorFamily A) : twoRootSuperellipticFamily (quarterBound A) :=
  bound_of_quarter_input (a := fun d => A d 3) fun d => input_at_reciprocal hA d 3 (by norm_num)

theorem fiftieth_bound_valid (hA : heightConductorFamily A) : generalizedFermatFamily (fiftiethBound A) :=
  bound_of_fiftieth_input (a := fun d => A d 49) fun d => input_at_reciprocal hA d 49 (by norm_num)

theorem iterated_unit_bound_valid (hA : heightConductorFamily A) :
    hyperellipticFamily (iteratedUnitBound A) :=
  hyperelliptic_family_of_cubic_square
    (cubic_square_family_of_three_squares (three_squares_family_of_unit_equation (unit_bound_valid hA)))

theorem derived_quarter_bound_valid (hA : heightConductorFamily A) :
    superellipticFamily (derivedQuarterBound A) :=
  fifth_bound_of_second_bound (quarter_bound_valid hA)

theorem specialized_unit_bound_valid (hA : heightConductorFamily A) : ellipticIntegralPointConst (specializedUnitBound A) :=
  elliptic_bound_of_hyperelliptic (iterated_unit_bound_valid hA 1 3 le_rfl)

theorem parameterized_bound_valid (hA : heightConductorFamily A) :
    thueMahlerFamily (thueMahlerConst A) := thueMahler_family_of_heightConductor hA

private theorem degree_one_bound_at_unit (hA : heightConductorFamily A) (n : ℕ) (hn : 3 ≤ n) :
    BinaryFormHeightBoundAt 1 n 1 (thueMahlerConst A 1 n 0) :=
  thueMahler_family_of_heightConductor hA 1 n 0 1 hn (by norm_num)

theorem primary_sequence_bound_valid (hA : heightConductorFamily A) : thueIntFamily (primarySequenceBound A) :=
  thue_int_family_of_numberField (c := fun n => thueMahlerConst A 1 n 0) (degree_one_bound_at_unit hA)

theorem companion_sequence_bound_valid (hA : heightConductorFamily A) : thueMahlerIntFamily (companionSequenceBound A) :=
  thueMahler_int_family_of_numberField (c := fun n => thueMahlerConst A 1 n 0) (degree_one_bound_at_unit hA)

theorem power_exponent_bound_valid (hA : heightConductorFamily A) :
    perfectPowerFamily (powerExponentBound A) :=
  tenth_bound_of_second_bound (quarter_bound_valid hA)

private theorem computable_fixed_second_arg (hA : Computable₂ A) (n : ℕ) : Computable fun d => A d n :=
  hA.comp Computable.id (Computable.const n)

theorem computable_unit_bound (hA : Computable₂ A) : Computable (unitBound A) :=
  Primrec.nat_add.to_comp.comp (computable_fixed_second_arg hA 0) (Computable.const 5)

theorem computable_quarter_bound (hA : Computable₂ A) : Computable (quarterBound A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 20) (computable_fixed_second_arg hA 3)) (Computable.const 100)

theorem computable_fiftieth_bound (hA : Computable₂ A) : Computable (fiftiethBound A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 1000) (computable_fixed_second_arg hA 49))
    (Computable.const 5000)

theorem computable_iterated_unit_bound (hA : Computable₂ A) :
    Computable₂ (iteratedUnitBound A) :=
  hyperellipticConst_computable
    (cubicSquareConst_computable (threeSquaresConst_computable (computable_unit_bound hA)))

theorem computable_derived_quarter_bound (hA : Computable₂ A) :
    Computable₂ (derivedQuarterBound A) :=
  squarefree_height_bound_computable (computable_quarter_bound hA)

theorem computable_degree_one_sequence (hA : Computable₂ A) :
    Computable fun n => thueMahlerConst A 1 n 0 := by
  have h : Computable fun n : ℕ => (fun p : ℕ × ℕ × ℕ => thueMahlerConst A p.1 p.2.1 p.2.2)
      ((1 : ℕ), n, (0 : ℕ)) :=
    (thueMahlerConst_computable hA).comp
      ((Computable.const (1 : ℕ)).pair (Computable.id.pair (Computable.const (0 : ℕ))))
  exact h

theorem computable_primary_sequence_bound (hA : Computable₂ A) : Computable (primarySequenceBound A) :=
  thueIntConst_computable (computable_degree_one_sequence hA)

theorem computable_companion_sequence_bound (hA : Computable₂ A) : Computable (companionSequenceBound A) :=
  thueMahlerIntConst_computable (computable_degree_one_sequence hA)

theorem computable_height_bound (hA : Computable₂ A) :
    Computable₂ (powerExponentBound A) :=
  power_exponent_bound_computable (computable_quarter_bound hA)

theorem exists_unit_bound : AbcAtOneImpliesSUnitBound := fun h d => by
  obtain ⟨a, ha⟩ := exists_nat_bounds_of_uniform_abc_at h
  exact ⟨_, bound_of_unit_input ha d⟩

theorem exists_paired_derived_bounds : UniformAbcImpliesSuperelliptic := fun hU => by
  obtain ⟨A, hA⟩ := exists_nat_bounds_of_uniform_abc hU
  exact ⟨fun d k hk => ⟨_, derived_quarter_bound_valid hA d k hk⟩,
    fun d k hk => ⟨_, iterated_unit_bound_valid hA d k hk⟩⟩

theorem exists_specialized_unit_bound : UniformAbcImpliesEllipticPointBound := fun hU => by
  obtain ⟨A, hA⟩ := exists_nat_bounds_of_uniform_abc hU
  exact ⟨_, specialized_unit_bound_valid hA⟩

theorem exists_bound_of_positive_epsilon : UniformAbcImpliesBinaryFormBound := fun hU d n ε hn hε => by
  obtain ⟨A, hA⟩ := exists_nat_bounds_of_uniform_abc hU
  refine ⟨_, thueMahler_family_of_heightConductor hA d n ⌈1 / ε⌉₊ ε hn ?_⟩
  have hN : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (⌈1 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hN hε.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem exists_primary_sequence_bound : UniformAbcImpliesThueBound := fun hU n hn => by
  obtain ⟨A, hA⟩ := exists_nat_bounds_of_uniform_abc hU
  exact ⟨_, primary_sequence_bound_valid hA n hn⟩

theorem exists_companion_sequence_bound : UniformAbcImpliesThueMahlerBound := fun hU n hn => by
  obtain ⟨A, hA⟩ := exists_nat_bounds_of_uniform_abc hU
  exact ⟨_, companion_sequence_bound_valid hA n hn⟩

theorem exponent_bound_of_uniform_input : UniformAbcImpliesExponentBound := fun hU => by
  obtain ⟨A, hA⟩ := exists_nat_bounds_of_uniform_abc hU
  exact polynomial_bound_of_tenth_bound (power_exponent_bound_valid hA)

theorem exists_fiftieth_bound : AbcImpliesGeneralizedFermatBound := fun h d => by
  obtain ⟨a, ha⟩ := exists_nat_bounds_of_uniform_abc_at h
  exact ⟨_, bound_of_fiftieth_input ha d⟩

end ReciprocalBoundConsequences
