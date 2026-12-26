/- Reading edition
Defines graded SL2 data consisting of projections, raising and lowering operators and
unipotent families, a stability predicate, models carrying an SL2 representation, Weyl or
unipotent elements, and binomial coefficient sequences.
-/

module

public import P.PrimeCoordinates.I.IntegerGradingFiltrations
public import P.PrimeCoordinates.S.SL2PresentationByUnipotents
public import P.PrimeCoordinates.P.PolynomialPairVanishingScores

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

structure GradedSL2Data (M : FiniteRankModel.{0} K) extends IntegerGrading M where
  U : ℕ → M.toSubmoduleModel.endomorphismAlgebra
  V : ℕ → M.toSubmoduleModel.endomorphismAlgebra
  u : K → M.toSubmoduleModel.endomorphismAlgebra
  v : K → M.toSubmoduleModel.endomorphismAlgebra
  U_zero : U 0 = 1
  vertical_zero : V 0 = 1
  proj_mul_U2 : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  proj_shift_mul_V : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  proj_u_proj_add : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  u_block_zero_of_gt : ∀ α i j, j < i → π i * u α * π j = 0
  proj_add_v_proj : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  v_block_zero_of_lt : ∀ β i j, i < j → π i * v β * π j = 0
  u_add : ∀ α β, u (α + β) = u α * u β
  v_add : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toIntegerGrading.upperTail i).mapEnd (u 1) = (toIntegerGrading.lowerTail (-i)).mapEnd (v 1)

def GradedSL2Data.BoundedTensorSublattice (S : GradedSL2Data M) (T : M.Sub Unit) : Prop :=
  (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T

structure SL2GradedModel (M : FiniteRankModel.{0} K) extends GradedSL2Data M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ
  rho_lower_unipotent : ∀ α, (ρ (lowerUnipotent α)).1 = u α
  rho_upper_unipotent : ∀ β, (ρ (upperUnipotent β)).1 = v β
  rho_diagonal_torus : ∀ t : Kˣ, (ρ (diagonalTorus t)).1 = toIntegerGrading.subst_computed_inputs fun i => (t : K) ^ (-2 * i - 1)

def weylOrUnipotent (s : OnePoint K) : SpecialLinearGroup (Fin 2) K :=
  s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ lowerUnipotent

def SL2GradedModel.pointFiltration (S : SL2GradedModel M) (s : OnePoint K) : M.F := unitAction (S.ρ (weylOrUnipotent s)) S.toIntegerGrading.filtration

def binomialSequence (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K :=
  fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end AuxiliaryTheory.PrimeCoordinates
