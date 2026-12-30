module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.IntegerGradings
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Steinberg
public import AbcConjecture.Foundations.JetTheory.RankTwo.Defs

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan Matrix
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

structure PreSL2Structure (M : FiniteLengthSystem.{0} K) extends IntGrading M where
  U : ℕ → M.toPP.defEnd
  V : ℕ → M.toPP.defEnd
  u : K → M.toPP.defEnd
  v : K → M.toPP.defEnd
  U_zero : U 0 = 1
  V_zero : V 0 = 1
  U_deg : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  V_deg : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  u_low : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  u_up : ∀ α i j, j < i → π i * u α * π j = 0
  v_up : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  v_low : ∀ β i j, i < j → π i * v β * π j = 0
  u_add : ∀ α β, u (α + β) = u α * u β
  v_add : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toIntGrading.ge i).mapEnd (u 1) = (toIntGrading.lt (-i)).mapEnd (v 1)
def PreSL2Structure.Stable (S : PreSL2Structure M) (T : M.Sub Unit) : Prop := (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T
structure SL2Structure (M : FiniteLengthSystem.{0} K) extends PreSL2Structure M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.toPP.defEndˣ
  ρ_lower : ∀ α, (ρ (lowerM α)).1 = u α
  ρ_upper : ∀ β, (ρ (upperM β)).1 = v β
  ρ_diag : ∀ t : Kˣ, (ρ (diagonalSL2 t)).1 = toIntGrading.fn fun i => (t : K) ^ (-2 * i - 1)
def lineTransportMatrix (s : OnePoint K) : SpecialLinearGroup (Fin 2) K := s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ lowerM
def SL2Structure.wh (S : SL2Structure M) (s : OnePoint K) : M.F := autFiltration (S.ρ (lineTransportMatrix s)) S.toIntGrading.w
def binomFn (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K := fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end AbcFoundations.JetTheory
