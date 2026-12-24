/- Reading edition
Defines low and high coordinate blocks for ring valued models together with the split and
cut modulus families and their reduced coordinate values, and supplies the nonzero modulus
instances.
-/

module
public import P.AuxiliaryBounds.F.FieldCopySumsOverGaloisTwists

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.ChainGluingData.EmbeddingCoords
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

def stepIndex (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => a) (fun j => k + 1 + j)

abbrev PrefixSpace (k : ℕ) : Type := (a : {i : Fin G.n // (i : ℕ) < k}) → ResidueVector D (G.stepModulus a.1)

abbrev TailSpace (k : ℕ) : Type :=
  ((a : {i : Fin G.n // k < (i : ℕ)}) → ResidueVector D (G.stepModulus a.1)) × ResidueVector D G.B₀ × ResidueVector D G.topModulus

def low (k : ℕ) (ω : SampleDomain) : PrefixSpace G k := fun a => G.X a.1 ω

def high (k : ℕ) (ω : SampleDomain) : TailSpace G k := (fun a => G.X a.1 ω, G.Z ω, G.R ω)

def familyModulus (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => G.stepModulus a) (fun j => G.M (k + 1 + j))

instance neZero_splitModuli2 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (familyModulus G k γ) := by
  rcases γ with a | j
  · exact G.instNeZeroStepModulus _
  · exact G.instNeZeroModulus2 _

def encodedDigit (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : SampleDomain → ResidueVector D (familyModulus G k γ) :=
  fun ω => coordReduce b (familyModulus G k γ) (G.digitPrefix k (stepIndex G k γ) ω)

def familyModulusWithTop (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ :=
  Sum.elim (fun a => G.stepModulus a) (fun j => if k + 1 + (j : ℕ) < G.n then G.stepModulus (k + 1 + j) else G.topModulus)

instance neZero_cutModuli2 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (familyModulusWithTop G k γ) := by
  rcases γ with a | j
  · exact G.instNeZeroStepModulus _
  · simp only [familyModulusWithTop, Sum.elim_inr]
    split_ifs
    · exact G.instNeZeroStepModulus _
    · exact G.instNeZeroModulusBound

def encodedSmall (c₀ : ℤ) (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : SampleDomain → ResidueVector D (familyModulusWithTop G k γ) :=
  fun ω => coordReduce b (familyModulusWithTop G k γ) (G.smallWithTop c₀ k (stepIndex G k γ) ω)

end ZeroEstimates.Field.ChainGluingData.EmbeddingCoords
