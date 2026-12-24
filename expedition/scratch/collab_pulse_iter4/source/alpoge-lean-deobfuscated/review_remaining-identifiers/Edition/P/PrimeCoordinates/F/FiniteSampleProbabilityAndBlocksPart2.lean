/- Reading edition
Defines a product probability on sequences of finite digits, locality, uniformity,
independence, conditional independence and entropy of random variables, together with
renaming permutations and blocks described by coordinate setoids.
-/

module

public import P.Auxiliary.P.PartitionEntropyAndWeightedPathCopies

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates

abbrev SampleDomain := Config CoordSlot
abbrev RenamingGroup := finiteRenamingGroup CoordSlot
def pairConsistencyIndicator : Measure SampleDomain :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (SizedIndex.size m))).toMeasure
instance : IsProbabilityMeasure pairConsistencyIndicator := by unfold pairConsistencyIndicator; infer_instance
def prob (A : SampleDomain → Prop) : ℝ := pairConsistencyIndicator.real {ω | A ω}
open Classical in
def finiteProb (I : Finset CoordSlot) (A : SampleDomain → Prop) : ℝ :=
  FiniteEntropy.prob fun x : (n : I) → Fin (SizedIndex.size (n : CoordSlot)) => A (extend2 I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : SampleDomain → Γ) : Prop := ∃ I : Finset CoordSlot, DependsOn Z (I : Set CoordSlot)
abbrev pair2 (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : SampleDomain → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev rename2 (g : RenamingGroup) (Z : SampleDomain → Γ) : SampleDomain → Γ := Z ∘ g.1.symm
def restrictTo (I : Finset CoordSlot) : SampleDomain → ((n : I) → Fin (SizedIndex.size (n : CoordSlot))) := fun ω n => ω n
def Uniform2 [Fintype Γ] (E : SampleDomain → Γ) : Prop := Loc E ∧ ∀ c, prob (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, prob (fun ω => Z ω = c ∧ Z' ω = z) = prob (fun ω => Z ω = c) * prob (fun ω => Z' ω = z)
def mutuallyIndep {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, SampleDomain → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, prob (fun ω => ∀ α, Z α ω = c α) = ∏ α, prob (fun ω => Z α ω = c α)
def condIndep (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) (E : SampleDomain → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, prob (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * prob (fun ω => E ω = e) =
    prob (fun ω => Z ω = c ∧ E ω = e) * prob (fun ω => Z' ω = z ∧ E ω = e)
def ApproxEqualJointLaws (Z Z' : SampleDomain → Γ) : Prop := ∀ c, prob (fun ω => Z ω = c) = prob (fun ω => Z' ω = c)
def determinedBy (Z' : SampleDomain → Δ) (Z : SampleDomain → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : SampleDomain → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (prob fun ω => Z ω = c)
def isBalancedMap [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def permuteIndex (τ : ℕ → Equiv.Perm ℕ) (n : CoordSlot) : CoordSlot := (n.1, τ n.1 n.2)
def permuteSample (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm SampleDomain where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
def isInvolutiveSwap (g : RenamingGroup) (I I' : Finset CoordSlot) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = permuteSample τ ∧ (∀ n, permuteIndex τ (permuteIndex τ n) = n) ∧ I.image (permuteIndex τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → permuteIndex τ n = n

structure SignedDigitExpansion where
  g : RenamingGroup
  I : Finset CoordSlot
namespace SignedDigitExpansion
def coord3 (B : SignedDigitExpansion) : ConfigPartition CoordSlot := ConfigPartition.move B.g.1 (agreeOn B.I)
def offBlockPartition (B : SignedDigitExpansion) : ConfigPartition CoordSlot := ConfigPartition.move B.g.1 (agreeOff B.I)
def Is {Γ : Type} (B : SignedDigitExpansion) (Z : SampleDomain → Γ) : Prop := Setoid.ker Z = B.coord3
def refinesBlock {Γ : Type} (B : SignedDigitExpansion) (Z : SampleDomain → Γ) : Prop := B.coord3 ≤ Setoid.ker Z
def isLocalOffBlock {Γ : Type} (B : SignedDigitExpansion) (Z : SampleDomain → Γ) : Prop := Loc Z ∧ B.offBlockPartition ≤ Setoid.ker Z
def move (g : RenamingGroup) (B : SignedDigitExpansion) : SignedDigitExpansion := ⟨g * B.g, B.I⟩
def copySupport (I : Finset CoordSlot) : SignedDigitExpansion := ⟨1, I⟩
def Split2 (B B₁ B₂ : SignedDigitExpansion) : Prop :=
  ∃ (g : RenamingGroup) (I₁ I₂ : Finset CoordSlot), Disjoint I₁ I₂ ∧ B₁.coord3 = (SignedDigitExpansion.mk g I₁).coord3 ∧ B₁.offBlockPartition = (SignedDigitExpansion.mk g I₁).offBlockPartition ∧
    B₂.coord3 = (SignedDigitExpansion.mk g I₂).coord3 ∧ B₂.offBlockPartition = (SignedDigitExpansion.mk g I₂).offBlockPartition ∧
    B.coord3 = (SignedDigitExpansion.mk g (I₁ ∪ I₂)).coord3 ∧ B.offBlockPartition = (SignedDigitExpansion.mk g (I₁ ∪ I₂)).offBlockPartition
end SignedDigitExpansion

def digitIndex (q l : ℕ) : CoordSlot := (q - 2, l)
def coord2 (q l : ℕ) : SampleDomain → ZMod q := fun ω => ((ω (digitIndex q l) : ℕ) : ZMod q)

end AuxiliaryTheory.PrimeCoordinates
