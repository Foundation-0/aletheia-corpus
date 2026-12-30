import AbcConjecture.NumberFields.Effective.Correspondence.Statement
import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.LiouvilleRule.LengthDimensionComparison

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord Scale)

def DictionaryAtScale {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : Scale) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (ζ : Comb W n) (σ : ℝ)
    (E : G.BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    WittJets.Exact ζ (σ ^ 2) → JetTheory.Unif (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.relLengthModPrime s ζ E σ ∧ ∀ x x' : LatticeWord (Letter ι V), x.All (Letter.IsBoundedAdmissibleLetter k) → x'.All (Letter.IsBoundedAdmissibleLetter k) →
      WittJets.AutomorphicFormDictionary.wordSize₂ x + WittJets.AutomorphicFormDictionary.wordSize₂ x' ≤ k →
      |ValLat.rel (G.evP s ζ E σ y x) (G.evP s ζ E σ y x') - G.relLengthModPrime s ζ E σ * dr p dep (s.N * σ) y x x'| ≤
        1 / k * G.relLengthModPrime s ζ E σ

def DictionaryCoreReduction : Prop := G.BridgeG → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → SituationDictionaryAt dep C 1 → ε ≤ 1 → 100 * ((nb dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : WittJets.AutomorphicFormDictionary.Par, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.Ok (WittJets.AutomorphicFormDictionary.blockOrder₂ dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (WittJets.AutomorphicFormDictionary.Spx (WittJets.WittPolynomials.Var dep) P.N)) →
  DictionaryAtScale dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def DictionaryConstantBound : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ dictionaryConst b ∧ dictionaryConst b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < epsOf b k ∧ epsOf b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * epsOf b k ≤ 1 ∧
    dictionaryConst b * k * epsOf b k ≤ 1 / k

def DictionaryNatBoundDominates : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ aPar b n (epsOf b k) ∧
  1 ≤ (dictionaryNatBound b n k : ℝ) * (epsOf b k / aPar b n (epsOf b k)) ∧
  aPar b n (epsOf b k) ≤ dictionaryNatBound b n k ∧
  1 ≤ (dictionaryNatBound b n k : ℝ) * (vPar b n (epsOf b k) / 2) ∧
  max (sigPar b n (epsOf b k)) (sigLarge b n (epsOf b k)) ≤ dictionaryNatBound b n k
def DictionaryNatBoundOfConstant : Prop := DictionaryConstantBound → DictionaryNatBoundDominates

def DictionaryBoundMonotone : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → dictionaryNatBound b n k ≤ dictionaryNatBound b' n' k'
def DictionaryBoundComputable : Prop := Computable dictionaryUniformBound

end AbcNumberFields.E.EffectiveCorrespondence
