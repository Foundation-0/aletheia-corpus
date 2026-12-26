/- Reading edition
Defines subspaces of truncated polynomials cut out by lattice expressions of vanishing
constraints, and proves that the normalized dimension gain is bounded in [0,1],
subadditive, and annihilator compatible.
-/

import P.NumberFields.W.WittVanishingAndRuleInequalities
import P.Arithmetic.S.StageSubmoduleDefinition
import P.Arithmetic.S.StageCopyCoordinateEmbeddings
import P.Arithmetic.W.WittMultiplicationDimensionEstimate

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section Lifts2
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → ResidueClosureWittVectors p)

def constraintSubspace : Constraint ι V → Submodule (PrimeCoordinates.PrimeFieldClosure p) (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N)
  | .t z T θ => (translatedWeightAbove dep _ (y z) (indicatorWeight2 T) (θ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype
  | .c ω γ => (weightBelow p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype

def expressionSubspace : LatticeExpression (Constraint ι V) → Submodule (PrimeCoordinates.PrimeFieldClosure p) (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N)
  | .atom a => constraintSubspace p dep N y a
  | .sup x x' => expressionSubspace x ⊓ expressionSubspace x'
  | .inf x x' => expressionSubspace x ⊔ expressionSubspace x'

def normalizedDimDrop (x x' : LatticeExpression (Constraint ι V)) : ℝ :=
  ((Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (expressionSubspace p dep N y x') : ℝ) -
    Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (expressionSubspace p dep N y x ⊓ expressionSubspace p dep N y x' : Submodule _ _)) /
    Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N)

def satisfiesExpression (w : LatticeExpression (Constraint ι V)) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) : Prop :=
  ∃ h : Q ∈ truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N, (⟨Q, h⟩ : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N) ∈ expressionSubspace p dep N y w
end Lifts2

def substitutedWittFamily (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) :
    CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def inputTupleValue (n : ℕ) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) :
    VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ResidueClosureWittVectors p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : ResidueClosureWittVectors p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : ResidueClosureWittVectors p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : ResidueClosureWittVectors p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : ResidueClosureWittVectors p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def vertexWittFamily (n : ℕ) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (v : VertexInputIndex ι s (vertexInputBound ι n s k)) : AuxiliaryBounds ι κ Unit s → ResidueClosureWittVectors p :=
  CoordinateFamily.iterateFrobenius2 (fun l => n - coordinateDepth ι κ Unit n s l) (inputTupleValue (s := s) (k := k) n z ρ pl v)
end values

section Heights5
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def integralInputTuple (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def inputDenominatorExp (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end Heights5

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def NormalizedGainProperties : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ResidueClosureWittVectors p) (x x' x'' : LatticeExpression (Constraint ι V)),
  x.eval (constraintAnnihilator p dep N y) = (expressionSubspace p dep N y x).dualAnnihilator ∧
  normalizedDimensionGain p dep N y x x' = normalizedDimDrop p dep N y x x' ∧
  0 ≤ normalizedDimensionGain p dep N y x x' ∧ normalizedDimensionGain p dep N y x x' ≤ 1 ∧
  (expressionSubspace p dep N y x' ≤ expressionSubspace p dep N y x → normalizedDimensionGain p dep N y x x' = 0) ∧
  normalizedDimensionGain p dep N y x x'' ≤ normalizedDimensionGain p dep N y x x' + normalizedDimensionGain p dep N y x' x'' ∧
  normalizedDimensionGain p dep N y x (x' ⊓ x'') ≤ normalizedDimensionGain p dep N y x x' + normalizedDimensionGain p dep N y x x'' ∧
  normalizedDimensionGain p dep N y (x ⊔ x') x'' ≤ normalizedDimensionGain p dep N y x x'' + normalizedDimensionGain p dep N y x' x''

def GainLowerBoundFromMultiplier : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ResidueClosureWittVectors p) (v : V) (θ : ℝ) (x' : LatticeExpression (Constraint ι V)) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep),
  ev (PrimeCoordinates.PrimeFieldClosure p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ weightBelow p dep (PrimeCoordinates.PrimeFieldClosure p) 1 (θ * N), ∃ h : F * G ∈ truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N) ∈ expressionSubspace p dep N y x') →
  (Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (weightBelow p dep (PrimeCoordinates.PrimeFieldClosure p) 1 (θ * N)) : ℝ) /
      Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N) ≤
    normalizedDimensionGain p dep N y (.atom (.t v Finset.univ θ)) x'

def TranslatedAboveMono : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ)
    (y y' : ι → ResidueClosureWittVectors p) (T T' : Finset ι) (θ : ℝ),
        (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) y (indicatorWeight2 T) θ ≤ translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) y' (indicatorWeight2 T') θ

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def CopyIndexWeightBounds : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → copyIndex (κ := κ) (φ := Unit) (s := s) p n (wittFrobeniusSubstitution p _ _ (X (pl j))) ∈
      weightAtMost p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) 1 k) ∧
  ∀ B : WittMultiIndex (fun _ : κ => n), copyIndex (κ := κ) (φ := Unit) (s := s) p n
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (substitutedWittFamily p n ρ) (monomial B 1)) ∈
    weightAtMost p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p 1 B)

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def GridInterpolationBound (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (ResidueClosureWittVectors p))
        (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ weightAtMost p dep (PrimeCoordinates.PrimeFieldClosure p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p)
          (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : ResidueClosureWittVectors p)) (Ξ l))
              (indicatorWeight2 T) (θ' + θ)) →
      ∀ z : Fin d → ResidueClosureWittVectors p,
        Q ∈ translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval z (Ξ l))
            (indicatorWeight2 T) θ'

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
open HeightElimination

def LogHouseEvalBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) →
        hasDegreeAndHeightBound k Q J ρ →
  logHouse (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def ScaledLiftCompatibility : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* ResidueClosureWittVectors p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → ResidueClosureWittVectors p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : ResidueClosureWittVectors p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : ResidueClosureWittVectors p) ^ inputDenominatorExp (s := s) (k := k) n e pl v l *
      vertexWittFamily (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)))^[n - coordinateDepth ι κ Unit n s l]
        (σ (integralInputTuple (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace NormalizedGainProperties

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_sup_add_finrank_inf2 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrank_mono_real {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem dimension_gain_nonneg (A B : Submodule K W) : 0 ≤ dimensionGain A B := by
  have := finrank_mono_real (le_sup_right : B ≤ A ⊔ B)
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

theorem dimension_gain_le_finrank (A B : Submodule K W) : dimensionGain A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

omit [FiniteDimensional K W] in
theorem dimension_gain_eq_zero_of_le {A B : Submodule K W} (h : A ≤ B) : dimensionGain A B = 0 := by
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; rw [sup_eq_right.2 h, sub_self]

theorem dimension_gain_triangle (A B C : Submodule K W) : dimensionGain A C ≤ dimensionGain A B + dimensionGain B C := by
  have h1 := finrank_sup_add_finrank_inf2 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrank_mono_real (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrank_mono_real (le_inf le_sup_right le_sup_left)
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

theorem dimension_gain_inf_le_add (A B C : Submodule K W) : dimensionGain A (B ⊓ C) ≤ dimensionGain A B + dimensionGain A C := by
  have h1 := finrank_sup_add_finrank_inf2 (A ⊔ B) (A ⊔ C)
  have h2 := finrank_sup_add_finrank_inf2 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrank_mono_real (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrank_mono_real (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

theorem dimension_gain_sup_le_add (A A' C : Submodule K W) : dimensionGain (A ⊔ A') C ≤ dimensionGain A C + dimensionGain A' C := by
  have h1 := finrank_sup_add_finrank_inf2 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrank_mono_real (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrank_mono_real (le_inf le_sup_right le_sup_right)
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain; linarith

theorem dimension_gain_dualAnnihilator (A A' : Submodule K W) :
    dimensionGain A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have hFinrankInter : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have hFinrankA : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold AuxiliaryTheory.CoordinateModels.dimensionGain
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem div_le_div_add_div2 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one_of_le_nonneg {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem eval_annihilator_eq_dualAnnihilator {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ResidueClosureWittVectors p) (x : LatticeExpression (Constraint ι V)) :
    x.eval (constraintAnnihilator p dep N y) = (expressionSubspace p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (constraintAnnihilator p dep N y) ⊔ x'.eval (constraintAnnihilator p dep N y) =
      (expressionSubspace p dep N y x ⊓ expressionSubspace p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (constraintAnnihilator p dep N y) ⊓ x'.eval (constraintAnnihilator p dep N y) =
      (expressionSubspace p dep N y x ⊔ expressionSubspace p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end NormalizedGainProperties

open NormalizedGainProperties in
theorem normalized_gain_properties_hold : NormalizedGainProperties := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N) :=
      Nat.cast_nonneg _
  have he : ∀ w : LatticeExpression (Constraint ι V), w.eval (constraintAnnihilator p dep N y) =
      (expressionSubspace p dep N y w).dualAnnihilator :=
    eval_annihilator_eq_dualAnnihilator p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold normalizedDimensionGain normalizedDimDrop; rw [he, he, dimension_gain_dualAnnihilator]
  · exact div_nonneg (dimension_gain_nonneg _ _) hd
  · exact div_le_one_of_le_nonneg (dimension_gain_le_finrank _ _) hd
  · intro h
    unfold normalizedDimensionGain
    rw [he, he, dimension_gain_eq_zero_of_le (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold normalizedDimensionGain; exact div_le_div_add_div2 (dimension_gain_triangle _ _ _) hd
  · unfold normalizedDimensionGain
    exact div_le_div_add_div2 (by
      show dimensionGain _ (x'.eval (constraintAnnihilator p dep N y) ⊓ x''.eval (constraintAnnihilator p dep N y)) ≤ _
      exact dimension_gain_inf_le_add _ _ _) hd
  · unfold normalizedDimensionGain
    exact div_le_div_add_div2 (by
      show dimensionGain (x.eval (constraintAnnihilator p dep N y) ⊔ x'.eval (constraintAnnihilator p dep N y)) _ ≤ _
      exact dimension_gain_sup_le_add _ _ _) hd

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace GainLowerBoundFromMultiplier
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ResidueClosureWittVectors p}

omit [Fintype ι] in
theorem eval_le_dualAnnihilator (x : LatticeExpression (Constraint ι V)) :
    x.eval (constraintAnnihilator p dep N y) ≤ (expressionSubspace p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (constraintAnnihilator p dep N y) ⊔ x'.eval (constraintAnnihilator p dep N y) ≤
      (expressionSubspace p dep N y x ⊓ expressionSubspace p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (constraintAnnihilator p dep N y) ⊓ x'.eval (constraintAnnihilator p dep N y) ≤
      (expressionSubspace p dep N y x ⊔ expressionSubspace p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem map_subtype_le_coannihilator (x : LatticeExpression (Constraint ι V)) :
    (expressionSubspace p dep N y x).map (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype ≤
      boundedCoannihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N (x.eval (constraintAnnihilator p dep N y)) := by
  have h := le_iff_bounded_coannihilator_le.1 (eval_le_dualAnnihilator (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (expressionSubspace p dep N y x).dualAnnihilator =
      truncatedAnnihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N ((expressionSubspace p dep N y x).map
              (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype) := by
    rw [truncatedAnnihilator, Submodule.comap_map_eq_of_injective (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).injective_subtype]
  rw [e, bounded_coannihilator_annihilator]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem eval_atom_univ_eq_truncated_annihilator (v : V) (θ : ℝ) :
    (LatticeExpression.atom (Constraint.t v Finset.univ θ) : LatticeExpression (Constraint ι V)).eval (constraintAnnihilator p dep N y) =
      truncatedAnnihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N (translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (y v) (indicatorWeight2 Finset.univ) (θ * N)) :=
  rfl

end GainLowerBoundFromMultiplier

open GainLowerBoundFromMultiplier in
theorem gain_lower_bound_holds : GainLowerBoundFromMultiplier := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weightBelow p dep (PrimeCoordinates.PrimeFieldClosure p) 1 (θ * N),
      F * Q ∈ boundedCoannihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N (x'.eval (constraintAnnihilator p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype) hA
    exact map_subtype_le_coannihilator x' hm
  have key := finrank_weightBelow_le_dimensionGain (N := N) (b := x'.eval (constraintAnnihilator p dep N y)) (θ := θ * N) hF hb
  rw [← eval_atom_univ_eq_truncated_annihilator (N := N) (y := y) v θ] at key
  rw [normalizedDimensionGain]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end
