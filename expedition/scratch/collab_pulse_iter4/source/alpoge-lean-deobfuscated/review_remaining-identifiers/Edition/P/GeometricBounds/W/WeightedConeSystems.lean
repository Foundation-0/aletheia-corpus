/- Reading edition
Defines polynomial systems with weighted coordinates, their points, scaling, valuative
boundedness and height conditions, and states a uniform height bound for systems of
bounded size.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly
import P.Vojta.A.AlgebraicSizeEstimateAssembly

noncomputable section

open MvPolynomial NumberField Module ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.Cone

structure System where
  N : ℕ
  A : ℕ
  r : ℕ
  q : ℕ
  wt : Fin N → ℤ
  W : ℕ
  E : ℕ
  additional_joint_input_proof : Finset (Fin N)
  base : Fin r
  eqn : Fin q → MvPolynomial (Fin N) ℤ
  presentedSubmodule : Fin r → Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin A) ℤ
  δ : Fin r → Fin q → MvPolynomial (Fin N) ℤ

namespace System
variable (Q : System) {L : Type} [Field L]

def Size2 (s : ℕ) : Prop := 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s ∧
  ∀ i, Bounded2 s (Q.eqn i) ∧ ∀ S, Bounded2 s (Q.presentedSubmodule S i) ∧ Bounded2 s (Q.δ S i)

def scale_transfer_props (μ : L) (x : Fin Q.N → L) (p : Fin Q.N) : L := μ ^ Q.wt p * x p

def pow (x : Fin Q.N → L) (p : Fin Q.N) : L := if 0 < Q.wt p then x p ^ (Q.W / (Q.wt p).toNat) else 0

def IsPoint2 (x : Fin Q.N → L) : Prop := (∀ i, aeval x (Q.eqn i) = 0) ∧ ∃ l, aeval x (Q.δ Q.base l) ≠ 0

def IsGlobalSection (x : Fin Q.N → L) (S : Fin Q.r) (b : Fin Q.N ⊕ Fin Q.A → L) : Prop :=
    ∀ i, aeval (Sum.elim x b) (Q.presentedSubmodule S i) = 0

def forms2 (x : Fin Q.N → L) : Set (Fin Q.r × (Fin Q.N → L)) := {z | ∃ b, Q.IsGlobalSection x z.1 (Sum.elim z.2 b)}

def IsSplitAlong (x : Fin Q.N → L) : Prop := ∀ (L' : Type) [Field L'] (ρ : L →+* L'), ∀ z ∈ Q.forms2 (ρ ∘ x),
  ∃ z' ∈ Q.forms2 x, z = (z'.1, ρ ∘ z'.2)

def Good (x : Fin Q.N → L) (O : ValuationSubring L) : Prop :=
  ∃ z ∈ Q.forms2 x, (∀ p, z.2 p ∈ O) ∧ ∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1

def ImportedBelow (x : Fin Q.N → L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ z ∈ Q.forms2 x, ∃ p ∈ Q.additional_joint_input_proof, O.valuation (a ^ Q.wt p) ≤ O.valuation (z.2 p)

def RationalPairAbove (x : Fin Q.N → L) (v : AbsoluteValue L ℝ) (a : L) : Prop :=
  a ≠ 0 ∧ ∃ z ∈ Q.forms2 x, ∀ p ∈ Q.additional_joint_input_proof, v (z.2 p) ≤ v (a ^ Q.wt p)

structure BoxEstimates : Prop where
  weights : 0 < Q.W ∧ (∀ p, Q.wt p ≠ 0 → Q.wt p ∣ Q.W) ∧ ∀ p ∈ Q.additional_joint_input_proof, 0 < Q.wt p
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L), Q.IsPoint2 x → (Q.base, x) ∈ Q.forms2 x ∧
    (∀ p, Q.wt p ≤ 0 → x p = 0 ∨ Q.wt p = 0 ∧ x p = 1) ∧ (∀ z ∈ Q.forms2 x, ∃ p ∈ Q.additional_joint_input_proof, z.2 p ≠ 0) ∧
      ∀ μ ≠ (0 : L), Q.IsPoint2 (Q.scale_transfer_props μ x) ∧ ∀ z ∈ Q.forms2 x, (z.1,
          Q.scale_transfer_props μ z.2) ∈ Q.forms2 (Q.scale_transfer_props μ x)
  pullback_unique : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) S b, Q.IsPoint2 x → Q.IsGlobalSection x S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L, (∀ i, ∑ l, v l * aeval (Sum.elim x b) (pderiv (Sum.inr l) (Q.presentedSubmodule S i)) = 0) → v = 0
  unit : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.IsPoint2 x →
    O.valuation (Q.W : L) = 1 → ∀ z ∈ Q.forms2 x, (∀ p, z.2 p ∈ O) → (∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1) →
      (∃ p ∈ Q.additional_joint_input_proof, O.valuation (z.2 p) = 1) ∧
        ∀ η : L, O.valuation η = 1 → ∃ l, O.valuation (aeval (Q.scale_transfer_props η z.2) (Q.δ z.1 l)) = 1
  below : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.IsPoint2 x →
    (∀ c : ℚ, (c : L) ∈ O) → Q.Good x O → Q.ImportedBelow x O 1

def valuationExponent (c : ℕ) : ℕ := Q.W * ((Q.N + 1) ^ (c + 1) * (c + 1)).factorial

def Approximation3 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (n c j k : ℕ) (x : Fin Q.N → K)
  (D : Basis (Fin n) K (Derivation ℚ K K)), 0 < n → Q.IsPoint2 x → gen x = ⊤ → Q.IsSplitAlong (algebraMap K L ∘ x) →
  (Q.forms2 (algebraMap K L ∘ x)).encard ≤ c → ∃ f ≠ (0 : K), ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
    ∃ u : Fin n → K, (Q.Good (algebraMap K L ∘ x) O → ∀ i, O.valuation (algebraMap K L (u i)) = 1) ∧
      ∀ a, Q.ImportedBelow (algebraMap K L ∘ x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (algebraMap K L (Q.pow x p)) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.valuationExponent c) * algebraMap K L (Q.pow x p ^ k * f)) ≤
          B ^ (n + 2) * O.valuation (algebraMap K L (placeVolumeSum D u)) ^ (j * Q.valuationExponent c + k * Q.E + 1)

def HasGoodReductionOutside {F : Type} [Field F] [NumberField F] (x : Fin Q.N → F) (S : Set (FinitePlace F)) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E], Q.IsSplitAlong (algebraMap F E ∘ x) →
    ∀ v ∉ ArithmeticModel.four_point_height_bound E S, v (Q.W : E) = 1 → ∃ μ ≠ (0 : F),
        ∃ z ∈ Q.forms2 (algebraMap F E ∘ Q.scale_transfer_props μ x),
      (∀ p, v (z.2 p) ≤ 1) ∧ (∃ l, v (aeval z.2 (Q.δ z.1 l)) = 1) ∧
        ∀ a ∈ IntermediateField.adjoin F (Set.range z.2), ∃ b : F, v a = v (algebraMap F E b)

def PlaceSumBound (r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (x : Fin Q.N → F) (S : Set (FinitePlace F)), Q.IsPoint2 x → S.Finite → Q.HasGoodReductionOutside x S →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (a : InfinitePlace E → E) (b : FinitePlace E → E),
      (∀ v, Q.RationalPairAbove (algebraMap F E ∘ x) v.1 (a v)) ∧ (∀ v, Q.RationalPairAbove (algebraMap F E ∘ x) v.1 (b v)) ∧
      {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
      ∑ v : InfinitePlace E, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace E, Real.log (v (b v)) ≤
        finrank F E * ((1 + ε) * (primeSum2 S + Real.log |(discr F : ℝ)|) + B)

end System

def UniformConeHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : System), Q.Size2 g → Q.BoxEstimates → Q.Approximation3 → Q.PlaceSumBound g (1 / (g + 1)) (G g)

end ArithmeticCore.MilnorWood2.Cone
