/- Reading edition
Defines elementary period matrix transformations and formulates criteria for theta jet
covariance, nonvanishing, quantitative reduction, projective immersion, and bounded
Fourier expansions.
-/

import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.E.ExplicitFourierSystemHeightConstants

namespace PeriodLatticeRealization

open Transcendence.K Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def jetDeterminant (Ω : Matrix ν ν ℂ) (A : Option ν → V ν) : ℂ := (of fun i j => jets Ω (A i) j).det

def CongruentModLattice (n : ℕ) (a a' : V ν) : Prop := ∃ l, a - a' = scaledShiftPoint n l

noncomputable def partialInversion (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive ForwardStep : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : ForwardStep Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) : ForwardStep Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : ForwardStep Ω (partialInversion i Ω)

structure ThetaCharTransformation (ν : Type) where
  map : V ν ≃ V ν
  phase : V ν → ℂ
  reducesTo_map : ∀ n a a', CongruentModLattice n (map a) (map a') ↔ CongruentModLattice n a a'
  map_zero : CongruentModLattice 2 (map 0) 0
  norm_phase : ∀ a, ‖phase a‖ = 1
  hPhasePow : ∀ M l, Even M → phase (scaledShiftPoint M l) ^ (4 * M) = 1

def ThetaCharTransformation.AffineCompatible (γ : ThetaCharTransformation ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, thetaChar Ω a = c * γ.phase a * thetaChar Ω' (γ.map a)) ∧ ∀ A, jetDeterminant Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * jetDeterminant Ω' fun i => γ.map (A i)) ^ 4

def ThetaCharTransformation.IsBiTotal (γ : ThetaCharTransformation ν) : Prop :=
  (∀ Ω, CellAssignment Ω → ∃ Ω', CellAssignment Ω' ∧ γ.AffineCompatible Ω Ω') ∧ ∀ Ω', CellAssignment Ω' → ∃ Ω, CellAssignment Ω ∧ γ.AffineCompatible Ω Ω'

def ImaginaryPartLowerBound (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def periodMatrixOfCoords (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure ThetaReductionDomain (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  siegelProof : ∀ Ω ∈ F, CellAssignment Ω
  reduce : ∀ Ω, CellAssignment Ω → ∃ Ω' ∈ F, Relation.ReflTransGen ForwardStep Ω Ω'
  hReduced17 : ∀ Ω ∈ F, ImaginaryPartLowerBound (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, CellAssignment Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r → Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : LayeredIndex ν N, 1 / 2 ≤ ‖thetaChar Ω (point2 b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → LayeredIndex ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖jetDeterminant Ω fun i => a + point2 (I i)‖) ∧
      ∃ q, CongruentModLattice 4 q 0 ∧ ∀ a, CongruentModLattice 2 a q → ‖thetaChar Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  hNondegenerate16 : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : LayeredIndex ν N, HasDerivAt (fun t : ℂ => thetaChar (Ω + t • Z) (point2 b)) (c * thetaChar Ω (point2 b)) 0) → Z = 0

end

def ThetaJetTranslationLaws : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), CellAssignment Ω → ∀ a, jets Ω a none = thetaChar Ω a ∧
  ∀ m j, jets Ω (a + localShiftPoint m) j = ex (sym a (localShiftPoint m) + (m.1 ⬝ᵥ m.2 : ℤ)) * jets Ω a j

def ThetaTransformationAlongForwardSteps : Prop := ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), CellAssignment Ω → Relation.ReflTransGen ForwardStep Ω Ω' →
  ∃ γ : ThetaCharTransformation (Fin g), γ.IsBiTotal ∧ γ.AffineCompatible Ω Ω'

def ThetaNonvanishingModuloHalfLattice : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), CellAssignment Ω → ∀ q, ∃ a, CongruentModLattice 2 a q ∧ thetaChar Ω a ≠ 0

def ExistsComputableReductionDomain : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), ThetaReductionDomain (N g) (R g) F

def JetValueBound : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → ImaginaryPartLowerBound (1 / R) Ω →
  ∀ a j, ‖jets Ω a j‖ ≤ (10 * R) ^ (g + 1)

def JetFourierExpansionBound : Prop := ∀ (g M : ℕ) (b : LayeredIndex (Fin g) M) (j : Option (Fin g)),
  HeightConstants.HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (2 * g + 2) fun ξ => j.elim 1 (fun _ => (M : ℂ)) * jets (periodMatrixOfCoords M ξ) (point2 b) j

end PeriodLatticeRealization
