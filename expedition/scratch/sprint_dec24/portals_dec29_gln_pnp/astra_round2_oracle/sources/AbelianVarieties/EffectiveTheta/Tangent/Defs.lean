import AbelianVarieties.EffectiveTheta.Theta.Parts
import AbelianVarieties.EffectiveTheta.ModularCone.Statement

namespace ThetaBound

open AnalyticThetaSeries.K Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def wronskian (Ω : Matrix ν ν ℂ) (A : Option ν → V ν) : ℂ := (of fun i j => jet Ω (A i) j).det

def Congruent (n : ℕ) (a a' : V ν) : Prop := ∃ l, a - a' = torsion n l

noncomputable def partialInversion (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive Step : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : Step Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) : Step Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : Step Ω (partialInversion i Ω)

structure Move (ν : Type) where
  map : V ν ≃ V ν
  phase : V ν → ℂ
  congruent : ∀ n a a', Congruent n (map a) (map a') ↔ Congruent n a a'
  map_zero : Congruent 2 (map 0) 0
  norm_phase : ∀ a, ‖phase a‖ = 1
  phase_pow : ∀ M l, Even M → phase (torsion M l) ^ (4 * M) = 1

def Move.Carries (γ : Move ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, ThetaSeriesValue Ω a = c * γ.phase a * ThetaSeriesValue Ω' (γ.map a)) ∧ ∀ A, wronskian Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * wronskian Ω' fun i => γ.map (A i)) ^ 4

def Move.Modular (γ : Move ν) : Prop :=
  (∀ Ω, InSiegelHalfSpace₂ Ω → ∃ Ω', InSiegelHalfSpace₂ Ω' ∧ γ.Carries Ω Ω') ∧ ∀ Ω', InSiegelHalfSpace₂ Ω' → ∃ Ω, InSiegelHalfSpace₂ Ω ∧ γ.Carries Ω Ω'

def ImAtLeast (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def period (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure Estimates (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  siegel : ∀ Ω ∈ F, InSiegelHalfSpace₂ Ω
  reduce : ∀ Ω, InSiegelHalfSpace₂ Ω → ∃ Ω' ∈ F, Relation.ReflTransGen Step Ω Ω'
  imAtLeast : ∀ Ω ∈ F, ImAtLeast (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, InSiegelHalfSpace₂ Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r → Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : ThetaIndex ν N, 1 / 2 ≤ ‖ThetaSeriesValue Ω (pt b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → ThetaIndex ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖wronskian Ω fun i => a + pt (I i)‖) ∧
      ∃ q, Congruent 4 q 0 ∧ ∀ a, Congruent 2 a q → ‖ThetaSeriesValue Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  immersion : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : ThetaIndex ν N, HasDerivAt (fun t : ℂ => ThetaSeriesValue (Ω + t • Z) (pt b)) (c * ThetaSeriesValue Ω (pt b)) 0) → Z = 0

end

def JetPeriodic : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), InSiegelHalfSpace₂ Ω → ∀ a, jet Ω a none = ThetaSeriesValue Ω a ∧
  ∀ m j, jet Ω (a + lat m) j = ex (sym a (lat m) + (m.1 ⬝ᵥ m.2 : ℤ)) * jet Ω a j

def ModularAction : Prop := ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), InSiegelHalfSpace₂ Ω → Relation.ReflTransGen Step Ω Ω' →
  ∃ γ : Move (Fin g), γ.Modular ∧ γ.Carries Ω Ω'

def NullInClass : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), InSiegelHalfSpace₂ Ω → ∀ q, ∃ a, Congruent 2 a q ∧ ThetaSeriesValue Ω a ≠ 0

def Reduction : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), Estimates (N g) (R g) F

def JetBound : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → ImAtLeast (1 / R) Ω →
  ∀ a j, ‖jet Ω a j‖ ≤ (10 * R) ^ (g + 1)

def JetExpansion : Prop := ∀ (g M : ℕ) (b : ThetaIndex (Fin g) M) (j : Option (Fin g)),
  ModularCone.HasCyclotomicFourierSeries {ξ | InSiegelHalfSpace₂ (period M ξ)} (2 * g + 2) fun ξ => j.elim 1 (fun _ => (M : ℂ)) * jet (period M ξ) (pt b) j

end ThetaBound
