module
public import AbcConjecture.NumberFields.TorusDescent.TorusLattice
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.HeightBound
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Descent
public import AbcConjecture.NumberFields.Statement.Explicit

@[expose] public section

open scoped BigOperators
noncomputable section

def AbcVojtaHyperbolicity.UniformSharpThree : Prop := ∀ d n : ℕ,
  AtSharp d (1 / (n + 1)) (tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace AbcNumberFields.TorusTowers
open MvPolynomial NumberField AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def formValue {X b s r d : ℕ} {a : Fin d → ℚ} (S : State X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def SimpleState : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : State X b s r a), 2 ≤ X → r ≤ b →
  ∃ S' : State X ((b + 2) ^ 3) s r a, S'.coords = S.coords ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.coords).toRingHom (formValue S' i) ≠ 0

def SeriesRoot : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 → (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def ValueRelation : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ SmallPoly X b (G i)) → Small X b P →
    ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧ SmallPoly X ((b + 2) ^ 16 ^ (r + 1)) R ∧
      ∀ (A : Type) [CommRing A] (t : Fin s → A) (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
        R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def ValueHeight : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (P : MvPolynomial (Fin d) ℤ),
  Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e → l1Norm P ≤ X ^ b →
    Height.logHeight₁ (aeval (charCoeff d x₀) P) ≤ e * d ^ 2 * (AbcVojtaHyperbolicity.ht x₀ + 1) + b * Real.log X

def GainMono : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ) (V : Matrix σ ι' ℚ) (G G' : ℝ),
  G' ≤ G → LatticeGain (x ∘ f) (V.submatrix id f) G → LatticeGain x V G'

def stateTangent {X b s r d : ℕ} {a : Fin d → ℚ} (S : State X b s r a) (w : Fin s → Fin r → ℚ) (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def Slopes {X b s r d : ℕ} {a : Fin d → ℚ} (S : State X b s r a) (w : Fin s → Fin r → ℚ) : Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.coords).toRingHom (formValue S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.coords).toRingHom (formValue S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.coords (pderiv c P) * formValue S i ^ k) = 0

def ArcsOrRelation : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : State X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → Slopes S w → (∀ i, Small 2 c (ξ i)) →
    HasRelation X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.coords ∨ HasArcs ξ a (Matrix.of (stateTangent S w))

def StateSystem : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : State X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → Slopes S w → (∀ i, Small 2 c (ξ i)) →
  (∀ i, S.coords i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ) (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'), 0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, Small X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧ aeval x (AbcNumberFields.V.Four.jacobian ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    IsTangent ρ x V ∧ (∀ i, x (.inl i) = S.coords i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * stateTangent S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ l1Norm P ≤ X ^ (c + 3 * b + 1) ∧ x l = aeval a P

def stepLog (d n L : ℕ) : ℕ := nextLog (symbolSize d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def Step : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : State X (2 ^ 2 ^ L) s r (charCoeff d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r = d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcVojtaHyperbolicity.ht x₀ / (n + 2) ≤ AbcVojtaHyperbolicity.ht x₀ - AbcVojtaHyperbolicity.normalizedLogRadical x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ stepLog d n L : ℕ) * Real.log X ≤ AbcVojtaHyperbolicity.ht x₀ →
  Rel (2 ^ 2 ^ stepLog d n L) m (AbcVojtaHyperbolicity.ht x₀) S.coords

def ArcsOrRelationOf : Prop := SeriesRoot → ValueRelation → ArcsOrRelation
def StepOf : Prop := SimpleState → ArcsOrRelation → StateSystem → ValueHeight → GainMono → Symbols → TorusWith → Step

def threshold (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => stateZeroBound (2 ^ 2 ^ L)
  | s + 1, L => (4 * threshold d n s (stepLog d n L + 6) + 2) ^ 2 ^ 2 ^ stepLog d n L

def sharpThree (d n : ℕ) : ℕ := threshold d n d (d + n + 2)

def DescentOf : Prop := StateDescent Descent.descentBound → StateZero stateZeroBound → StateMono → Step →
  ∀ d n : ℕ, AbcVojtaHyperbolicity.AtSharp d (1 / (n + 1)) (sharpThree d n)

def ThreeBound : Prop := ∀ d n : ℕ,
  sharpThree d n ≤ AbcVojtaHyperbolicity.tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end AbcNumberFields.TorusTowers
