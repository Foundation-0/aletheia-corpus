import AbcConjecture.NumberFields.CurveHeightBound.IntermediateStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section
variable {K : Type} [Field K]
def HasWeightedDegreeLE (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def dt (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def d0 (G u : K[X][X]) : K[X][X] := derivative G * dt u - dt G * derivative u
abbrev tp (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure Aff (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  wG : HasWeightedDegreeLE a (a * N) G
  irr : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  dΔ : Δ.natDegree = a * N * (N - 1)
  wb : HasWeightedDegreeLE a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  wc : HasWeightedDegreeLE a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  ct : dt c = dt G ^ p * tp p - G ^ (p - 1) * dt G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * dt G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def Rep (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs qt R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * qt - b ^ p * dt G ^ p * qs - R'

def HasSmallNorm (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  HasWeightedDegreeLE a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ HasWeightedDegreeLE a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def k1 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def WeightLaws : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), HasWeightedDegreeLE a n u → HasWeightedDegreeLE a m v → HasWeightedDegreeLE a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), HasWeightedDegreeLE a n u → HasWeightedDegreeLE a n v → HasWeightedDegreeLE a n (u + v) ∧ HasWeightedDegreeLE a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → HasWeightedDegreeLE a n u → HasWeightedDegreeLE a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), HasWeightedDegreeLE a n u → HasWeightedDegreeLE a (n - 1) (dt u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), HasWeightedDegreeLE a n u → HasWeightedDegreeLE a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → HasWeightedDegreeLE a (a * N) G → HasWeightedDegreeLE a n u →
    HasWeightedDegreeLE a n (u %ₘ G) ∧ HasWeightedDegreeLE a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (HasWeightedDegreeLE a (n + h.natDegree) (C h * u) ↔ HasWeightedDegreeLE a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), HasWeightedDegreeLE a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def RepDerivation : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  Aff p a N G b c Δ →
  (∀ q qs qt R R' : K[X][X], Rep p G b c Δ q qs qt R R' →
    Rep p G b c Δ (d0 G q - derivative G * tp p * qt + dt G * X ^ (p - 1) * qs) (d0 G qs) (d0 G qt)
      (d0 G R - derivative G * tp p * R') (d0 G R')) ∧
  (∀ w q qs qt R R' : K[X][X], Rep p G b c Δ q qs qt R R' → Rep p G b c Δ (w * q) (w * qs) (w * qt) (w * R) (w * R')) ∧
  (∀ q qs qt R R' q₂ qs₂ qt₂ R₂ R₂' : K[X][X], Rep p G b c Δ q qs qt R R' → Rep p G b c Δ q₂ qs₂ qt₂ R₂ R₂' →
    Rep p G b c Δ (q + q₂) (qs + qs₂) (qt + qt₂) (R + R₂) (R' + R₂')) ∧
  Rep p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def NoTangentSolution : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), Aff p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * d0 G R - R * d0 G R' - derivative G * tp p * R' ^ 2

def WeightOfFactor : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → HasWeightedDegreeLE a (a * N : ℕ) G → HasWeightedDegreeLE a (a * G₁.natDegree : ℕ) G₁ ∧ HasWeightedDegreeLE a (a * G₂.natDegree : ℕ) G₂

end AbcNumberFields.D
