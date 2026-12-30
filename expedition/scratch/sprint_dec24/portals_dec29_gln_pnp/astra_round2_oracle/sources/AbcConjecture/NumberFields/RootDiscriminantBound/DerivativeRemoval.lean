import AbcConjecture.NumberFields.AllDegrees.Lattice

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module

section Sizes
variable (F : Type) [Field F] [NumberField F]
def digits : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def differentSize : ℝ := Real.log (3 * coverRadius F) + logRootDisc F
end Sizes

def value {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R := ∑ J, (c J : R) * jetRow s ∅ J

structure IsNumberSystem {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) : Prop where
  lift : ∀ x : 𝓞 F, ∃ c, value s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  near : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * jetRow (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, value s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def ExistsNumberSystem : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * digits F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * digits F * differentSize F)) ∧
  IsNumberSystem s (10 ^ 5 * digits F ^ 2 * differentSize F)

def jetForm {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R) (g : Matrix (JetIndex m r) (JetIndex m r) R) (I : JetIndex m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * jetRow s I'.1 J

def WeightLe {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop := ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure JetFlag {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ) (ℓ H E : ℝ) where
  g : Matrix (JetIndex m r) (JetIndex m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : JetIndex m r → ℕ
  rank_inj : Function.Injective rank
  step : JetIndex m r → 𝓞 F
  step_ne : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : JetIndex m r → ℝ
  wt_le : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, value s c = 0 ∧ jetForm s g I c = N * step I ∧ (∀ I', rank I < rank I' → jetForm s g I' c = 0) ∧
    WeightLe ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E

structure RemovalData (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * digits F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  house_le : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, value s c = x ∧ WeightLe ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → JetFlag s m ℓ H (n ^ 5 * differentSize F + T)

def liftSize (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * digits F ^ 2 * (differentSize F + Real.log (K + 1))
def flagLoss (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * digits F) ^ (n + 3)

def ExistsRemovalData : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (RemovalData F n K (liftSize F n K) (flagLoss F n))

end AbcNumberFields.DegreeFree
