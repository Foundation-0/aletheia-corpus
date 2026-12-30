import AbcConjecture.NumberFields.AuxiliaryPolynomial.Statement
import AbcConjecture.NumberFields.Foundations.LiouvilleRule
import AbcConjecture.NumberFields.Foundations.Statement

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace AbcNumberFields.Sharp
open AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

abbrev Unknown (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev Place (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def form (r : ℕ) : Fin 3 → MvPolynomial (Unknown r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def relation (r : ℕ) (v : Fin 3) : MvPolynomial (Unknown r) ℤ :=
  form r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def place (r : ℕ) : ℕ → Place r → MvPolynomial (Unknown r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => form r i.succ
  | _, _ => 1
def exponent (r m D κ : ℕ) : ℕ → Place r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def stageSize {r : ℕ} (D N κ : ℕ) (τ : Unknown r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def dataSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def sharpClass (D N : ℕ) : Submodule K (O K (constDepth 2 (m + 1))) :=
  weightedDegreeLE p _ K 1 N ⊓ (⨅ i : Fin 2, weightedDegreeLE p _ K (towerIndicator {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), valGe p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def polyInUnknowns : O K (constDepth 2 (m + 1)) →ₐ[K] O K fun _ : Unknown r => m + 1 :=
  ev K _ fun i => uni p (fun _ : Unknown r => m + 1) K (.inl i)
def relationPoint : Pt p (Fin 3) (O K fun _ : Unknown r => m + 1) :=
  fun v => aeval (uni p (fun _ : Unknown r => m + 1) K) (relation r v)
def killed (D N κ k : ℕ) (τ : Unknown r → ℝ) : ℕ → Submodule K (O K fun _ : Unknown r => m + 1) :=
  null p K (m + 1) k (relationPoint p K r m) τ (stageSize D N κ τ)
    fun j f => bar p _ _ (MvPolynomial.map (Int.castRingHom K) (place r j f)) ^ exponent r m D κ j f
end Prime

def Certificate (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (Kb p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ bar p _ (Kb p) h ∈ sharpClass p (Kb p) r m D N * weightedDegreeLE p _ (Kb p) 1 δ

def CertificateOfRoom : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  Auxiliary.Room 3 m D i N T → Certificate r m D N (Elimination.elimBound 2 m N)

def UnknownLaws : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : Unknown r → ℝ) (γ : ℝ) (P : O K (constDepth 2 (m + 1))), P ∈ weightedDegreeLE p _ K (fun i => τ (.inl i)) γ →
    polyInUnknowns p K r m P ∈ weightedDegreeLE p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, polyInUnknowns p K r m (bar p _ K f) = bar p _ K (rename Sum.inl f)

def LocusParameters : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : O K (constDepth 3 (m + 1)) →ₐ[K] O K fun _ : Unknown r => m + 1,
    ψ (X (u0 m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : O K (constDepth 3 (m + 1))), 0 ≤ γ → Q ∈ weightedDegreeLE p _ K 1 γ → ψ Q ∈ weightedDegreeLE p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : O K (constDepth 2 (m + 1)), polyInUnknowns p K r m P =
      ev K _ (Pt.map (ψ : _ →+* _) (xo p K m v (e + 1)) + Pi.single (![0, 1, 0] v) (relationPoint p K r m v)) P

def LocusDegrees : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : O K (constDepth 2 (m + 1))), 0 ≤ γ → P ∈ weightedDegreeLE p _ K 1 γ →
    ev K _ (xo p K m v e) P ∈ weightedDegreeLE p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : O K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ weightedDegreeLE p _ K 1 γ →
    ev K _ (relationPoint p K r m) Q ∈ weightedDegreeLE p _ K 1 ((r ^ 2 + 1) * γ)

def PlaceDivides : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : O K (constDepth 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ weightedDegreeLE p _ K 1 N → P ∈ valGe p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → polyInUnknowns p K r m P ∈
    (Submodule.span K {bar p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ null₀ p K (m + 1) k (relationPoint p K r m)) *
      weightedDegreeLE p _ K 1 k

def FirstStage : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : Unknown r → ℝ), 1 ≤ m →
  2 * D ≤ N → dataSize r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ sharpClass p K r m D N,
    polyInUnknowns p K r m P ∈ killed p K r m D N κ k τ 1

def SecondStage : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : Unknown r → ℝ), Certificate r m D N κ →
  1 ≤ m → 2 * D ≤ N → dataSize r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  bar p _ (Kb p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ killed p (Kb p) r m D N κ k τ 2

def Sorting : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (AbcVojtaHyperbolicity.natRadical x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def SlowData : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, Slow k Q J (relation r v)) ∧ ∀ j f, Slow k Q J (place r j f)

def Gap (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def TripleData : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → Gap j r m D N → dataSize r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (AbcVojtaHyperbolicity.natRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : Unknown r → ℤ) (τ : Unknown r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ lp (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (relation r v) = 0) ∧
    ∀ s < 2, (∀ f, exponent r m D κ s f ≤ k ∧ 0 < eval z (place r s f) ∧ lp (eval z (place r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (place r s f)) (eval z (place r s f'))) ∧ 0 ≤ stageSize D N κ τ s ∧
      stageSize D N κ τ s + 1 / k ≤ ∑ f, exponent r m D κ s f * (lp (eval z (place r s f)) / (4 * Real.log c))

def RadicalAbove (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (AbcVojtaHyperbolicity.natRadical (a * b * c))

def HeightBoundOfSmallRadical : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → Gap j r m D N → dataSize r N κ ≤ k →
  2 ≤ B → Certificate r m D N κ → Calc (Unknown r) (Fin 3) (Place r) (m + 1) 2 k B B → RadicalAbove j B

def CertificateOf : Prop := Auxiliary.AuxiliaryPolynomial → Elimination.Elim → CertificateOfRoom
def PlaceDividesOf : Prop := LocusParameters → LocusDegrees → PlaceDivides
def FirstStageOf : Prop := UnknownLaws → PlaceDivides → FirstStage
def SecondStageOf : Prop := UnknownLaws → FirstStage → SecondStage
def TripleDataOf : Prop := Sorting → TripleData
def SmallRadicalHeightBoundOf : Prop := SlowData → TripleData → SecondStage → HeightBoundOfSmallRadical

end AbcNumberFields.Sharp
