import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.Defs

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (frameOrd)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (lowSum twist levelWeight)

def FrameSubstDiv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : O K (constDepth 2 (m + 1))) (I : Mon (constDepth 2 (m + 1))) (y : Letter r) (L U : WittVector p (O K (depOne r m)))
    (N : ℕ), P ∈ frameOrd p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * deg p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : Var (depOne r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : Var (depOne r m)) ∉ (U.coeff j).vars) →
    ∃ R : O K (depOne r m),
      ev K (constDepth 2 (m + 1)) ![L, WittVector.map C θ * L + uni p (depOne r m) K y ^ e * U] (D p K I P) =
        barVar p K r m y ^ N * R

def BarDivDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Letter r) (N : ℕ) (Q R : O K (depOne r m))
    (ω : Letter r → ℝ) (γ : ℝ), Q = barVar p K r m y ^ N * R → Q ∈ weightedDegreeLE p (depOne r m) K ω γ →
    R ∈ weightedDegreeLE p (depOne r m) K ω (γ - N * ω y)

def ProductDiv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → Letter r) (N : Fin n → ℕ)
    (Q : O K (depOne r m)), Function.Injective y → (∀ j, ∃ R, Q = barVar p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, barVar p K r m (y j) ^ N j) * R

def HighPart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : O K (constDepth 2 (m + 1))) (x : Pt p (Fin 2) (O K (depOne r m)))
    (w : WittVector p (O K (depOne r m))) (D' Λ Γ : ℝ),
    P ∈ weightedDegreeLE p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w]) P -
        lowSum p K m P x ![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] ∈
      relIdealOne p K r m k ρ * weightedDegreeLE p (depOne r m) K 1 ((Λ + Γ) * D')

def PointSplit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (O K (depOne r m))),
    WittVector.truncate (m + 1) (coLinearWitt p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          uni p (depOne r m) K Letter.denom) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            uni p (depOne r m) K Letter.numer) +
          formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def RootExpansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (O K (depOne r m))) (P : O K (constDepth 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (coLinearWitt p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    formWitt p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * relPointOne p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (levelWeight p (constDepth 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        uni p (depOne r m) K Letter.numer).coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        uni p (depOne r m) K Letter.numer) + Y * w).coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Γ * p ^ j / p ^ m)) →
    (coLinearWitt p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (pointAB p K r m) P -
        ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          lowSum p K m P
            ![WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                uni p (depOne r m) K Letter.numer,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((coLinearWitt p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                uni p (depOne r m) K Letter.numer) + Y * w]
            ![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] ∈
      relIdealOne p K r m k ρ * weightedDegreeLE p (depOne r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def LowDiv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : O K (constDepth 2 (m + 1))) (y : Letter r) (L U : WittVector p (O K (depOne r m)))
    (E' : Pt p (Fin 2) (O K (depOne r m))) (N : ℕ), P ∈ frameOrd p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : Var (depOne r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : Var (depOne r m)) ∉ (U.coeff j).vars) →
    ∃ R, lowSum p K m P ![L, WittVector.map C θ * L + uni p (depOne r m) K y ^ e * U] E' = barVar p K r m y ^ N * R

def BarRelMem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    bar p (depOne r m) K (map (twist p K m) (ρ j)) ∈ relIdealOne p K r m k ρ

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
