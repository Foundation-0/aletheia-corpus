import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ}

def AddLaw (ξ : CombOver W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a b,
    Unif (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def SmulLaw (ξ : CombOver W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p))
    (t : ℝ≥0) a, Unif (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a

def GramLaw (ξ : CombOver W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → NameSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (Witt p)) a b, Unif (fun ω α => Z α ω) → IsFrame w →
    ip (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Heights.gram σ n κ x y * b y

def SubLaw (ξ : CombOver W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → NameSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (Witt p)) (i : τ ↪ σ) a, Unif (fun ω α => Z α ω) → IsFrame w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def NormalLaw (ξ : CombOver W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a,
    Unif (fun ω α => Z α ω) → IsFrame w → Normal (ξ Z w a)

def UnitLaw (ξ : CombOver W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a
    (u : σ → Witt p), Unif (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def ShearLaw (ξ : CombOver W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → NameSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (Witt p)) a (α γ : σ) (i : ℕ) (χ : Witt p), α ≠ γ → Unif (fun ω α => Z α ω) → IsFrame w →
    (∀ m, lev (fun j => a (α, j)) (m + i) ≤ lev (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : Witt p) ^ i * χ) • w γ)) a = ξ Z w a

def OneRowModulus (ξ : CombOver W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → NameSampleSpace → ZMod (p ^ n)) (v : Matrix Unit A (Witt p)) (j : Fin n),
    Unif (fun ω α => Z α ω) → Unif (fun ω α => Z' α ω) → IsFrame v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(JetTheory.H fun ω => Z α ω - Z' α ω)

def leafRow {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : JetTheory.Kb p) :
    Matrix Unit (A ⊕ B) (Witt p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : Witt p) ^ c * WittVector.teichmuller p t else 0

def Moves (ξ : CombOver W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (Witt p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → NameSampleSpace → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (Witt p)) (a : ∀ i, τ i × Fin n → ℝ≥0), Unif (fun ω α => Z α ω) → (∀ i, IsFrame (L i)) →
    ∃ E : B → NameSampleSpace → ZMod (p ^ n), Unif (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toPP.Hom W.M.toPP) (hΦ : FiniteLengthSystem.PreservesLength Φ) (hΨ : FiniteLengthSystem.PreservesLength Ψ),
        (∀ y, homFiltration hΦ (homFiltration hΨ y) = y) ∧ ∀ i, Near (homFiltration hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end AbcNumberFields.DegreeFree.Continued.Frames
