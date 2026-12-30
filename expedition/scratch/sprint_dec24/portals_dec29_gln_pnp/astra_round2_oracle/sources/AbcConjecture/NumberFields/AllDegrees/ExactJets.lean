import AbcConjecture.Foundations.WittJets.LevelOperators.Main
import AbcConjecture.Foundations.WittJets.LevelOperators.UnipotentOperators
import AbcConjecture.Foundations.WittJets.ExactJets.Lifts
import AbcConjecture.NumberFields.AllDegrees.Calculus

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights HCone
open AbcFoundations.WittJets (Normal Blocks Near ofUnit)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def CombOver (W : JetTheory.ResData p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → NameSampleSpace → ZMod (p ^ n)) → Matrix σ A (Witt p) → (σ × Fin n → ℝ≥0) → W.M.F

def IsFrame {A σ : Type} (w : Matrix σ A (Witt p)) : Prop :=
  LinearIndependent (JetTheory.Kb p) fun α l => (w α l).coeff 0

def shearRows {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : Witt p) (w : Matrix σ A (Witt p)) :
    Matrix σ A (Witt p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def planeWeight {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def residuePoint (s : Witt p) : OnePoint (JetTheory.Kb p) := (s.coeff 0 : JetTheory.Kb p)

variable {W : JetTheory.ResData p} {n : ℕ}

structure IsFrameRule (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a, Unif (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → NameSampleSpace → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (Witt p)) a, Unif (fun ω α => Z α ω) →
    Unif (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → Witt p)) a
  frameRuleEquivariant : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a
    (g : GG), Unif (fun ω α => Z α ω) → IsFrame w → g • ξ Z w a = ξ (fun α => variableMap₂ g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a b,
    Unif (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p))
    (t : ℝ≥0) a, Unif (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → NameSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (Witt p)) a b, Unif (fun ω α => Z α ω) → IsFrame w →
    ip (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Heights.gram σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → NameSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (Witt p)) (i : τ ↪ σ) a, Unif (fun ω α => Z α ω) → IsFrame w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a,
    Unif (fun ω α => Z α ω) → IsFrame w → Normal (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a
    (u : σ → Witt p), Unif (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  shear : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → NameSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (Witt p)) a (α γ : σ) (i : ℕ) (χ : Witt p), α ≠ γ → Unif (fun ω α => Z α ω) → IsFrame w →
    (∀ m, lev (fun j => a (α, j)) (m + i) ≤ lev (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : Witt p) ^ i * χ) • w γ)) a = ξ Z w a

def ModulusLaw (ξ : CombOver W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a,
    Unif (fun ω α => Z α ω) → Unif (fun ω α => Z' α ω) → IsFrame w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(JetTheory.H fun ω => Z α ω - Z' α ω)

def CurveLaw (ξ : CombOver W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : Witt p), Unif (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, Interlace (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : Witt p))) →
    ∑ v, nrm (ξ Z w a) * (nrm (ξ Z w a) - dist (u v) (ξ Z (shearRows top bot (N v : Witt p) w) a)) -
        ∑ β, (mass n κ (fun j => a (top β, j)) - mass n κ fun j => a (bot β, j)) ≤
      ip (hS p (fun v => ptK (N v : ZMod p)) u (residuePoint s)) (ξ Z (shearRows top bot s w) a)

def FibreLaw (ξ : CombOver W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix Bool A (Witt p)) (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : Witt p), Unif (fun ω α => Z α ω) → IsFrame w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : Witt p))) → c 0 = 1 → c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (hS p (fun v => ptK (N v : ZMod p))
        (fun v => c v • ξ Z (shearRows (fun _ : Unit => false) (fun _ => true) (N v : Witt p) w) (planeWeight j))
        (residuePoint s))
      ((∑ v, c v) • ξ Z (shearRows (fun _ : Unit => false) (fun _ => true) s w) (planeWeight j)) ≤ √(2 * κ)

def HasTransport (ξ : CombOver W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (L : ∀ i, Matrix (τ i) σ (Witt p)) (a : ∀ i, τ i × Fin n → ℝ≥0),
    Unif (fun ω α => Z α ω) → IsFrame w → (∀ i, IsFrame (L i)) →
    ∃ E : σ → NameSampleSpace → ZMod (p ^ n), Unif (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toPP.Hom W.M.toPP) (hΦ : FiniteLengthSystem.PreservesLength Φ) (hΨ : FiniteLengthSystem.PreservesLength Ψ),
        (∀ y, WittJets.homFiltration hΦ (WittJets.homFiltration hΨ y) = y) ∧
        ∀ i, Near (WittJets.homFiltration hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

def lineRow {σ : Type} [DecidableEq σ] (β : σ) (z : Witt p) : Matrix Unit (σ × Bool) (Witt p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0

def HasWittAction (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n) (E : σ × Bool → NameSampleSpace → ZMod (p ^ n)),
    Unif (fun ω α => E α ω) → ∃ b : Blocks ζ κ j E, ∀ β (z : Witt p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : Witt p,
      (WittVector.frobenius)^[D + j β] x = z →
        Near (ofUnit (WittJets.mkU (n := j β + 1) (fun y => ((b.X β).plane y).map (b.lg β)) D x) •
            (((b.X β).plane 0).map (b.lg β)).up)
          (ξ E (lineRow β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)

structure Continued (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : WittJets.Exact ζ κ
  jets : IsFrameRule ζ ξ κ
  mod : ModulusLaw ξ l
  curve : CurveLaw ξ κ
  fibre : FibreLaw ξ κ
  transport : HasTransport ξ
  action : HasWittAction ζ ξ κ

def HasContinued {η : ℝ} {Λ : Finset ℝ} (𝒥 : JetTheory.Jets W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, JetTheory.win η l ⊆ WittJets.WindowInterval p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, JetTheory.hi η l ≤ lam) →
    ∃ (ζ : Comb W n) (ξ : CombOver W n), IsZeta ζ (WittJets.windowFirstMoment η Λ) (WittJets.kapX₁ η Λ) lam ∧
      Continued ζ ξ (WittJets.windowFirstMoment η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        Unif (fun ω α => E α ω) →
        dist (ζ E a) (tile 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * JetTheory.wd η))

end AbcNumberFields.DegreeFree
