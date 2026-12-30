import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.Stability
import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
import AbcConjecture.Foundations.JetTheory.LevelInduction

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

structure Numbers (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  seven : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  ent : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  fano : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {j : ℕ}

def pre (c : ℝ≥0) (x : UniformVariablePoint W j) : UniformVariablePoint W (j + 1) := fun L => c • FZ W (dig p 0 ∘ L) ⊞₂ x (hiD p j ∘ L)
def upper {D : Digits W} {η l : ℝ} (L : Levels D η l) : ℕ → ∀ j, UniformVariablePoint W j
  | i + 1, j + 1 => fOf (upper L i j)
  | _, j => L.G j
structure CutDatum (l θ R : ℝ≥0) (t : ℝ) (x : UniformVariablePoint W (j + 1)) (x' : UniformVariablePoint W j) (q : UniformVariablePoint W (j + 1)) : Prop where
  isNormalPoint₂ : IsNormalPoint x ∧ IsNormalPoint x' ∧ IsNormalPoint q
  le : ShiftLe x (FZ W) ∧ ShiftLe x' (FZ W) ∧ ShiftLe q fun E => R • FZ W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : NameSampleSpace → Δ) (c : Fin 3 → W.M.F), Unif (pair A₁ A₂) → Indep (pair A₁ A₂) Z → (∀ v, Fix Z (c v)) →
    dist (cutFiberAtSix θ fun v => (l • x (ln A₁ A₂ (n3 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (ln A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ cutFiberAtSix θ c) ^ 2 ≤ 20 * l * t * nrm (pr0 (cutFiberAtSix θ c))
def cutPt (θ : ℝ≥0) (y : UniformVariablePoint W (j + 1)) (y' : UniformVariablePoint W j) (E E₂ : NameSampleSpace → ZMod (p ^ (j + 1))) : W.M.F :=
  cutFiberAtSix θ fun v => y (ln E E₂ ((n3 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def IsCutRead (θ : ℝ≥0) (y : UniformVariablePoint W (j + 1)) (y' : UniformVariablePoint W j) (y₄ : UniformVariablePoint W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, Unif (pair E E₂) → y₄ E = prZ E (cutPt θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : NameSampleSpace → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure Source (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  unif : Unif (x ∘ Z)
  fix : Fix Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def meetAt (l : ℝ≥0) (V : NameSampleSpace → ℤ) : W.M.F := prZ V (a ⊞₂ l • FZ W (sh (x ∘ Z) V))
def IsMeetRead (l : ℝ≥0) (Y : UniformVariablePoint W j) : Prop := Eqv Y ∧ ∀ E, Unif E → Indep E Z → Y E = meetAt Z x a l (iv E)
def Shifts {Γ : Type} (J : ℝ) (T : NameSampleSpace → Γ) (S : Γ → ℤ) (g : Ren) : Prop :=
  variableMap₂ g T = T ∧ pr (fun ω => variableMap₂ g (x ∘ Z) ω ≠ sh (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def Per (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : NameSampleSpace → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, Shifts Z x J T S g ∧ dist (g • a) a ≤ d
def IsNearlyBelow (q : UniformVariablePoint W j) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : NameSampleSpace → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  Unif (rs (p ^ j) (S ∘ T)) → ∃ g, Shifts Z x J T S g ∧ dist (g • a ⊞₂ q (rs _ (S ∘ T))) (a ⊞₂ q (rs _ (S ∘ T))) ≤ d
def Lo (r : UniformVariablePoint W j) (d : ℝ) : Prop := LeShift d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def ladder {D : Digits W} {η l : ℝ} (L : Levels D η l) (n : ℕ) (E : NameSampleSpace → Fin n → ZMod (p ^ n)) : W.M.F :=
  finsetBoxSum Finset.univ fun i : Fin n => loNNReal η l • (L.G (n - i)).up n fun ω => E ω i
structure Chain (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  ends : ∀ i : Fin n, (box i).lX = idx i ∧ (box i).lY = idx (i + 1)
abbrev Chain.X {n q} (c : Chain n q) (i : ℕ) : NameSampleSpace → ZMod (q i) := coord (q i) (c.idx i)
abbrev Chain.name {n q} (c : Chain n q) (i : ℕ) : Name := nm (q i) (c.idx i)
def Above {D : Digits W} {η l : ℝ} (L : Levels D η l) {n q} (c : Chain n q) (I : Finset Name) (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : NameSampleSpace → Fin n → ZMod (p ^ n), Unif E → Indep E (CoordinateRestriction₂ I) →
    dist (ladder L n (fun ω i => E ω i + rs _ (iv (c.X i)) ω) ⊞₂ u) (ladder L n E ⊞₂ u) ≤ δ

end AbcNumberFields.E.LiftsP
