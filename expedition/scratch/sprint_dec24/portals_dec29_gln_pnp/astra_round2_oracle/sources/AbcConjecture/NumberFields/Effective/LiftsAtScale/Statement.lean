module
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Lift
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} (d : Degree A) (n C₀ : ℕ)
def _root_.AbcNumberFields.LiftsT.SmallLifts (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (V : NameSampleSpace → ℤ), Fit s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.sz n C₀ (ex n j)) →
  ∃ y, IsRat d y ((AbcNumberFields.LiftsT.tt s) + 1) (s.lam ^ c) ∧ AbcNumberFields.LiftsT.IsLift 𝒮 ((AbcNumberFields.LiftsT.er s) a) ((AbcNumberFields.LiftsT.er s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
structure _root_.AbcNumberFields.LiftsT.Seed {s : Sc} (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) {j : ℕ} (B : BoxAtLevel s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G ((AbcNumberFields.LiftsT.tt s) + 1) D
  lift : AbcNumberFields.LiftsT.IsLift 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (iv B.Y)
  off : ∃ I, LivesOn I G ∧ nm (s.sz n C₀ (ex n j + 1)) B.lX ∉ I
structure _root_.AbcNumberFields.LiftsT.State {s : Sc} (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) {j : ℕ} (B : BoxAtLevel s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  nearK : dist y (prZ B.X y) ≤ s.ti 2
  shadow : Most ε fun p => ∃ yo, Sh (𝒮 p).T j (ε * s.lam) yo ∧ InRange (yo B.X) R ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (yo B.X)) ≤ ε * s.lam
def _root_.AbcNumberFields.LiftsT.Moves {s : Sc} {j : ℕ} (B : BoxAtLevel s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  Most ς fun p : PrimeWindow₂ C₀ s.J => dist (B.g p.1 • (A.reduceFiltration p.1 y ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • A.reduceFiltration p.1 G))
    (A.reduceFiltration p.1 y ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • A.reduceFiltration p.1 G) ≤ e
variable (n C₀)
def _root_.AbcNumberFields.LiftsT.Two (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ 𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ Most ((AbcNumberFields.LiftsT.er s) a) fun p => ∃ yo, Sh (𝒮 p).T j ((AbcNumberFields.LiftsT.er s) a * s.lam) yo ∧
    Per (𝒮 p).T s j ((AbcNumberFields.LiftsT.er s) a * s.lam) (s.sz n C₀ (ex n j)) yo ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (yo (coord (s.sz n C₀ (ex n j + 1)) l))) ≤ (AbcNumberFields.LiftsT.er s) a * s.lam
def _root_.AbcNumberFields.LiftsT.Three (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ 𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ Most ((AbcNumberFields.LiftsT.er s) a) fun p => ∃ yh, Mid (𝒮 p).T j ((AbcNumberFields.LiftsT.er s) a * s.lam) yh ∧
    ∀ E, Hat s E (iv (coord (s.sz n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (yh E)) ≤ (AbcNumberFields.LiftsT.er s) a * s.lam
def _root_.AbcNumberFields.LiftsT.Four (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ 𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    AbcNumberFields.LiftsT.IsLift 𝒮 ((AbcNumberFields.LiftsT.er s) a) ((AbcNumberFields.LiftsT.er s) a * s.lam) y (fun p => (𝒮 p).T.q j) (iv (coord (s.sz n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def _root_.AbcNumberFields.LiftsT.AtSize {s : Sc} (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (x : ∀ p : PrimeWindow₂ C₀ s.J, (NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, HasSize s.J z L → ∃ y, IsRat d y ((AbcNumberFields.LiftsT.tt s) + 1) D ∧ AbcNumberFields.LiftsT.IsLift 𝒮 ε ε y x L
def _root_.AbcNumberFields.LiftsT.slope (s : Sc) : ℝ := (1 + 3 / √(AbcNumberFields.LiftsT.tt s)) * lo (AbcNumberFields.LiftsT.eta s) s.lam * wd (AbcNumberFields.LiftsT.eta s)
variable (n C₀)
def _root_.AbcNumberFields.LiftsT.SizedLifts (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (z : ℝ), 10 * s.Del n C₀ ≤ z →
  z ≤ C₁ * s.J → AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G j) z ((AbcNumberFields.LiftsT.er s) a) ((AbcNumberFields.LiftsT.slope s) * j * z + s.lam ^ c)
end AbcFoundations.JetTheory
