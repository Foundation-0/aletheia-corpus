module
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
variable {A : Arith} (d : Degree A) (n C₀ : ℕ)
def _root_.AbcNumberFields.Lifts.SmallLifts (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) (V : NameSampleSpace → ℤ), Fit s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.sz n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ IsLift 𝒮 (s.er a) (s.er a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def _root_.AbcNumberFields.Lifts.Two (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ 𝒮 : Fam A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ Most (s.er a) fun p => ∃ yo, Sh (𝒮 p).T j (s.er a * s.lam) yo ∧
    Per (𝒮 p).T s j (s.er a * s.lam) (s.sz n C₀ (ex n j)) yo ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (yo (coord (s.sz n C₀ (ex n j + 1)) l))) ≤ s.er a * s.lam
def _root_.AbcNumberFields.Lifts.Three (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ 𝒮 : Fam A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ Most (s.er a) fun p => ∃ yh, Mid (𝒮 p).T j (s.er a * s.lam) yh ∧
    ∀ E, Hat s E (iv (coord (s.sz n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (yh E)) ≤ s.er a * s.lam
def _root_.AbcNumberFields.Lifts.Four (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ 𝒮 : Fam A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    IsLift 𝒮 (s.er a) (s.er a * s.lam) y (fun p => (𝒮 p).T.q j) (iv (coord (s.sz n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def _root_.AbcNumberFields.Lifts.SizedLifts (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) (z : ℝ), 10 * s.Del n C₀ ≤ z →
  z ≤ C₁ * s.J → AtSize d 𝒮 (fun p => (𝒮 p).T.G j) z (s.er a) (s.slope * j * z + s.lam ^ c)
end AbcFoundations.JetTheory
