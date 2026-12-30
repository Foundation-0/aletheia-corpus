module

public import AbcConjecture.Foundations.JetTheory.Lifts.Tower
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations
public import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

namespace Sc
def sz (s : Sc) (n C₀ k : ℕ) : ℕ := s.base n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.sz n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem two_le_sz (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.sz n C₀ k := Nat.le_add_left _ _
def lN (s : Sc) : ℝ≥0 := s.lam.toNNReal
def rho (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def th (s : Sc) (c : ℕ) : ℝ≥0 := (s.ti c).toNNReal
def nS (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def succNode (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.X6 {q q' : ℕ} (B : Box q q') : NameSampleSpace → ZMod q := variableMap₂ (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {lam η : ℝ} (T : Tower W n lam η)
variable {q : ℕ} [NeZero q]

structure Sh (j : ℕ) (δ : ℝ) (yo : (NameSampleSpace → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  dn : ∀ X, Unif X → LeShift δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : LeUpToDist δ yo fun X => hiN η lam • FZ W X
def Per (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (NameSampleSpace → ZMod q) → W.M.F) : Prop :=
  ∀ (X : NameSampleSpace → ZMod q) (Y : NameSampleSpace → ZMod q') (E : NameSampleSpace → ZMod (p ^ n)), Unif (pair X Y) → Hat s E (iv Y) →
    dist (yo (sh X fun ω => p * iv Y ω) ⊞₂ hiN η lam • T.G j E) (yo X ⊞₂ hiN η lam • T.G j E) ≤ δ
structure ShiftPeriodic (j : ℕ) (δ m : ℝ) (yo : (NameSampleSpace → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : NameSampleSpace → ZMod q) (V : NameSampleSpace → ℤ), Unif X → Indep X V → (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (sh X V)) (yo X) ≤ δ
  two : ∀ (X : NameSampleSpace → ZMod q) (E : NameSampleSpace → ZMod (p ^ n)), Unif (pair X E) →
    dist (yo (sh X fun ω => -(p * iv E ω)) ⊞₂ hiN η lam • T.G j E) (yo X ⊞₂ hiN η lam • T.G j E) ≤ δ
structure Mid (j : ℕ) (δ : ℝ) (yh : (NameSampleSpace → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : LeUpToDist δ yh fun E => lam.toNNReal • FZ W E
  low : LeUpToDist δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : LeUpToDist δ yh fun E => lam.toNNReal • T.f j E
def cQ {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  cut W θ (hZ p (fun v => (n3 v : ℤ)) (fun v => B.g (n3 v) • z) 6)

variable {T}
theorem Sh.mono {j δ δ'} {yo : (NameSampleSpace → ZMod q) → W.M.F} (h : Sh T j δ yo) (hδ : δ ≤ δ') : Sh T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hi => (h.dn X hX E hE hi).trans hδ, fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem Per.mono {s j δ δ' q'} [NeZero q'] {yo : (NameSampleSpace → ZMod q) → W.M.F} (h : Per T s j δ q' yo) (hδ : δ ≤ δ') :
    Per T s j δ' q' yo := fun X Y E h₁ h₂ => (h X Y E h₁ h₂).trans hδ
theorem ShiftPeriodic.mono {j δ δ' m} {yo : (NameSampleSpace → ZMod q) → W.M.F} (h : ShiftPeriodic T j δ m yo) (hδ : δ ≤ δ') :
    ShiftPeriodic T j δ' m yo :=
  ⟨fun X V h₁ h₂ h₃ => (h.one X V h₁ h₂ h₃).trans hδ, fun X E h₁ => (h.two X E h₁).trans hδ⟩
theorem Mid.mono {j δ δ'} {yh : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} (h : Mid T j δ yh) (hδ : δ ≤ δ') : Mid T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩

end AbcFoundations.JetTheory
