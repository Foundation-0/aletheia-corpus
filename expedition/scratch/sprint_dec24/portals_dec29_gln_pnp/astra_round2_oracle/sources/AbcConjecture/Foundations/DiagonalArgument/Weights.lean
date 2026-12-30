module

public import AbcConjecture.Foundations.DiagonalArgument.RatedStatements

@[expose] public section

open Finset

namespace AbcFoundations.Diagonal
noncomputable section

abbrev ExponentVector := ℕ →₀ ℤ
abbrev WeightRing := AddMonoidAlgebra ℤ ExponentVector

def mono (i : ℕ) (p : SignType × ℤ) : WeightRing := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def xp (e : ExponentVector) : WeightRing := AddMonoidAlgebra.single e 1

def tot (e : ExponentVector) : ℤ := e.sum fun _ a => a
def len (e : ExponentVector) : ℕ := e.sum fun _ a => a.natAbs

def nrm (D : ℕ) (w : WeightRing) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((len e : ℝ) / D)

def VariablesInRange (lo hi : ℕ) (w : WeightRing) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def keptValueOn (P : ExponentVector → Prop) (w : WeightRing) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-tot e) else 0
def ev (w : WeightRing) : ℚ := keptValueOn (fun _ => True) w

def InTruncationWindow (H : ℕ → ℕ) (i : ℕ) (e : ExponentVector) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def kept (H : ℕ → ℕ) (i : ℕ) (w : WeightRing) : ℚ := keptValueOn (InTruncationWindow H i) w

def Cong (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def EvaluatesAtHalf (i : ℕ) (g' g : WeightRing) : Prop :=
  ∀ P : ExponentVector → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, keptValueOn P (L * g') = keptValueOn P (L * g)

def TwoPowDvd (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure UseSizes where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev UseState := Option Bool

open Classical in
structure Tri (D i : ℕ) (p : UseSizes) (I : Prop) (g : UseState → WeightRing) : Prop where
  ep : ∀ s, VariablesInRange i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : TwoPowDvd (-p.b) (ev (g (some false)))
  div : TwoPowDvd p.ζ (ev (g (some true)))
  norm : ∀ s, nrm D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  D_pos : 0 < D

def Frame.Flat (Fr : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ Fr.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → Fr.H j = h
lemma Frame.Flat.sub {Fr : Frame} {i i' h j j' : ℕ} (H : Fr.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    Fr.Flat j j' h := by
  obtain ⟨a, b, c⟩ := H
  refine ⟨by omega, ?_, fun k p q => c k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | l
  exacts [b, (c _ (by omega) (by omega)).le]

def UseSizes.Fits (p : UseSizes) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def FactorsThroughWidthLe {X Y : Type} (n : ℝ) (T : X → Y → WeightRing) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → WeightRing) (B : M → Y → WeightRing), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end AbcFoundations.Diagonal
