module
public import Mathlib

@[expose] public section

noncomputable section
namespace AbcNumberFields.RothSubspaceTheorem.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infinitePlaceSupNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finitePlaceSupNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeMulHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infinitePlaceSupNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finitePlaceSupNorm v x

def absLogProjectiveHeight (x : Fin n → K) : ℝ := Real.log (relativeMulHeight x) / (Module.finrank ℚ K : ℝ)

def hForm (l : Fin n → K) : ℝ := absLogProjectiveHeight (Fin.cons 1 l : Fin (n + 1) → K)

def hList {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, hForm (L r)

def primeNormProduct (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def formsComplexity {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + hList L + Real.log |(discr K : ℝ)| + Real.log (primeNormProduct T)

def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infinitePlaceSupNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finitePlaceSupNorm v x

def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

def SubspaceBoundNumberField (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T fI fF x ≤ relativeMulHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * formsComplexity L T < absLogProjectiveHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ absLogProjectiveHeight y ≤ A * formsComplexity L T

def SubspaceTheoremNumberField : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceBoundNumberField n R d t A

def SubspaceTheoremNumberFieldWith (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → SubspaceBoundNumberField n R d t (A n R d t)

def EffectiveSubspaceTheoremNumberField : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ SubspaceTheoremNumberFieldWith fun n R d t => A (n, R, d, t)

def SubspaceBoundHyperplaneHeight (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T fI fF x ≤ relativeMulHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * formsComplexity L T < absLogProjectiveHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ absLogProjectiveHeight y ≤ B * (1 + hList L)

def SubspaceTheoremHyperplaneHeight : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceBoundHyperplaneHeight n R d t A (B n)

def SubspaceTheoremHyperplaneHeightWith (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → SubspaceBoundHyperplaneHeight n R d t (A n R d t) (B n)

def EffectiveSubspaceHyperplaneHeight : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    SubspaceTheoremHyperplaneHeightWith (fun n R d t => A (n, R, d, t)) B

def intSupNorm (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def formsComplexityRat {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + hList L + Real.log |(discr F : ℝ)|

def SubspaceBoundRat (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ intSupNorm x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * formsComplexityRat L < Real.log (intSupNorm x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (intSupNorm y) ≤ A * formsComplexityRat L

def SubspaceTheoremRat : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceBoundRat n R d t A

def SubspaceTheoremRatWith (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → SubspaceBoundRat n R d t (A n R d t)

def EffectiveSubspaceTheoremRat : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ SubspaceTheoremRatWith fun n R d t => A (n, R, d, t)

end AbcNumberFields.RothSubspaceTheorem.Subspace
