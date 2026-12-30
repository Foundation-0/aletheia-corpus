module
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.Defs

@[expose] public section

namespace AbcNumberFields.V.Bounded

open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module

def RootHeightLe : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2

def EvalHeightLe : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → MvPolynomial ι ℚ) (D : ℕ), (∀ j, (a j).totalDegree ≤ D) →
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (r : ι → F),
      logHeight (fun j => aeval r (a j)) ≤ D * logHeight (fun o : Option ι => o.elim 1 r) + c * finrank ℚ F

def LogHeightLeSum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)

def LogHeightOneLe : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def NorthcottOne : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (B : ℝ),
    {y : Fin (n + 1) → F | y 0 = 1 ∧ logHeight y ≤ B}.Finite

def HeightCompare : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (hf : ∀ i, f i ∈ P.away g) (c c' : ℝ), aeval P.x g ≠ 0 ∧ 0 < c ∧
      ∀ (F : Type) [Field F] [NumberField F] (φ : P.away g →ₐ[ℚ] F),
        logHeight (fun i => φ ⟨P.x i, P.x_mem_away g i⟩) ≤
          c * logHeight (fun i => φ ⟨f i, hf i⟩) + c' * finrank ℚ F

end AbcNumberFields.V.Bounded
