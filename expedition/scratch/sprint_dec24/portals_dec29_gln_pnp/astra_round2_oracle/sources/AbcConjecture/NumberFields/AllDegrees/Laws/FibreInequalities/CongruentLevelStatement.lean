import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def TaylorStep : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (s : A.F) (j : ℕ), 2 ≤ k → E.Off (s, 1) →
    E.Gam (j + 1) ≤ (HarderNarasimhan.directSumSub fun i : Fin (j + 1) =>
      (E.fib (s, 1)).step ((E.RR : ℝ) - j - (i : ℕ) * k)).map (HarderNarasimhan.formMat !![1, -s; 0, 1] (j + 1))

def LevelStep : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (ℓ : Nat.Primes) (s u : A.O) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
    E.Off (0, 1) → E.Off ((s : A.F), 1) →
    (A.pl ℓ).T.rel (A.B.bar ℓ ((E.fib (0, 1)).step ((E.RR : ℝ) - j)))
      (A.B.bar ℓ ((E.fib ((s : A.F), 1)).step ((E.RR : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.pl ℓ).T.o) ≤
      A.B.tauAtE ℓ (Contact.ev 0 (j + 1)) (E.Gam (j + 1))

end AbcNumberFields.DegreeFree.Laws.CurveB
