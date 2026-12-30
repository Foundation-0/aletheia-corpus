import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.WittDigitsStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ}

def singleRow {A : Type} (r : A → Witt p) : Matrix Unit A (Witt p) := Matrix.of fun _ => r

def leafSum {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → Kb p) : A → Witt p :=
  ∑ l, Pi.single (k l) ((p : Witt p) ^ c l * WittVector.teichmuller p (t l))

def freshTerm (ξ : CombOver W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A] [DecidableEq L]
    [DecidableEq N] (Z : A → NameSampleSpace → ZMod (p ^ n)) (V : N × L → NameSampleSpace → ZMod (p ^ n)) (k : L → A) (c : L → ℕ)
    (t : L → Kb p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (singleRow (Sum.elim 0 fun q => if q.1 = i then 1 else 0)) (Pi.single ((), j) 1) ⊞₂
    JetTheory.finsetBoxSum Finset.univ fun l => ξ (Sum.elim Z V)
      (singleRow (Sum.elim (Pi.single (k l) ((p : Witt p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def FreshMeanBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ),
    IsFrameRule ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (N L : ℕ)
      (V : Fin (N + 1) × Fin L → NameSampleSpace → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → Kb p) (j : Fin n),
      Unif (fun ω α => Sum.elim Z V α ω) → IsFrame (singleRow (leafSum k c t)) →
      dist (ξ Z (singleRow (leafSum k c t)) (Pi.single ((), j) 1))
          (JetTheory.finsetBoxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • freshTerm ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

def AgreeOfLeaves : Prop := WittDigits → FreshMeanBound → IntegerRowsAgree →
  ForAllDense fun S U lam m => OrdersAgree S U lam m IsLeaf → OrdersAgree S U lam m fun _ => True

end AbcNumberFields.DegreeFree.Continued
