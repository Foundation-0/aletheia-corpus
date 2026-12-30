import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Defs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ}

def oneRow {A : Type} (r : A → Witt p) : Matrix Unit A (Witt p) := Matrix.of fun _ => r

def topIdx (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩

def ModularLaw (ξ : CombOver W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (V : NameSampleSpace → ZMod (p ^ n)) (v : A → Witt p)
    (j : Fin n), Unif (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → IsFrame (oneRow v) →
    (ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim v 0)) (Pi.single ((), j) 1) ⊞₂
        ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim 0 1)) (Pi.single ((), topIdx j) 1) =
    ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim ((p : Witt p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), topIdx j) 1) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (oneRow (Sum.elim 0 1)) (Pi.single ((), topIdx j) 1)

def FreshMean (ξ : CombOver W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (N : ℕ) (V : Fin (N + 1) → NameSampleSpace → ZMod (p ^ n))
    (b : Fin n → ℝ≥0), Unif (fun ω α => Sum.elim Z V α ω) →
    nrm (((N + 1 : ℕ) : ℝ≥0)⁻¹ • boxSum (fun s => if h : s < N + 1 then
        ξ (Sum.elim Z V) (oneRow (Pi.single (Sum.inr ⟨s, h⟩) 1)) (fun q => b q.2) else 0) (N + 1)) ^ 2 =
      nrm (ξ (Sum.elim Z V) (oneRow (Pi.single (Sum.inr 0) 1)) (fun q => b q.2)) ^ 2 / (N + 1)

def ModularLawOf : Prop := NearLimit → ForAllRules fun ζ ξ κ => HasTransport ξ → IsFrameRule ζ ξ κ → ModularLaw ξ

def FreshMeanOf : Prop := ForAllRules fun ζ ξ κ => IsFrameRule ζ ξ κ → FreshMean ξ

end AbcNumberFields.DegreeFree.Continued.Frames
