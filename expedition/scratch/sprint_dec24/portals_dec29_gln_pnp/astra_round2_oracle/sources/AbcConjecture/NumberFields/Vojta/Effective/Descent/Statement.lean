module
public import AbcConjecture.NumberFields.Vojta.Effective.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Descent
open AbcVojtaHyperbolicity NumberField MvPolynomial Module

def Cut : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), EtaleAt T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    EtaleAt (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def Level (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : State σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.Size g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent ρ x v → S.IsEtaleAtPoint c (x ∘ .inl) → Violates g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ ∃ (S' : State σ) (c' : S'.γ → F), S'.Size (G g) ∧ S'.IsEtaleAtPoint c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def NextStateOfCut : Prop := Cut → NextStateOf
def LevelOf : Prop := ∀ G G', Jump 1 G G' → NextState G → StepWith G → Level G'
def NoViolatorOf : Prop := ∀ G G', Jump 1 G G' → Level G → NoViolator G'

theorem descentPart_of (laws : BoundLaws) (level : LevelOf) (final : NoViolatorOf) : DescentPart :=
  fun G _ h next step => final _ _ ((laws G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end AbcNumberFields.V.EffectiveHeightInequalities.Descent
