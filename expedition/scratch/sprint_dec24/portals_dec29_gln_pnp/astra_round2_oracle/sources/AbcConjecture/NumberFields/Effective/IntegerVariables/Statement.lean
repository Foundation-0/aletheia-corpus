import AbcConjecture.NumberFields.Effective.IntegerVariables.Defs
import AbcConjecture.Foundations.JetTheory.Lifts.Variables

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E
open AbcFoundations AbcFoundations.Heights

def ConfigurationRestrict : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → IVar) (z : σ → ℝ) (π : ℝ),
  IsConfiguration₂ Z z π → ∀ e : τ ↪ σ, IsConfiguration₂ (Z ∘ e) (z ∘ e) π

def ConfigurationSized : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IVar) (z : σ → ℝ) (π : ℝ),
  IsConfiguration₂ Z z π → ∀ α, Sized (Z α) (z α) π

def ConfigurationRename : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IVar) (z : σ → ℝ) (π : ℝ),
  IsConfiguration₂ Z z π → ∀ g : GG, IsConfiguration₂ (mvF g Z) z π

def ConfigurationOfOffProbability : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IVar) (z : σ → ℝ) (π π' : ℝ),
  IsConfiguration₂ Z z π → (∀ α, Loc (Z' α)) → Off Z Z' π' → IsConfiguration₂ Z' z (π + π')

def OffMap : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → IVar) (π : ℝ), Off Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, Off (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def SizedTailProbability : Prop := ∀ (X : IVar) (x π : ℝ), Sized X x π → pr (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def ConfigurationAdd : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (π : ℝ), IsConfiguration₂ Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    IsConfiguration₂ (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def FreshExists : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset Name) (w : τ → ℝ),
  ∃ (V : τ → IVar) (I' : Finset Name), Disjoint I I' ∧ Fresh V w I'

def FreshConfiguration : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → IVar) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → IVar) (w N : τ → ℝ) (I I' : Finset Name),
  Fresh V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set Name)) → (∀ α, DependsOn (Z α) (I : Set Name)) →
  IsConfiguration₂ Z z π → (∀ β, 0 ≤ N β) → pr (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  IsConfiguration₂ (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def FreshLawEq : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ → IVar) (V V' : τ → IVar) (w : τ → ℝ)
  (I I' K K' : Finset Name),
  Fresh V w I' → Fresh V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set Name)) →
  (∀ α, DependsOn (Z' α) (K : Set Name)) → law Z = law Z' → law (Sum.elim Z V) = law (Sum.elim Z' V')

def MatchOn : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IVar) (I : Finset Name) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set Name)) → (∀ α, DependsOn (Z' α) (I : Set Name)) → tv (law Z) (law Z') ≤ π →
  ∃ g : GG, Renaming g.1 I ∧ Off (mvF g Z) Z' π

def MatchLaw : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IVar) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → tv (law Z) (law Z') ≤ π → ∃ g : GG, Off (mvF g Z) Z' π

def SizedExistsMv : Prop := ∀ (X : IVar) (x π : ℝ), Sized X x π → 0 ≤ x →
  ∃ g : GG, pr (fun ω => variableMap₂ g (JetTheory.sized x 0) ω ≠ X ω) ≤ π

def ConfigurationResidues : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IVar) (z : σ → ℝ) (π : ℝ), IsConfiguration₂ Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → Res Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def ExistsHat : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IVar) (π : ℝ),
  (∀ α, Loc (Z α)) → Res Z (fun _ => q) π → ∃ E, HatAt q Z E π

def ExistsHatOn : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IVar) (I K : Finset Name) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set Name)) → Res Z (fun _ => q) π →
  ∃ (E : σ → NameSampleSpace → ZMod q) (I' : Finset Name), Disjoint K I' ∧ (∀ α, DependsOn (E α) ((I : Set Name) ∪ I')) ∧ HatAt q Z E π

def HatOff : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → IVar) (E : σ → NameSampleSpace → ZMod q)
  (p π : ℝ), HatAt q Z E p → Off Z Z' π → HatAt q Z' E (p + π)

def HatMv : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IVar) (E : σ → NameSampleSpace → ZMod q) (p : ℝ),
  HatAt q Z E p → (∀ α, Loc (Z α)) → ∀ g : GG, HatAt q (mvF g Z) (fun α => variableMap₂ g (E α)) p

def HatHom : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → IVar) (E : σ → NameSampleSpace → ZMod q) (p : ℝ) (Y : τ → IVar) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  HatAt q Z E p → Function.Surjective Φ → (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  HatAt q Y (fun β ω => Φ (fun α => E α ω) β) p

def HatShear : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IVar) (E : σ → NameSampleSpace → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), HatAt q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  HatAt q (variableShear Z α γ β χ) (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def HatInverseShear : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IVar) (E' : σ → NameSampleSpace → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → HatAt q (variableShear Z α γ β χ) E' p →
  ∃ E, HatAt q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def HatHLe : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IVar) (E E' : σ → NameSampleSpace → ZMod q)
  (p p' : ℝ), HatAt q Z E p → HatAt q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  JetTheory.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def OffSymm : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IVar) (π : ℝ), Off Z Z' π → Off Z' Z π

def OffTrans : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → IVar) (π π' : ℝ), Off Z Z' π → Off Z' Z'' π' → Off Z Z'' (π + π')

def HatMono : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IVar) (E : σ → NameSampleSpace → ZMod q) (p p' : ℝ),
  HatAt q Z E p → p ≤ p' → HatAt q Z E p'

def HatComp : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → IVar) (E : σ → NameSampleSpace → ZMod q) (p : ℝ), HatAt q Z E p → ∀ e : τ ↪ σ, HatAt q (Z ∘ e) (E ∘ e) p

def OffMv : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IVar) (π : ℝ) (g : GG),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → Off Z Z' π → Off (mvF g Z) (mvF g Z') π

def MvComp : Prop := ∀ {σ : Type} (g g' : GG) (Z : σ → IVar), mvF (g * g') Z = mvF g (mvF g' Z)

def ConfigurationMono : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IVar) (z : σ → ℝ) (π π' : ℝ), IsConfiguration₂ Z z π → π ≤ π' → IsConfiguration₂ Z z π'

def ConfigurationShear : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (π : ℝ), IsConfiguration₂ Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, IsConfiguration₂ (variableShear Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def ConfigurationExistsRenaming : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IVar) (z : σ → ℝ) (π π' : ℝ),
  IsConfiguration₂ Z z π → IsConfiguration₂ Z' z π' → ∃ g : GG, Off (mvF g Z) Z' (π + π')

def VarTop : Prop :=
  ConfigurationRestrict ∧ ConfigurationSized ∧ ConfigurationRename ∧ ConfigurationOfOffProbability ∧ OffMap ∧ SizedTailProbability ∧ ConfigurationAdd ∧ FreshExists ∧ FreshConfiguration ∧ OffMv ∧ MvComp ∧
  MatchOn ∧ MatchLaw ∧ SizedExistsMv ∧ ConfigurationResidues ∧ ExistsHat ∧ ExistsHatOn ∧ HatOff ∧ HatMv ∧ HatHom ∧ HatShear ∧
  HatInverseShear ∧ HatHLe ∧ OffSymm ∧ OffTrans ∧ HatMono ∧ HatComp ∧ ConfigurationMono ∧ ConfigurationShear ∧ ConfigurationExistsRenaming

end AbcNumberFields.E
