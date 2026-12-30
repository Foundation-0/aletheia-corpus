import AbcConjecture.NumberFields.Effective.Representatives.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Spread
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep

variable {A : Arith} {d : Degree A} {n : ℕ}

def FixesNamesIn (I : Finset Name) (g : GG) : Prop := ∃ K : Finset Name, Disjoint I K ∧ Renaming g.1 K

def Sym (S : Lev d n) (I : Finset Name) (y : A.M.F) (e m : ℝ) : Prop :=
  S.Most m fun P => ∃ (Γ : Type) (E : NameSampleSpace → Γ) (w : (A.res P).M.F), Indep E (JetTheory.CoordinateRestriction₂ I) ∧
    (∀ h : GG, variableMap₂ h E = E → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def Shaped (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → IVar) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.Most m fun P => ∀ E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n), HatAt ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : GG, (∀ α, variableMap₂ h (E α) = E α) → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def Free (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset Name) (F : σ → IVar) (g : GG) (p m : ℝ) : Prop :=
  S.Most m fun P => ∃ E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n), HatAt ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => variableMap₂ g⁻¹ (E α) ω) (JetTheory.CoordinateRestriction₂ I)

structure Slope (S : Lev d n) (I : Finset Name) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.Low y → S.Low z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : GG) (y : A.M.F), FixesNamesIn I g → S.Low y → Φ y - a' * nrm y.ctr ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.Low y → Φ y ≤ a * nrm y.ctr

end AbcNumberFields.E.Spread
