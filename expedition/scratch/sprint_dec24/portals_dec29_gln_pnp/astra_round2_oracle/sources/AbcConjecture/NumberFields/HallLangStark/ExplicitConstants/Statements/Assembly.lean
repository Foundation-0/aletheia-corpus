module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.Statements.BraidInequality
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.Statements.Sizes
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height

def LangStarkDiscWithOf : Prop :=
  ∀ E C : ℕ → ℕ → ℕ, BraidAffineWith E C → SymmetricNorm → QuarticField → TameDiscriminantWith →
    FivePointSizesWith 50400 → PathHeightWith 9 → LangStarkDiscWith (discExceptionalWeight E) (discConst C)

def LangStarkOfDiscWith : Prop :=
  ∀ E C : ℕ → ℕ, LangStarkDiscWith E C →
    HallLangStarkWith (fun m => E (2 * m + 1)) (fun m => 923521 * C (2 * m + 1) ^ 2)

def LangStarkDiscOfWith : Prop := ∀ E C : ℕ → ℕ, LangStarkDiscWith E C → LangStarkDisc

def HallLangStarkOfWith : Prop := ∀ E C : ℕ → ℕ, HallLangStarkWith E C → HallLangStark

def LangStarkComputable : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) →
      Computable (langStarkExceptionalWeight E) ∧ Computable (langStarkConst C) ∧
        Computable (hallLangStarkExceptionalWeight E) ∧ Computable (hallLangStarkConst C)

end AbcNumberFields.LangStark.HallLangStarkExplicit
