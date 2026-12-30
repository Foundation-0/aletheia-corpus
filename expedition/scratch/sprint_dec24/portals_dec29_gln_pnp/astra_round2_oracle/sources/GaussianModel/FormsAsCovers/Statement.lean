import GaussianModel.AllRanks.Statement
import GaussianModel.LanglandsGroup.PrimeLabels.Defs
import GaussianModel.LanglandsGroup.Models.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Main

namespace FormsAsCovers.Statement
open NumberField Filter GaussianFoundations LanglandsGroupTheory
open FormsOfAllRanks.Statement (Eigenform)
open AutomorphicGLn.Statement (Place ResidueFieldSize Forms RationalCuspForms AllForms AllSatisfyClassicalTheorems)
variable {n : ℕ} {E : Type} [Field E] [NumberField E]

def params (f : Eigenform n E) (v : Place E) : Multiset ℂ := Finset.univ.val.map (f.α v)

def IsCover (f : Eigenform n E) : Prop :=
  ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Equipped L → IsAbsolute N →
    Nonempty (Labels N E) ∧ ∀ Λ : Labels N E, ∃ ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ,
      (∀ᶠ v in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = params f v) ∧
      ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤

def Gaussian : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] (F : Forms k), F.SatisfiesClassicalTheorems →
  ∀ n ≥ 1, ∀ f : Eigenform n k, IsCover f

def Complete (Q : RationalCuspForms) : Prop := ∀ n ≥ 1, ∀ f : Eigenform n ℚ, ∃ π, ∀ᶠ p in cofinite, Q.α π (ResidueFieldSize p) = params f p

variable (E) in
def BaseChange : Prop := ∀ n ≥ 1, ∀ f : Eigenform n ℚ, ∃ l : Multiset (Σ m, Eigenform (m + 1) E),
  ∀ p ∉ f.S, ∀ (v : Place E) (j : ℕ), ResidueFieldSize v = ResidueFieldSize p ^ j → (∀ g ∈ l, v ∉ g.2.S) ∧ l.bind (params ·.2 v) = (params f p).map (· ^ j)

def Rational : Prop := ∀ (Q : RationalCuspForms) (F : AllForms), AllSatisfyClassicalTheorems Q F → Complete Q → BaseChange (CyclotomicField 4 ℚ) →
  ∀ n ≥ 1, ∀ f : Eigenform n ℚ, IsCover f

def HasDistinct (f : Eigenform n E) : Prop := ∃ v ∉ f.S, ResidueFieldSize v % 4 = 1 ∧ (params f v).Nodup

def GaussianDistinct : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] (F : Forms k), F.SatisfiesClassicalTheorems →
  ∀ n ≥ 1, ∀ f : Eigenform n k, HasDistinct f → IsCover f

def RationalDistinct : Prop := ∀ (Q : RationalCuspForms) (F : AllForms), AllSatisfyClassicalTheorems Q F → Complete Q → BaseChange (CyclotomicField 4 ℚ) →
  ∀ n ≥ 1, ∀ f : Eigenform n ℚ, HasDistinct f → IsCover f

end FormsAsCovers.Statement
