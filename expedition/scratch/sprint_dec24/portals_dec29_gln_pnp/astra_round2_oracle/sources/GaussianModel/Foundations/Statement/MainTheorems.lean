import GaussianModel.Foundations.Statement.Sections
import GaussianModel.Foundations.CategoriesAndStructures.Defs
import GaussianModel.Foundations.Defs.GeneralCode

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement
variable {Z : Flow}

structure Family (Z : Flow) where
  C : Type
  [category : SmallCategory C]
  [abelian : Abelian C]
  [monoidal : MonoidalCategory C]
  [symmetric : SymmetricCategory C]
  [numbers : Numbers C]
  [rules : Statement.Rules C]
  W : C
  constant : IsConstant W
  A : Z → Subobject W

namespace Family
attribute [instance] category abelian monoidal symmetric numbers rules
variable (F : Family Z)

structure IsAnyCode (π : AnyPrimes Z) (τ : Twists F.C π.P) : Prop where
  rank_one : rank F.W = 1
  subbundle (z) : IsSubbundle (F.A z)
  rank_eq (z) : rank (F.A z : F.C) = rank (F.A 1 : F.C)
  continuous : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (F.A z) (F.A z') < ε
  height_le : ∃ c, ∀ z, Statement.height (F.A z) ≤ c * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z, τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (F.A (z * π.cls p)) (F.A z) ≤ ε
  le_height : ∃ c > 0, ∀ z X, IsSubbundle X → distance X (F.A z) < c → c * Z.exp z ≤ Statement.height X

abbrev copies : ConstSeq fun _ => F.C := ⟨fun _ => F.W, fun _ => F.constant, _, .of_forall fun _ => le_rfl⟩

structure RescaledLimit where
  ξ : ℕ → ℝ
  Λ : LimitCategory (fun _ => F.C) ξ
  constant : IsConstant (Λ.strict.obj F.copies)
  A : Z → Subobject (Λ.strict.obj F.copies)
  subbundle (z) : IsSubbundle (A z)
  to_A (z) : Λ.HasSubobjectLimit (fun n => F.A (z * Z.real (ξ n))) (A z)

abbrev RescaledLimit.family {F : Family Z} (G : F.RescaledLimit) : Family Z := { C := G.Λ.D, W := _, constant := G.constant, A := G.A }

end Family

def LimitsExist : Prop := ∀ (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)]
  [∀ n, SymmetricCategory (C n)] [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] (ξ : ℕ → ℝ), Nonempty (LimitCategory C ξ)

def LimitsAreCodes : Prop := ∀ (Z : Flow) (F : Family Z) (G : F.RescaledLimit),
  (∀ π τ, F.IsAnyCode π τ → ∃ τ', G.Λ.TwistsTo (fun _ => τ) τ' ∧ G.family.IsAnyCode π τ') ∧
    ∀ π τ, IsCode π τ F.A → ∃ τ', G.Λ.TwistsTo (fun _ => τ) τ' ∧ IsCode π τ' G.A ∧
      (IsLipschitz π τ F.A → IsLipschitz π τ' G.A) ∧ (IsFaithful F.A → IsFaithful G.A)

def CodeHasRescaledLimitWithSections : Prop := ∀ (Z : Flow) (π : AnyPrimes Z) (F : Family Z) (τ : Twists F.C π.P), F.IsAnyCode π τ →
  ∃ (G : F.RescaledLimit) (H : G.family.RescaledLimit), Nonempty (SectionSpaces H.Λ.strict H.A)

def TheoremB : Prop := ∀ (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (F : Family Z) (τ : Twists F.C π.P),
  Z.Lie → π.Independent → IsCode π τ F.A → IsLipschitz π τ F.A → IsFaithful F.A →
    ∃ (G : F.RescaledLimit) (H : G.family.RescaledLimit) (σ : SectionSpaces H.Λ.strict H.A) (κ : Kernels H.Λ.strict H.A σ.T),
      (∀ V ∈ 𝓝 (1 : Z), ∃ ψ, κ.IsBump ψ ∧ tsupport ψ ⊆ V) ∧ ∀ ψ, κ.IsBump ψ → π.Weil ψ

end GaussianFoundations.Cat
