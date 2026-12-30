import GaussianModel.Foundations.Categories.TameProducts

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Statement

section
variable {C : Type} [SmallCategory C] [Abelian C] {E F G : C}

def IsShortExact (f : E ⟶ F) (g : F ⟶ G) : Prop := ∃ h, (ShortComplex.mk f g h).ShortExact

def subobjectImage (f : E ⟶ F) (Y : Subobject E) : Subobject F := imageSubobject (Y.arrow ≫ f)

def preimg (f : E ⟶ F) (Y : Subobject F) : Subobject E := (Subobject.pullback f).obj Y

def modulo (Y Y' : Subobject E) : C := subobjectImage (cokernel.π Y'.arrow) Y

end

variable (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] (ξ : ℕ → ℝ)

structure LimitCategory where
  D : Type
  [category : SmallCategory D]
  [abelian : Abelian D]
  [monoidal : MonoidalCategory D]
  [symmetric : SymmetricCategory D]
  [numbers : Numbers D]
  [rules : Statement.Rules D]
  lim : TameSeq C ξ ⥤ D
  [braided : lim.Braided]
  bundle (E) : IsBundle (lim.obj E)
  exact {E F G : TameSeq C ξ} (f : E ⟶ F) (g : F ⟶ G) : (∀ n, IsShortExact (f.hom n) (g.hom n)) → IsShortExact (lim.map f) (lim.map g)
  tendsto_rank {E F : TameSeq C ξ} (f : E ⟶ F) :
    Tendsto (fun n => rank (subobjectImage (f.hom n) ⊤ : C n)) (hyperfilter ℕ) (𝓝 (rank (subobjectImage (lim.map f) ⊤ : D)))
  tendsto_h₀ (E : TameSeq C ξ) (w) : Tendsto (fun n => h₀ (E.obj n) (w * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (h₀ (lim.obj E) w))
  exists_iso {M : D} : IsBundle M → ∃ E, Nonempty (lim.obj E ≅ M)
  exists_epi (M : D) : ∃ (E : _) (p : lim.obj E ⟶ M), Epi p
  recover {F : TameSeq C ξ} {Y : Subobject (lim.obj F)} : IsSubbundle Y →
    ∃ (E G : _) (f : E ⟶ F) (g : F ⟶ G), (∀ n, IsShortExact (f.hom n) (g.hom n)) ∧ subobjectImage (lim.map f) ⊤ = Y

namespace LimitCategory
attribute [instance] category abelian monoidal symmetric numbers rules braided
variable {C ξ} (Λ : LimitCategory C ξ)

def HasSubobjectLimit {F : TameSeq C ξ} (X : ∀ n, Subobject (F.obj n)) (Y : Subobject (Λ.lim.obj F)) : Prop :=
  ∃ (E : _) (f : E ⟶ F), subobjectImage (Λ.lim.map f) ⊤ = Y ∧ Tendsto (fun n => distance (subobjectImage (f.hom n) ⊤) (X n)) (hyperfilter ℕ) (𝓝 0)

def TwistsTo {P : Type} (τ : ∀ n, Twists (C n) P) (τ' : Twists Λ.D P) : Prop := ∀ p, ∀ Δ > 0, ∃ (E : TameSeq C ξ) (f : E ⟶ 𝟙_ _),
  (∀ n, Mono (f.hom n) ∧ subobjectImage (f.hom n) ⊤ = (τ n).O p (Δ * (ξ n).exp)) ∧ subobjectImage (Λ.lim.map f ≫ Functor.OplaxMonoidal.η Λ.lim) ⊤ = τ'.O p Δ

abbrev strict : ConstSeq C ⥤ Λ.D := ObjectProperty.ιOfLE (areConstants_le C ξ) ⋙ Λ.lim

end LimitCategory
end GaussianFoundations.Cat
