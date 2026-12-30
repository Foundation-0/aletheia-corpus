import GaussianModel.Foundations.Classes.GeneratedClasses
import GaussianModel.Foundations.Sites.PermutationStableClasses
import GaussianModel.Foundations.Slopes.SubquotientSlopes
import GaussianModel.Foundations.Sheaves.Supports
import GaussianModel.Foundations.Sheaves.Slopes.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf
variable {L : Lin} [World L] {I : Type*}

structure Constants (L : Lin) [World L] extends Class L where
  ample : toClass.Ample
  neutral {ι : Type} [Finite ι] {X : L.Sub ι} : toClass X → Neutral X

instance : CoeFun (Constants L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨fun C => @Class.Mem _ C.toClass⟩

def Class.HasSteps (P : Class L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y' Y : L.Sub ι⦄, IsSubbundlePair Y' Y → P Y' → P Y → ∀ a, P (step Y' Y a)

def Class.stepClosure (P : Class L) : Class L := sInf {Q | P ≤ Q ∧ Q.Closed ∧ Q.HasSteps}

namespace Constants
variable (C : Constants L) (A : I → L.Sub Unit)

def expr : Class L := C.adjoin fun p : Equiv.Perm Site × I => perm p.1 (A p.2)

def algebraic : Class L := (C.expr A).closure

def regular : Class L := (C.algebraic A).stepClosure

def sheaves [Core L] : Class (Core.lin L) := images (C.regular A)

def sheavesOff [Moves L] (S : Set Site) : Class (Core.lin L) := C.sheaves A ⊓ Lies Sᶜ

end Constants

def Mat.widen {j k : ℕ} (h : j ≤ k) : Mat (Fin j) (Fin k) := .extend (Fin.castLE h)

structure Sections [Sheaves L] (C : Constants L) (A : I → L.Sub Unit) where
  sites : Set Site
  countable : sites.Countable
  T (k : ℕ) (w : ℝ) : L.Sub (Fin k)
  Γ {ι : Type} [Finite ι] (k : ℕ) (F : L.Sheaf ι) : L.Sub (Fin k × ι)
  const_T (k w) : C (T k w)
  on_T (k w) : On sites (T k w)
  T_mono (k) : Monotone (T k)
  rk_T {k : ℕ} {w : ℝ} : 0 ≤ w → w ≤ k → rk (T k w) = w
  map_T {j k : ℕ} (h : j ≤ k) {w : ℝ} : w ≤ j → (T j w).map (.widen h) = T k w
  const_Γ {ι : Type} [Finite ι] (k) (F : L.Sheaf ι) : C (Γ k F)
  Γ_move {ι : Type} [Finite ι] (k) {g : Equiv.Perm Site} (F : L.Sheaf ι) : (∀ s ∈ sites, g s = s) → Γ k (move g F) = perm g (Γ k F)
  Γ_inf {ι : Type} [Finite ι] (k) {F G : L.Sheaf ι} : C.sheavesOff A sites F → C.sheavesOff A sites G → Γ k (F ⊓ G) = Γ k F ⊓ Γ k G
  Γ_comap {ι κ : Type} [Finite ι] [Finite κ] (k) (f : Mat κ ι) {F : L.Sheaf ι} :
    C.sheavesOff A sites F → Γ k (F.comap f) = (Γ k F).comap (f.right (Fin k))
  Γ_const {ι : Type} [Finite ι] (k) {X : L.Sub ι} : C X → On sitesᶜ X → Γ k (sheaf X) = X.right (Fin k)
  comap_widen {ι : Type} [Finite ι] {j k : ℕ} (h : j ≤ k) (F : L.Sheaf ι) : (Γ k F).comap ((Mat.widen h).left ι) = Γ j F
  rk_inf_T {ι : Type} [Finite ι] {k : ℕ} {w : ℝ} {F : L.Sheaf ι} :
    C.sheavesOff A sites F → 0 ≤ w → w ≤ k → rk (Γ k F ⊓ (T k w).left ι) = H0 ⊥ F w
  generation {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w w' : ℝ} {F : L.Sheaf ι} :
    C.sheavesOff A sites F → 0 ≤ w → w ≤ w' → w' ≤ k →
    (w' - w) * rk ((sat F).map f) - H1 ⊥ F w ≤ exc ((Γ k F ⊓ (T k w').left ι).map (f.right (Fin k))) ((T k w).left κ)

abbrev Sections.Dom [Sheaves L] {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) : Class (Core.lin L) := C.sheavesOff A σ.sites

end GaussianFoundations
