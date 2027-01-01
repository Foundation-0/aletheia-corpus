import Goldberg.Realization

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def occurs (I R p : Z) :=
  region p ⊆ I ∧ ∀ x ∈ region p, ∀ y ∈ region p, pair x y ∈ R ↔ pair x y ∈ claims p

def location (D p : Z) : Z → Z := score D (region p) (claims p)
def spaceOf (D p : Z) := lengthOf D (region p) (claims p)

def Accurate (D p : Z) := interpreted D (region p) (claims p) ∧
  ∀ x ∈ region p, ∀ y ∈ region p, pair x y ∈ claims p ↔ location D p y ∈ location D p x

structure Diagrams (D A : Z) : Prop where
  sound : ∀ p ∈ A, Accurate D p
  compat : ∀ p ∈ A, ∀ q ∈ A, Compatible p q →
    ∀ n : ℕ, ∀ f : Fin n → Z, InModel (region p) f → InModel (region q) f →
      ∀ φ : Form (Fin n),
        Holds (spaceOf D p) φ (location D p ∘ f) ↔ Holds (spaceOf D q) φ (location D q ∘ f)

theorem occurs.compat (s : occurs I R p) (t : occurs I R q) :
    Compatible p q := fun _ a b _ c d => (s.2 _ a _ c).symm.trans (t.2 _ b _ d)

theorem Accurate.on (h : Accurate D p) (e : x ∈ region p) : location D p x ∈ spaceOf D p :=
  (h.1.range _).mpr ⟨_,e,rfl⟩

theorem Assembled.contains (u : Assembled D J K A I R) {α : Type} [Fintype α]
    {f : α → Z} (b : InModel I f) : ∃ p ∈ A, InModel (region p) f ∧ occurs I R p := by
  let e := Fintype.equivFin α
  obtain ⟨_,h,v,g⟩ := u.2.2.2.2.2 _ (f ∘ e.symm) (fun _ => b _)
  refine ⟨_,h,?_,g⟩
  intro i
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using v (e i)

theorem Diagrams.equal (d : Diagrams D A) (a : p ∈ A) (b : q ∈ A)
    (s : occurs I R p) (t : occurs I R q)
    (h : x ∈ region p) (k : x ∈ region q) (l : y ∈ region p) (u : y ∈ region q) :
    location D p x = location D p y ↔ location D q x = location D q y :=
  d.compat _ a _ b (s.compat t) 2 ![x,y] (by intro i; fin_cases i; exact h; exact l)
    (by intro i; fin_cases i; exact k; exact u) (.eq 0 1)

end
end VerificationMaster.Goldberg
