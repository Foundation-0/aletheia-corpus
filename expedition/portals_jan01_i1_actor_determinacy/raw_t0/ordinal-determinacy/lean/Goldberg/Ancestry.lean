import Goldberg.GenerateNames

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

def AllNames (M : Z) (R : Z → Prop) (y : Z) :=
  ∀ n : ℕ, ∀ x, depthAt n y x → Named M R x

theorem AllNames.here (h : AllNames M R₀ y) : Named M R₀ y := h 0 y rfl

theorem AllNames.make (h : Named M R₀ y) (l : ∀ x ∈ y, AllNames M R₀ x) :
    AllNames M R₀ y := by
  rintro (_|n) x e
  · exact (show x = y from e).symm ▸ h
  obtain ⟨_,i,t⟩ := e
  exact l _ i _ _ t

theorem AllNames.inside (h : ∀ x ∈ X, Named M R₀ x) (r : X.IsTransitive)
    (a : y ∈ X) : AllNames M R₀ y :=
  fun _ _ j => h _ (depth_in j r a)

theorem AllNames.two (r : M.IsTransitive) (a : AllNames M R₀ x) (b : AllNames M R₀ y)
    (u : ({x,y} : Z) ∈ M) : AllNames M R₀ ({x,y} : Z) := by
  apply AllNames.make (named_two r a.here b.here u)
  intro t j
  exact (mem_pair.mp j).elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)

theorem AllNames.ordered (r : M.IsTransitive) (a : AllNames M R₀ x) (b : AllNames M R₀ y)
    (u : pair x y ∈ M) : AllNames M R₀ (pair x y) := by
  have l : ({x} : Z) ∈ M := r _ u (mem_pair.mpr (.inl rfl))
  have q : AllNames M R₀ ({x} : Z) := by
    simpa using a.two r a (show ({x,x} : Z) ∈ M by simpa)
  exact q.two r (a.two r b (r _ u (mem_pair.mpr (.inr rfl)))) u

def anchors (X z T I H a : Z) := a ∈ X ∨ a = X ∨ a = z ∨ a = T ∨ a = I ∨ a = H

def augmented (X z T I H a : Z) := anchors X z T I H a ∨ a.IsOrdinal

theorem Origin.ordinal_name (o : Origin φ M X z T I H) (a : i ∈ I) :
    Named M (augmented X z T I H) i :=
  Support.Names.atom (o.display a) (.inr (o.ord.mem a))

theorem Origin.stage_name (o : Origin φ M X z T I H) (a : i ∈ I) :
    Named M (augmented X z T I H) (ev H i) :=
  named_level o.toLedger a (Support.Names.atom o.book
    (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))) (o.ordinal_name a)

end
end VerificationMaster.Goldberg
