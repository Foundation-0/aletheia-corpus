import UniversalDet.Trees

/-!
The two complementary projections are tested relative to specified sets of
plays and witnesses. The second universe can have more of both. No element
of a tree is added when the sets of infinite paths increase.
-/
namespace UniversalDet
open Descriptive
universe u v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {U : Type z}

def Projects (T : tree (X × Z)) (H : Play Z → Prop) (x : Play X) :=
  ∃ w, H w ∧ Branch T x w

theorem projects_pull (f : X → Y) (T : tree (Y × Z)) (H : Play Z → Prop)
    (x : Play X) : Projects (pull f T) H x ↔ Projects T H (f ∘ x) := by
  simp only [Projects, branch_pull]

structure PairTrees (X : Type u) (Z : Type w) (U : Type z) where
  positive : tree (X × Z)
  negative : tree (X × U)

namespace PairTrees
variable (t : PairTrees Y Z U)

def inverse (f : X → Y) : PairTrees X Z U :=
  ⟨pull f t.positive, pull f t.negative⟩

def Covers (L : Play Y → Prop) (H : Play Z → Prop) (K : Play U → Prop) :=
  ∀ x, L x → (Projects t.positive H x ↔ ¬ Projects t.negative K x)

def Represents (L : Play Y → Prop) (H : Play Z → Prop) (K : Play U → Prop)
    (A : Play Y → Prop) :=
  ∀ x, L x → (Projects t.positive H x ↔ A x) ∧ (Projects t.negative K x ↔ ¬ A x)

theorem covers_inverse {L : Play Y → Prop} {L' : Play X → Prop}
    {H : Play Z → Prop} {K : Play U → Prop} (f : X → Y)
    (hf : ∀ x, L' x → L (f ∘ x)) (hc : t.Covers L H K) :
    (t.inverse f).Covers L' H K := by
  intro x hx
  simpa only [inverse, projects_pull] using
    (show Projects (pull f t.positive) H x ↔ ¬ Projects (pull f t.negative) K x by
      rw [projects_pull, projects_pull]
      exact hc _ (hf x hx))

theorem represents_inverse {L : Play Y → Prop} {L' : Play X → Prop}
    {H : Play Z → Prop} {K : Play U → Prop} {A : Play Y → Prop}
    {B : Play X → Prop} (f : X → Y) (hf : ∀ x, L' x → L (f ∘ x))
    (eq : ∀ x, L' x → (B x ↔ A (f ∘ x))) (hr : t.Represents L H K A) :
    (t.inverse f).Represents L' H K B := by
  intro x hx
  simp only [inverse, projects_pull, eq x hx]
  exact hr _ (hf _ hx)

/-- The equality with B is required only in the first scope. The same
two ground trees work simultaneously in every listed further scope. -/
theorem simultaneous_inverse {ι : Type*}
    {L : Play Y → Prop} {L' : Play X → Prop}
    {H : Play Z → Prop} {K : Play U → Prop}
    {A : Play Y → Prop} {B : Play X → Prop}
    (L₁ : ι → Play Y → Prop) (L₂ : ι → Play X → Prop)
    (H₁ : ι → Play Z → Prop) (K₁ : ι → Play U → Prop)
    (f : X → Y) (hf : ∀ x, L' x → L (f ∘ x))
    (hf' : ∀ i x, L₂ i x → L₁ i (f ∘ x))
    (eq : ∀ x, L' x → (B x ↔ A (f ∘ x)))
    (hr : t.Represents L H K A)
    (hc : ∀ i, t.Covers (L₁ i) (H₁ i) (K₁ i)) :
    (t.inverse f).Represents L' H K B ∧
      ∀ i, (t.inverse f).Covers (L₂ i) (H₁ i) (K₁ i) :=
  ⟨t.represents_inverse f hf eq hr, fun i => t.covers_inverse f (hf' i) (hc i)⟩

end PairTrees
end UniversalDet
