import Goldberg.NamedHull

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

theorem named_from_two {P : Z → Z → Z → Prop} (r : M.IsTransitive)
    (p : Expressible (fun _ (v : Fin 3 → Z) => P (v 0) (v 1) (v 2)))
    (a : Named M R₀ x) (b : Named M R₀ y) (u : z ∈ M)
    (k : ∀ t ∈ M, P x y t ↔ t = z) : Named M R₀ z := by
  have g : Predicate M R₀ (fun v : Option (Option Unit) → Z =>
      P (v none) (v (some none)) (v (some (some ())))) :=
    named_lift (named_base r p) ![none,some none,some (some ())]
  exact Support.Names.unique (Support.Names.fix (Support.Names.fix g a) b) u k

theorem named_pair (r : M.IsTransitive) (a : Named M R₀ x) (b : Named M R₀ y)
    (u : pair x y ∈ M) : Named M R₀ (pair x y) :=
  named_from_two (P := fun x y t => t = pair x y) r (Expressible.ordered 0 1 2)
    a b u (fun _ _ => Iff.rfl)

theorem named_two (r : M.IsTransitive) (a : Named M R₀ x) (b : Named M R₀ y)
    (u : ({x,y} : Z) ∈ M) : Named M R₀ ({x,y} : Z) := by
  let P := fun x y t : Z => x ∈ t ∧ y ∈ t ∧ ∀ z ∈ t, z = x ∨ z = y
  apply named_from_two (P := P) r (by unfold P; firstOrder) a b u
  intro t _
  constructor
  · intro h
    ext z
    rw [mem_pair]
    exact ⟨h.2.2 _,fun k => k.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2.1)⟩
  rintro rfl
  exact ⟨mem_pair.mpr (.inl rfl),mem_pair.mpr (.inr rfl),fun _ => mem_pair.mp⟩

theorem named_subset (r : M.IsTransitive) (x : Named M R₀ X)
    (b : B ∈ M) (a : Construct.Definable X ∅ B)
    (s : ∀ y ∈ X, Named M R₀ y) : Named M R₀ B := by
  obtain ⟨n,ψ,v,h,u⟩ := defined_iff.mp a
  have k : Predicate M R₀ (fun w : Option Unit → Z => definedBy (w none) (w (some ())) ψ v) := by
    apply named_pins (P := fun w v => definedBy (w none) (w (some ())) ψ v) _
      (fun i => s _ (h i))
    intro β i j
    exact named_base r (by_code ψ (i none) (i (some ())) j)
  exact Support.Names.unique (Support.Names.fix k x) b
    (fun _ _ => ⟨fun p => defined_unique p u,fun e => e.symm ▸ u⟩)

theorem named_level (l : Ledger M X I H) (i : x ∈ I) (h : Named M R₀ H)
    (a : Named M R₀ x) : Named M R₀ (ev H x) :=
  named_from_two (P := fun x H t => pair x t ∈ H) l.trans (Expressible.link 0 2 1)
    a h (l.old i) (fun _ _ => ⟨fun p => l.unique p (l.lines _ i),fun e => e.symm ▸ l.lines _ i⟩)

end
end VerificationMaster.Goldberg
