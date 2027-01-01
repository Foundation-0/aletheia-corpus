import Goldberg.RecordSet

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}

abbrev TruthKey := (n : ℕ) → Form (Fin n) → (Fin n → Z) → Z

def CheckTable (key : TruthKey) (I R M : Z) (h : Z → Z) :=
  ∀ n : ℕ, ∀ u : Fin n → Z, InModel I u → ∀ ψ : Form (Fin n),
    let w := key n ψ u
    left w ∈ I ∧ right w ∈ I ∧
    (Holds M ψ (h ∘ u) ↔ pair (left w) (right w) ∈ R)

def Account (D : Z) (φ : Form (Fin 2)) (dd : Dictionary) (key : TruthKey) (z N R : Z) :=
  let I := roster N
  let h := score D I R
  let M := lengthOf D I R
  (∀ x ∈ I, ∀ y ∈ I, pair x y ∈ R ↔ h y ∈ h x) ∧
    Reading φ z dd M I h ∧ CheckTable key I R M h

variable {key : TruthKey}

theorem recorded_account (d : Bound D L)
    (h : MovesOn D L (trial D (Account D φ dd key) f g) B)
    (x : p ∈ recordSet D B u f g) :
    (∀ r ∈ region p, ∀ s ∈ region p, pair r s ∈ claims p ↔ location D p s ∈ location D p r) ∧
    Reading φ u dd (spaceOf D p) (region p) (location D p) ∧
    CheckTable key (region p) (claims p) (spaceOf D p) (location D p) := by
  obtain ⟨_,i,rfl⟩ := im_iff.mp x
  simp only [location,spaceOf,recorded,entry_region,entry_claims]
  exact (current_entry d h i).2.1

theorem records_sound (d : Bound D L) (v : Fn D f) (w : Fn D g)
    (h : MovesOn D L (trial D (Account D φ dd key) f g) B)
    (i : a ∈ strand D B u) :
    CollectionOf φ u dd D (recordSet D B u f g) := by
  have r := records_grow d v w h i
  have m := d.zf
  refine ⟨m,r.old,⟨?_,?_⟩,fun _ x => (recorded_account d h x).2.1⟩
  · intro y x
    have l := m.trans _ r.old x
    have j : region y ∈ D := (show Fn D region by unfold region left; model).val l
    have k : claims y ∈ D := (show Fn D claims by unfold claims left right; model).val l
    exact ⟨interpret m j k (r.forms _ x).2.2,(recorded_account d h x).1⟩
  intro p x q y e n a b c ψ
  obtain ⟨j,k,t⟩ := (recorded_account d h x).2.2 _ a b ψ
  obtain ⟨l,r',t'⟩ := (recorded_account d h y).2.2 _ a c ψ
  exact t.trans ((e _ j l _ k r').trans t'.symm)

end
end VerificationMaster.Goldberg
