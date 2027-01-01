import Goldberg.UniqueText

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

abbrev Text := Form (Option (Fin 6))

def indexOf (ψ : Text) := natZ (serial ψ (lastIndex 6) 7)

theorem indexOf_injective : Function.Injective indexOf := by
  intro ψ θ e
  exact serial_injective _ _ (lastIndex 6) (option_injection Fin.val Fin.val_injective
    (fun i => i.isLt)) (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt i.isLt)
    (natZ_inj.mp e)

def indexAt (D x : Z) := col D (natZ 1) x

def fallback : Text := .eq none (some 0)

def wording (D x : Z) : Text :=
  if h : ∃ ψ, indexAt D x = indexOf ψ then Classical.choose h else fallback

theorem wording_at (e : indexAt D x = indexOf p₆) : wording D x = p₆ := by
  have h := Exists.intro p₆ e (p := fun ψ => indexAt D x = indexOf ψ)
  rw [wording,dite_eq_left h]
  exact indexOf_injective ((Classical.choose_spec h).symm.trans e)

def stitch (D x y : Z) := link D (natZ 0) x y
def markedName (D : Z) (ψ : Text) (y : Z) := stitch D (indexOf ψ) y

theorem marked_index (m : ModelsZF D) (b : y ∈ Cantor D) (ψ : Text) :
    indexAt D (markedName D ψ y) = indexOf ψ :=
  (links m 0 (tag_real m _) b).2.2.1

theorem wording_marked (m : ModelsZF D) (b : y ∈ Cantor D) (ψ : Text) :
    wording D (markedName D ψ y) = ψ :=
  wording_at (marked_index m b ψ)

theorem marked_in (h : NameClosed D I) (ψ : Text) (b : y ∈ I) : markedName D ψ y ∈ I :=
  h.2 _ (h.1 (natZ_in_omega _)) _ b

theorem cantor_names (m : ModelsZF D) : NameClosed D (Cantor D) := by
  refine ⟨?_,fun _ i _ j => (links m 0 i j).1⟩
  intro i k
  obtain ⟨n,rfl⟩ := omegaZ_cases k
  exact tag_real m n

def pointText (i : Fin 6) : Text := .eq none (some i)

def signet (D : Z) (i : Fin 6) := markedName D (pointText i) (natZ 0)

def alphabet (D : Z) : Dictionary :=
  ⟨signet D 0,signet D 2,signet D 3,signet D 4,id,fun x => guaranteed (wording D x)⟩

theorem signet_in (h : NameClosed D I) (i : Fin 6) : signet D i ∈ I :=
  marked_in h _ (h.1 (natZ_in_omega 0))

theorem signet_names (m : ModelsZF D) (v : InModel M v₆) (i : Fin 6) :
    NamesOne M ((alphabet D).naming (signet D i)) v₆ (v₆ i) := by
  change NamesOne M (guaranteed (wording D (markedName D (pointText i) (natZ 0)))) _ _
  rw [wording_marked m (tag_real m _)]
  exact NamesOne.guaranteed ⟨v,v i,fun _ _ => Iff.rfl⟩
end
end VerificationMaster.Goldberg
