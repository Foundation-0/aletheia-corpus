import Goldberg.LocalDocument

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

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}


theorem Window.names (d : Window D U) (o : Origin φ M (Cantor D) z T I H)
    (a : M ∈ U) (b : x ∈ Cantor D) :
    localName U omegaZ ∅ M (Cantor D) z T I H x y ↔
      y = ev (assignment D M (Cantor D) z T I H) x := by
  have v : InModel U (frame (Cantor D) z T I H x) :=
    fun j => d.trans _ a (o.frame_in b j)
  have g : indexAt D x ∈ Cantor D := SuslinSelect.col_mem d.model 1 b
  have r := o.assignment_value d.model (d.old a) b
  unfold localName
  simp only [column_iff d.model d.graphs d.omega,d.doc]
  constructor
  · rintro ⟨_,_,rfl,_,i,k,e⟩
    rw [(d.lists_iff i v).mp k] at e
    exact ((d.document_iff d.model a (o.frame_in b)).mp e).identical r
  rintro rfl
  exact ⟨_,g,rfl,_,d.listed v,(d.lists_iff (d.listed v) v).mpr rfl,
    (d.document_iff d.model a (o.frame_in b)).mpr r⟩

variable {Q₀ : Z → Z → Z → Z → Z → Prop}

def within (Q : Z → Z → Z → Z → Z → Prop) (U X z : Z) :=
  ∃ w ∈ U, Seed.Omega w ∧ ∃ o ∈ w, Join.Numeral 0 o ∧ prepared U w ∧ Q U w o X z

def windowCode (Q : Z → Z → Z → Z → Z → Prop) :=
  ∀ {α : Type} (w o x z : α), Expressible (fun U v => Q U (v w) (v o) (v x) (v z))

theorem windowCode.binary (e : windowCode Q₀) : binaryExpress (within Q₀) := by
  unfold binaryExpress within
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bounded
  apply Expressible.conj (Join.numeral_code _ _)
  exact (prepared_code _).conj (e _ _ _ _)

theorem within_iff (m : ModelsZF D) (t : U.IsTransitive) (s : U ⊆ D) :
    within Q₀ U X z ↔ Window D U ∧ Q₀ U omegaZ ∅ X z := by
  unfold within
  have h : natZ 0 = ∅ := by simp [natZ]
  simp only [Seed.omega_iff,Join.numeral_iff,h]
  constructor
  · rintro ⟨_,i,rfl,_,_,rfl,r,q⟩
    exact ⟨⟨m,t,s,i,r⟩,q⟩
  rintro ⟨d,q⟩
  exact ⟨_,d.omega,rfl,_,h ▸ natZ_in_omega 0,rfl,d.ready,q⟩

theorem window_tree (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (e : windowCode Q₀)
    (r : ∀ U ∈ D, Window D U → Cantor D ∈ U → ∀ z ∈ Cantor D,
      Q₀ U omegaZ ∅ (Cantor D) z → Q₀ D omegaZ ∅ (Cantor D) z) :
    Positive D (Q₀ D omegaZ ∅ (Cantor D)) := by
  have m := lr.1.1
  have h (z) : within Q₀ D (Cantor D) z ↔ Q₀ D omegaZ ∅ (Cantor D) z :=
    (within_iff m m.trans (fun _ a => a)).trans (and_iff_right (window_self m))
  refine (rising_tree w lr ad e.binary ?_).iff (fun z _ => h z)
  intro U u t i z b q
  obtain ⟨d,c⟩ := (within_iff m t (m.trans _ u)).mp q
  exact (h z).mpr (r _ u d i _ b c)

end
end VerificationMaster.Goldberg
