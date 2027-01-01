import Goldberg.AllTraces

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

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

def hasTraces (w o X S G T : Z) :=
  o ∈ T ∧ (∀ q ∈ S, ∃ A ∈ T, recordsSet w X G q A) ∧
    ∀ A ∈ T, A = o ∨ ∃ q ∈ S, recordsSet w X G q A

theorem hasTraces_code (w o x s g t : α) :
    Expressible (fun _ v => hasTraces (v w) (v o) (v x) (v s) (v g) (v t)) := by
  unfold hasTraces recordsSet
  firstOrder

theorem hasTraces_iff (m : ModelsZF D) (dc : DC D) (p : RealCover D E G) :
    hasTraces omegaZ ∅ (Cantor D) (sequences D (Cantor D)) G T ↔ T = CountableIn D E := by
  constructor
  · rintro ⟨z,b,t⟩
    ext A
    constructor
    · intro k
      rcases t A k with e|⟨_,l,j⟩
      · exact e.symm ▸ empty_small m
      rw [(records_iff p.2.1 (mem_sep.mp l).2).mp j]
      exact record_small m p l
    intro k
    by_cases n : A.Nonempty
    · obtain ⟨_,l,r⟩ := record_list m dc p k n
      obtain ⟨_,i,h⟩ := b _ l
      have s := records_iff (A := A) p.2.1 (mem_sep.mp l).2
      rw [s.mp r,← (records_iff p.2.1 (mem_sep.mp l).2).mp h]
      exact i
    rwa [(eq_empty A).mpr (fun _ j => n ⟨_,j⟩)]
  rintro rfl
  refine ⟨empty_small m,fun _ l => ⟨_,record_small m p l,
    (records_iff p.2.1 (mem_sep.mp l).2).mpr rfl⟩,?_⟩
  intro A k
  by_cases n : A.Nonempty
  · exact .inr (record_list m dc p k n)
  exact .inl ((eq_empty A).mpr (fun _ j => n ⟨_,j⟩))

def hasData (U w o X I E S T : Z) :=
  hasStreams U w o X S ∧ ∃ P ∈ U, ∃ G ∈ U, directs U w o X I P E G ∧ hasTraces w o X S G T

theorem hasData_code (w o x i e s t : α) :
    Expressible (fun U v => hasData U (v w) (v o) (v x) (v i) (v e) (v s) (v t)) := by
  unfold hasData
  apply Expressible.conj (hasStreams_code _ _ _ _)
  iterate 2 apply Expressible.bound
  exact (directs_code _ _ _ _ _ _ _).conj (hasTraces_code _ _ _ _ _ _)

theorem hasData_zf (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (a : I ∈ D) (o : I.IsOrdinal) (p : RealCover D I P) :
    hasData D omegaZ ∅ (Cantor D) I (powers D I)
      (sequences D (Cantor D)) (TA.traces D I) := by
  have t : RealCover D (powers D I) (cutMap D I P) := decoder_onto m ad a o p
  exact ⟨all_streams m,_,p.1,_,t.1,decoder_directs m ad a o p,
    (hasTraces_iff m dc t).mpr rfl⟩

theorem Window.data (d : Window D U) (dc : DC D) (ad : AD D)
    (o : I.IsOrdinal) (e : E ∈ U) (s : S ∈ U) (h : hasData U omegaZ ∅ (Cantor D) I E S T) :
    E = powers D I ∧ S = sequences D (Cantor D) ∧ T = TA.traces D I := by
  obtain ⟨r,_,p,G,g,q,t⟩ := h
  obtain rfl := d.power ad o p g e q
  obtain rfl := d.streams_eq s r
  have k := d.reading o p g q
  have v : RealCover D (powers D I) G :=
    ⟨d.old g,q.2.2.1,fun _ a => im_iff.mpr (k.complete ad a)⟩
  exact ⟨rfl,rfl,(hasTraces_iff d.model dc v).mp t⟩

end
end VerificationMaster.Goldberg
