import Goldberg.TicketsLocal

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

def precedes (D x y : Z) :=
  ∃ T i, ticket D x T i ∧ ∀ S j, ticket D y S j → T ∈ S ∨ (T = S ∧ i ∈ j)

def priority (U w o X x y : Z) :=
  ∃ T ∈ U, ∃ i ∈ U, seenTicket U w o X x T i ∧
    ∀ S ∈ U, ∀ j ∈ U, seenTicket U w o X y S j → T ∈ S ∨ (T = S ∧ i ∈ j)

theorem priority_code (w o u x y : α) :
    Expressible (fun U v => priority U (v w) (v o) (v u) (v x) (v y)) := by
  unfold priority
  iterate 2 apply Expressible.bound
  apply Expressible.conj (seenTicket_code _ _ _ _ _ _)
  iterate 2 apply Expressible.univ
  apply Expressible.impl (seenTicket_code _ _ _ _ _ _)
  firstOrder

theorem Window.precedes (d : Window D U) (l : canonicalLevels U omegaZ ∅ (Cantor D))
    (b : x ∈ Cantor D) (c : y ∈ Cantor D)
    (r : priority U omegaZ ∅ (Cantor D) x y) : precedes D x y := by
  obtain ⟨T,a,i,_,e,h⟩ := r
  have p := (d.ticket_iff l b a).mp e
  refine ⟨_,_,p,?_⟩
  intro S j q
  by_cases v : T ∈ S
  · exact .inl v
  have f : S ∈ U := by
    rcases (p.bounds d.model b).2.1.mem_trichotomous (q.bounds d.model c).2.1 with k|k|k
    · exact (v k).elim
    · exact k ▸ a
    exact d.trans _ a k
  exact h _ f _ (d.ticket_member c f q) ((d.ticket_iff l c f).mpr q)

theorem priority_iff (m : ModelsZF D) (b : x ∈ Cantor D) (c : y ∈ Cantor D) :
    priority D omegaZ ∅ (Cantor D) x y ↔ precedes D x y := by
  have l := levels_zf m (m.power _ m.omega_mem)
  have d := window_self m
  refine ⟨d.precedes l b c,?_⟩
  rintro ⟨T,i,e,h⟩
  have a := (e.bounds m b).1
  exact ⟨_,a,_,d.ticket_member b a e,(d.ticket_iff l b a).mpr e,
    fun _ f _ _ q => h _ _ ((d.ticket_iff l c f).mp q)⟩

def leadTest (U w o X r : Z) :=
  canonicalLevels U w o X ∧ ∃ x ∈ X, columnAt 1 U r x ∧
    ∃ y ∈ X, columnAt 2 U r y ∧ priority U w o X x y

theorem lead_code : windowCode leadTest := by
  intro α w o x t
  unfold leadTest
  apply Expressible.conj (canonicalLevels_code _ _ _)
  iterate 2
    apply Expressible.bounded
    apply Expressible.conj (column_code _ _ _)
  exact priority_code _ _ _ _ _

theorem precedes_tree (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    Project D (precedes D) := by
  have m := lr.1.1
  have d := window_self m
  have l := levels_zf m (m.power _ m.omega_mem)
  have r : Positive D (leadTest D omegaZ ∅ (Cantor D)) := by
    apply window_tree w lr ad lead_code
    rintro U _ e _ z _ ⟨k,_,b,g,_,c,h,j⟩
    exact ⟨l,_,b,(d.col 1).mpr ((e.col _).mp g),_,c,(d.col 2).mpr ((e.col _).mp h),
      (priority_iff m b c).mpr (e.precedes k b c j)⟩
  apply Project.iff (Positive.split m r 0)
  intro x b y c
  obtain ⟨_,_,p,q⟩ := links m 0 b c
  unfold leadTest
  simp only [d.col,p,q]
  constructor
  · rintro ⟨_,_,_,rfl,_,_,rfl,v⟩
    exact (priority_iff m b c).mp v
  exact fun h => ⟨l,_,b,rfl,_,c,rfl,(priority_iff m b c).mpr h⟩

end
end VerificationMaster.Goldberg
