import Goldberg.PriorityOrder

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

def ticketRank (D : Z) := graphOn (Cantor D) (score D (Cantor D) (ticketEdges D))

theorem rank_lower (o : Order D (Cantor D) (ticketEdges D)) (b : x ∈ Cantor D)
    (a : ticket D x T i) (h : ∀ j ∈ i, ∃ y ∈ Cantor D, ticket D y T j) :
    i ⊆ score D (Cantor D) (ticketEdges D) x := by
  induction i using ZFSet.mem_wf.induction generalizing x with
  | h i ih =>
    have q := a.bounds o.model b
    have s := (next_ordinal q.2.1).mem q.2.2
    intro j l
    obtain ⟨y,c,t⟩ := h _ l
    have v := ih _ l c t (fun _ k => h _ (s.mem_trans k l))
    have r := o.lower b c ((ticketEdge_iff o.model b c).mpr ((t.earlier a).mpr (.inr ⟨rfl,l⟩)))
    have u := o.ordinal.mem (o.value b)
    rcases ((s.mem l).subset_iff_eq_or_mem (u.mem r)).mp v with e|e
    · exact e.symm ▸ r
    exact u.mem_trans e r

theorem rank_length (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K) :
    firstSup D K ⊆ lengthOf D (Cantor D) (ticketEdges D) := by
  have o := ticket_order m dc ad t
  intro i a
  obtain ⟨T,l,p⟩ := all_tickets m dc ad t a
  obtain ⟨x,b,h⟩ := p _ l
  have q := next_ordinal (h.bounds m b).2.1
  have u := rank_lower o b h (fun _ k => p _ (q.mem_trans k l))
  rcases ((q.mem l).subset_iff_eq_or_mem (o.ordinal.mem (o.value b))).mp u with e|e
  · exact e.symm ▸ o.value b
  exact o.ordinal.mem_trans e (o.value b)

theorem rank_projects (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    StrictSuslin D (ticketRank D) := by
  have m := lr.1.1
  have o := ticket_order m (Sample.dependent w lr) ad t
  apply Project.iff (precedes_tree w lr ad)
  intro x b y c
  rw [ticketRank,ev_graph b,ev_graph c,o.exact_lt c b,ticketEdge_iff m c b]

theorem first_presentation (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    CommonBase.Presentation D (firstSup D K) := by
  have m := lr.1.1
  have dc := Sample.dependent w lr
  have o := ticket_order m dc ad t
  refine ⟨ticketRank D,graph_mem m o.domain (score_fn m o.domain o.edges),_,o.ordinal,
    graph_fn (fun _ b => o.value b),?_,rank_projects w lr ad t⟩
  intro i a
  obtain ⟨x,b,rfl⟩ := im_iff.mp (rank_length m dc ad t a)
  exact im_iff.mpr ⟨_,b,ev_graph b⟩

end
end VerificationMaster.Goldberg
