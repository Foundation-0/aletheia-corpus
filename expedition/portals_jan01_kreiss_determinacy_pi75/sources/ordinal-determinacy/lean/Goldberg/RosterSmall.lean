import Goldberg.ExamineSound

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

theorem interpreted.small (m : ModelsZF D) (dc : DC D) (n : N ∈ D) (r : R ∈ D)
    (p : interpreted D (roster N) R) (s : roster N ⊆ Cantor D)
    (t : (lengthOf D (roster N) R).IsTransitive) :
    lengthOf D (roster N) R ∈ hereditary D ∧
      graphOn (roster N) (score D (roster N) R) ∈ hereditary D := by
  have a := (roster_fn m).val n
  have i := score_fn m a r
  have h : ImageOf D omegaZ (lengthOf D (roster N) R) := by
    apply image_fn m m.omega_mem (f := fun k => score D (roster N) R (ev N k)) (i.use (by model))
    · intro k b
      exact (p.range _).mpr ⟨_,im_iff.mpr ⟨_,b,rfl⟩,rfl⟩
    intro y b
    obtain ⟨x,u,rfl⟩ := (p.range _).mp b
    obtain ⟨_,w,rfl⟩ := im_iff.mp u
    exact ⟨_,w,rfl⟩
  have b := hc_closed m dc (count_onto m p.target h
    (fun _ j => (hereditary_image m).mpr ⟨_,p.target,t,h,j⟩))
  have j := hc_closed m dc (roster_count m n (fun _ l => real_object m (s l)))
  refine ⟨b,hc_subset m dc (hc_product m dc j b) p.graph ?_⟩
  intro x k
  obtain ⟨_,l,rfl⟩ := mem_graphOn.mp k
  exact pair_mem_prod.mpr ⟨l,(p.range _).mpr ⟨_,l,rfl⟩⟩

theorem account_examine (m : ModelsZF D) (dc : DC D) (n : N ∈ D) (r : R ∈ D)
    (c : NameClosed D (roster N)) (s : roster N ⊆ Cantor D)
    (a : Account D φ (alphabet D) (flagKey D) z N R)
    (b : HasDoublets (roster N)) :
    examine D φ z N R := by
  obtain ⟨e,g,_⟩ := a
  have o := g.first
  rw [g.alphabet_seed] at o
  have w := g.numbers
  rw [g.alphabet_seed] at w
  have p := collapse_of_bottom m ((roster_fn m).val n) r (bottom_of_rank
    (f := score D (roster N) R) (fun _ i _ j => (e _ i _ j).mp))
  obtain ⟨l,q⟩ := interpreted.small m dc n r p s o.trans
  have v := objects_trans m m.omega_mem _ l
  refine ⟨c,w,_,l,_,v (o.display o.top),_,v o.time,_,v o.book,_,q,
    b,(check_origin_iff (test_hc m dc) l).mpr o,⟨?_,?_⟩,?_⟩
  · intro y k
    obtain ⟨_,j,rfl⟩ := (p.range _).mp k
    exact ⟨_,j,ev_graph j⟩
  · intro x i y j
    rw [ev_graph i,ev_graph j]; exact e _ i _ j
  intro x i
  have h := g.alphabet_definition i
  exact ⟨_,h.2.1,ev_graph i,(o.writes_iff m (desk_hc m dc) l i).mpr h⟩
end
end VerificationMaster.Goldberg
