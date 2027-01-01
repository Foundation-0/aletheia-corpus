import Goldberg.MoveTime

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

def playsFor (r : Seat) (U w o F q : Z) :=
  IsFunc w w q ∧ ∀ j ∈ w, (∃ i ∈ w, atRound r U w o i j) →
    ∃ p ∈ U, IsFunc j w p ∧ (∀ z ∈ p, z ∈ q) ∧
      ∃ y ∈ w, pair j y ∈ q ∧ pair p y ∈ F

theorem playsFor_code (r : Seat) (w o f q : α) :
    Expressible (fun U v => playsFor r U (v w) (v o) (v f) (v q)) := by
  unfold playsFor
  apply Expressible.conj (Expressible.mapping _ _ _)
  apply Expressible.boundedAll
  apply Expressible.impl
  · apply Expressible.bounded
    exact atRound_code _ _ _ _ _
  firstOrder

theorem restricted_position (a : IsFunc omegaZ omegaZ q) (h : j ∈ omegaZ) :
    IsFunc j omegaZ (graphOn j (ev q)) ∧ graphOn j (ev q) ⊆ q := by
  have s := (show omegaZ.IsOrdinal from isOrdinal_toZFSet _).subset_of_mem h
  refine ⟨graph_fn (fun _ b => value a (s b)),?_⟩
  intro _ b
  obtain ⟨_,k,rfl⟩ := mem_graphOn.mp b
  exact Boundary.entry a (s k)

theorem restricted_exact (a : IsFunc omegaZ omegaZ q)
    (e : IsFunc j omegaZ p) (h : p ⊆ q) : p = graphOn j (ev q) := by
  ext z
  constructor
  · intro b
    obtain ⟨_,i,_,_,rfl⟩ := mem_prod.mp (e.1 b)
    exact pair_graphOn.mpr ⟨i,(ev_eq (isFunc_iff.mp a).2.1 (h b)).symm⟩
  intro b
  obtain ⟨_,i,rfl⟩ := mem_graphOn.mp b
  rw [ev_eq (isFunc_iff.mp a).2.1 (h (Boundary.entry e i))]
  exact Boundary.entry e i

theorem Window.plays_iff (d : Window D U) (r : Seat) (b : q ∈ U) :
    playsFor r U omegaZ ∅ (strategyZ σ) q ↔ q ∈ Game.replies D r σ := by
  constructor
  · rintro ⟨a,h⟩
    refine mem_sep.mpr ⟨play_mem (d.old b) a,?_⟩
    intro j k
    obtain ⟨e,t⟩ := (d.turn_iff _).mp k
    obtain ⟨_,_,p,s,_,_,l,g⟩ := h j e t
    rw [←restricted_exact a p (fun _ => s _),ev_eq (isFunc_iff.mp a).2.1 l]
    exact g
  intro e
  obtain ⟨a,h⟩ := mem_sep.mp e
  have f := (mem_sep.mp a).2
  refine ⟨f,?_⟩
  intro j k p
  have l := h _ ((d.turn_iff r).mpr ⟨k,p⟩)
  obtain ⟨v,t⟩ := restricted_position f k
  obtain ⟨n,rfl⟩ := omegaZ_cases k
  exact ⟨_,d.home.functions d.trans d.omega v,v,fun _ g => t g,_,
    value f k,Boundary.entry f k,l⟩

end
end VerificationMaster.Goldberg
