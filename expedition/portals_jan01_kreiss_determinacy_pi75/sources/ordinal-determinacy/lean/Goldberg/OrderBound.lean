import Goldberg.AllRelations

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

def actualBottom (U I R : Z) :=
  ∀ A ∈ U, (∀ x ∈ A, x ∈ I) → (∃ x ∈ I, x ∈ A) →
    ∃ x ∈ I, x ∈ A ∧ ∀ y ∈ I, y ∈ A → pair x y ∉ R

theorem bottom_iff : actualBottom U I R ↔ Bottom U I R := by
  constructor
  · intro b A a
    obtain ⟨u,v⟩ := mem_powers.mp a
    exact b A u fun _ j => v j
  exact fun b _ a s => b _ (mem_powers.mpr ⟨a,fun _ j => s _ j⟩)

def chartBound (U I H : Z) :=
  ∀ R ∈ U, Desc I R → Weak I R → actualBottom U I R →
    ∃ A ∈ H, ∃ F ∈ U, IsFunc I A F ∧
      (∀ i ∈ A, ∃ x ∈ I, pair x i ∈ F) ∧
      ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ R ↔ comesBefore A F y x

theorem chartBound_code (i h : α) :
    Expressible (fun U v => chartBound U (v i) (v h)) := by
  unfold chartBound Desc Weak actualBottom comesBefore
  firstOrder

theorem chartBound_zf (m : ModelsZF D) (a : I ∈ D) (o : I.IsOrdinal)
    (h : Hart D I H) : chartBound D I H := by
  intro R b s t u
  have r := order_of_proper m a b ⟨s,t,bottom_iff.mp u⟩
  have f := graph_fn (q := score D I R) (Y := lengthOf D I R) (fun _ k => r.value k)
  refine ⟨_,r.bound_length o h,_,graph_mem m a (score_fn m a b),f,?_,?_⟩
  · intro i j
    obtain ⟨_,c,rfl⟩ := im_iff.mp j
    exact ⟨_,c,pair_graphOn.mpr ⟨c,rfl⟩⟩
  intro x i y j
  rw [comesBefore_iff f j i,ev_graph j,ev_graph i,r.exact_lt i j]

theorem Window.chart_bound (d : Window D U) (h : H.IsOrdinal) (b : chartBound U I H)
    (a : I ∈ D) (v : R ∈ U) (p : Proper D I R) : lengthOf D I R ∈ H := by
  have t : actualBottom U I R := fun _ y => (bottom_iff.mpr p.2.2) _ (d.old y)
  obtain ⟨A,u,F,f,g,s,e⟩ := b _ v p.1 p.2.1 t
  have o := order_of_proper d.model a (d.old v) p
  suffices A = lengthOf D I R from this ▸ u
  apply chart_eq o (h.mem u)
  refine ⟨_,d.old f,fun _ i => value g i,?_,fun _ i _ j =>
    (e _ i _ j).trans (comesBefore_iff g j i)⟩
  intro i y
  obtain ⟨_,c,l⟩ := s _ y
  exact ⟨_,c,ev_eq (isFunc_iff.mp g).2.1 l⟩

end
end VerificationMaster.Goldberg
