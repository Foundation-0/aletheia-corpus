import Goldberg.ListCodes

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

open Search.Code.Listing
variable {τ : Form (Option (Fin n))} {mask : Fin n → Bool}

def queryAt (D z : Z) :=
  let c := fun i => Game.col D (natZ i) z
  let e := fun i => Game.col D (natZ i) (c 1)
  pair (c 0) (pair (pair (e 0) (e 1)) (pair (e 2) (listValue D (c 2))))

def queryGraph (D : Z) := graphOn (Cantor D) (queryAt D)

theorem query_fn (m : ModelsZF D) : Fn D (queryAt D) := by
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  have c := natZ_mem m 2
  have g := table_mem m
  have w := m.omega_mem
  have e := list_fn m
  unfold queryAt
  dsimp only
  unfold Game.col num
  generalize listValue D = h at *
  model

theorem query_old (m : ModelsZF D) : queryGraph D ∈ D :=
  graph_mem m (cantor_mem m) (query_fn m)

theorem query_func (m : ModelsZF D) : IsFunc (Cantor D) (Sample.tests D) (queryGraph D) := by
  apply graph_fn
  intro x a
  have b := col_mem m 1 a
  exact pair_mem_prod.mpr ⟨col_mem m _ a,pair_mem_prod.mpr
    ⟨pair_mem_prod.mpr ⟨col_mem m _ b,col_mem m _ b⟩,pair_mem_prod.mpr
      ⟨col_mem m _ b,list_small m (col_mem m _ a)⟩⟩⟩

theorem query_onto (m : ModelsZF D) (a : y ∈ Sample.tests D) :
    ∃ z ∈ Cantor D, ev (queryGraph D) z = y := by
  obtain ⟨_,j,_,b,rfl⟩ := mem_prod.mp a
  obtain ⟨_,u,_,v,rfl⟩ := mem_prod.mp b
  obtain ⟨_,p,_,q,rfl⟩ := mem_prod.mp u
  obtain ⟨_,r,_,t,rfl⟩ := mem_prod.mp v
  obtain ⟨_,e,h⟩ := list_onto m t
  obtain ⟨_,i,l,n,o⟩ := join_three m p q r
  obtain ⟨_,d,s,x,k⟩ := join_three m j i e
  refine ⟨_,d,?_⟩
  rw [queryGraph,ev_graph d]
  simp only [queryAt,x,s,k,l,n,o,h]

def listHas (U w o X t a : Z) :=
  ∃ b ∈ X, columnAt 0 U t b ∧ b ≠ o ∧ ∃ r ∈ X, columnAt 1 U t r ∧
    ∃ i ∈ w, rowOf U w o r i a

theorem listHas_code (w o x t a : α) :
    Expressible (fun U v => listHas U (v w) (v o) (v x) (v t) (v a)) := by
  unfold listHas
  apply Expressible.bounded
  apply Expressible.conj (column_code _ _ _)
  apply Expressible.conj
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj (column_code _ _ _)
  apply Expressible.bounded
  exact rowOf_code _ _ _ _ _

theorem Window.onCol (d : Window D U) (b : t ∈ Cantor D) (n : ℕ) {p : Z → Prop} :
    (∃ x ∈ Cantor D, columnAt n U t x ∧ p x) ↔ p (Game.col D (natZ n) t) := by
  simp only [d.col]
  exact ⟨by rintro ⟨_,_,rfl,h⟩; exact h,fun h => ⟨_,col_mem d.model _ b,rfl,h⟩⟩

theorem Window.listHas_iff (d : Window D U) (b : t ∈ Cantor D) (c : a ∈ Cantor D) :
    listHas U omegaZ ∅ (Cantor D) t a ↔ a ∈ listValue D t := by
  unfold listHas listValue
  rw [d.onCol b,d.onCol b]
  split
  · rename_i e
    simp only [e,ne_eq,not_true_eq_false,false_and,notMem_empty]
  rename_i e
  rw [and_iff_right e,im_iff]
  exact exists_congr fun i => and_congr_right fun h =>
    (d.rowOf_iff h c).trans eq_comm

end
end VerificationMaster.Goldberg
