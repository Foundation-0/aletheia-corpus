import Goldberg.AskReflection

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

structure Grid (D K P : Z) : Prop where
  zf : ModelsZF D
  bound : K ∈ D
  ord : K.IsOrdinal
  infinite : Initial D K
  old : P ∈ D
  func : IsFunc (prod K K) K P
  inj : Injects (prod K K) K P

theorem grid_exists (m : ModelsZF D) (k : K ∈ D) (o : K.IsOrdinal)
    (z : Initial D K) : ∃ P, Grid D K P := by
  obtain ⟨E,e,u,v⟩ := Propagation.pairing m k o (o.subset_of_mem z.1)
  have a : Fn D (ev E) := by model
  refine ⟨_,m,k,o,z,graph_mem m (m.product k k) a,graph_fn u,?_,?_⟩
  · intro x b
    rw [ev_graph b]
    exact u _ b
  intro x b y c h
  rw [ev_graph b,ev_graph c] at h
  exact v _ b _ c h

def cellAt (U P i j k : Z) :=
  ∃ p ∈ U, p = pair i j ∧ pair p k ∈ P

theorem Grid.cell (q : Grid D K P) (a : i ∈ K) (b : j ∈ K) :
    ∃ k ∈ K, cellAt D P i j k := by
  have v := pair_mem_prod.mpr ⟨a,b⟩
  exact ⟨_,value q.func v,_,q.zf.trans _ (q.zf.product q.bound q.bound) v,rfl,Boundary.entry q.func v⟩

theorem Grid.decode (q : Grid D K P) (a : cellAt D P i j k) (b : cellAt D P x y k) :
    i = x ∧ j = y := by
  obtain ⟨_,_,rfl,e⟩ := a
  obtain ⟨_,_,rfl,f⟩ := b
  have r := (isFunc_iff.mp q.func).2.1
  exact pair_inj.mp (q.inj.2 _ (pair_mem_prod.mp (q.func.1 e)).1 _
    (pair_mem_prod.mp (q.func.1 f)).1 ((ev_eq r e).trans (ev_eq r f).symm))

theorem Grid.high (q : Grid D K P) (a : i ∈ K) (b : x ∈ K) :
    ∃ k ∈ K, x ∈ k ∧ ∃ j ∈ K, cellAt D P i j k := by
  obtain ⟨_,c,d,_⟩ := boxes_initial q.zf q.bound q.ord q.infinite _ b
  by_contra h
  have m := q.zf
  have p := q.old
  have y := m.trans _ q.bound a
  apply q.infinite.2 _ c
  apply emb_of_fn m q.bound (q := fun j => ev P (pair i j)) (by model)
  · intro j e
    have t := pair_mem_prod.mpr ⟨a,e⟩
    have f := value q.func t
    by_contra g
    have z := ((q.ord.mem f).notMem_iff_subset (q.ord.mem c)).mp g
    exact h ⟨_,f,z d,_,e,_,m.ordered y (m.trans _ q.bound e),rfl,Boundary.entry q.func t⟩
  exact fun _ e _ f r => (pair_inj.mp
    (q.inj.2 _ (pair_mem_prod.mpr ⟨a,e⟩) _ (pair_mem_prod.mpr ⟨a,f⟩) r)).2

end
end VerificationMaster.Goldberg
