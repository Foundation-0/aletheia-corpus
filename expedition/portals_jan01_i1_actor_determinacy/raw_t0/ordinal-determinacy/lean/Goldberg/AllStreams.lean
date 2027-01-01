import Goldberg.SupComparison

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

def rowOf (U w o r i y : Z) :=
  ∀ j ∈ w, j ∈ y ↔ ∃ k ∈ w, naturalPair U w o i j k ∧ k ∈ r

theorem rowOf_code (w o r i y : α) :
    Expressible (fun U v => rowOf U (v w) (v o) (v r) (v i) (v y)) := by
  unfold rowOf
  apply Expressible.boundedAll
  apply Expressible.iff (Expressible.member _ _)
  apply Expressible.bounded
  exact (naturalPair_code _ _ _ _ _).conj (Expressible.member _ _)

theorem Window.rowOf_iff (d : Window D U) (b : i ∈ omegaZ) (c : y ∈ Cantor D) :
    rowOf U omegaZ ∅ r i y ↔ y = Game.col D i r := by
  unfold rowOf
  simp only [d.pair_iff]
  constructor
  · intro e
    ext x
    rw [Game.col,mem_sep]
    constructor
    · intro a
      have h := (mem_powers.mp c).2 a
      obtain ⟨_,_,rfl,g⟩ := (e _ h).mp a
      exact ⟨h,g⟩
    exact fun a => (e _ a.1).mpr ⟨_,num_mem d.model b a.1,rfl,a.2⟩
  rintro rfl j a
  rw [Game.col,mem_sep,and_iff_right a]
  exact ⟨fun h => ⟨_,num_mem d.model b a,rfl,h⟩,by rintro ⟨_,_,rfl,h⟩; exact h⟩

def hasStreams (U w o X S : Z) :=
  (∀ p ∈ S, IsFunc w X p) ∧ ∀ r ∈ X, ∃ p ∈ S, ∀ i ∈ w,
    ∃ y ∈ X, pair i y ∈ p ∧ rowOf U w o r i y

theorem hasStreams_code (w o x s : α) :
    Expressible (fun U v => hasStreams U (v w) (v o) (v x) (v s)) := by
  unfold hasStreams
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.bounded
  apply Expressible.boundedAll
  apply Expressible.bounded
  exact (Expressible.link _ _ _).conj (rowOf_code _ _ _ _ _)

theorem all_streams (m : ModelsZF D) :
    hasStreams D omegaZ ∅ (Cantor D) (sequences D (Cantor D)) := by
  refine ⟨fun _ h => (mem_sep.mp h).2,?_⟩
  intro r b
  let f := fun i => Game.col D i r
  have h (i) (a : i ∈ omegaZ) : f i ∈ Cantor D := by
    obtain ⟨n,rfl⟩ := omegaZ_cases a
    exact col_mem m _ b
  have q : graphOn omegaZ f ∈ D := by
    have k := (mem_powers.mp b).1
    have e := m.omega_mem
    have t := table_mem m
    apply graph_mem m e
    unfold f col num
    model
  exact ⟨_,mem_sep.mpr ⟨mem_powers.mpr ⟨q,(graph_fn h).1⟩,graph_fn h⟩,
    fun _ i => ⟨_,h _ i,pair_graphOn.mpr ⟨i,rfl⟩,
      ((window_self m).rowOf_iff i (h _ i)).mpr rfl⟩⟩

theorem Window.streams_eq (d : Window D U) (b : S ∈ U)
    (k : hasStreams U omegaZ ∅ (Cantor D) S) : S = sequences D (Cantor D) := by
  ext p
  constructor
  · intro a
    have q := k.1 _ a
    exact mem_sep.mpr ⟨mem_powers.mpr ⟨d.old (d.trans _ b a),q.1⟩,q⟩
  intro a
  have h := (mem_sep.mp a).2
  have y := (mem_powers.mp (mem_sep.mp a).1).1
  obtain ⟨q,c,l⟩ := k.2 _ (join_real d.model y)
  have u := k.1 _ c
  have z (i) (v : i ∈ omegaZ) : ev q i = ev p i := by
    obtain ⟨_,j,x,e⟩ := l _ v
    exact (ev_eq (isFunc_iff.mp u).2.1 x).trans
      (((d.rowOf_iff v j).mp e).trans (unjoin d.model v (value h v)))
  have e : q = p := by
    ext t
    constructor
    · intro r
      obtain ⟨_,i,_,_,rfl⟩ := mem_prod.mp (u.1 r)
      rw [←ev_eq (isFunc_iff.mp u).2.1 r,z _ i]
      exact Boundary.entry h i
    intro r
    obtain ⟨_,i,_,_,rfl⟩ := mem_prod.mp (h.1 r)
    rw [←ev_eq (isFunc_iff.mp h).2.1 r,←z _ i]
    exact Boundary.entry u i
  exact e ▸ c

end
end VerificationMaster.Goldberg
