import Goldberg.CodingCriterion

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

theorem layer_graph (m : ModelsZF D) (h : strategyZ σ ∈ D) :
    ∃ S ∈ D, IsFunc (Cantor D) (Cantor D) S ∧ ∀ x ∈ Cantor D,
      ev S x = CodesAD.stage D (negative D (strategyZ σ)) x := by
  let s := negative D (strategyZ σ)
  have e := negative_real m h
  have v := (mem_powers.mp e).1
  refine ⟨graphOn (Cantor D) (CodesAD.stage D s),graph_mem m (cantor_mem m) ?_,
    graph_fn (fun _ b => (links m 2 e b).1),fun _ b => ev_graph b⟩
  apply (triple_fn m (natZ_mem m 2)).use (g := fun t : Unit → Z => pair s (t ()))
  exact Tm.ordered m (Tm.const v) (Tm.var ())

theorem decoder_first (m : ModelsZF D) (a : I ∈ D) (p : P ∈ D)
    (h : strategyZ σ ∈ D) :
    ∃ c ∈ Cantor D, readStart D I (strategyZ σ) c (ev (cutMap D I P)) := by
  have r := negative_real m h
  refine ⟨_,(links m 1 r r).1,?_⟩
  intro i b
  rw [cutMap,ev_graph (links m 1 r r).1]
  refine (start_iff m a p b h).trans ?_
  exact exists_congr fun q => and_congr_right fun j => by
    rw [ev_graph (side_real m .first (play_old (Game.seq j)))]

theorem decoder_layers (m : ModelsZF D) (a : I ∈ D) (p : P ∈ D)
    (h : strategyZ σ ∈ D) :
    ∃ S ∈ D, IsFunc (Cantor D) (Cantor D) S ∧ ∃ c ∈ Cantor D,
      readLayer D I P (strategyZ σ) (ev (cutMap D I P)) (ev S) ∧
        readFinish D I (strategyZ σ) c (ev (cutMap D I P)) (ev S) := by
  obtain ⟨S,t,u,k⟩ := layer_graph m h
  have r := negative_real m h
  have q (i) (x) (b : x ∈ Cantor D) :
      (∃ z ∈ Game.replies D .second σ,
        Game.side .first z = CodesAD.stage D (negative D (strategyZ σ)) x ∧
        i ∈ CodesAD.read D I P (Game.side .second z)) ↔
        layer D (strategyZ σ) (ev (cutMap D I P)) (ev S) i x := by
    unfold layer
    rw [k _ b]
    exact exists_congr fun z => and_congr_right fun j => by
      rw [cutMap,ev_graph (side_real m .second (play_old (Game.seq j)))]
  refine ⟨_,t,u,_,(links m 3 r r).1,?_,?_⟩
  · intro x b i y
    rw [cutMap,ev_graph (value u b),k _ b]
    refine (stage_iff m a p y h b).trans ?_
    exact exists_congr fun _ => and_congr_right fun v => and_congr Iff.rfl (q i _ v)
  intro i y
  rw [cutMap,ev_graph (links m 3 r r).1]
  refine (finish_iff m a p y h).trans ?_
  exact exists_congr fun _ => and_congr_right fun v => q i _ v

end
end VerificationMaster.Goldberg
