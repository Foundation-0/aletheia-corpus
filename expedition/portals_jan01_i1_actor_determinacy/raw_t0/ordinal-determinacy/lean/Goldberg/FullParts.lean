import Goldberg.DecoderRules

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

theorem decoder_directs (m : ModelsZF D) (ad : AD D) (a : I ∈ D) (o : I.IsOrdinal)
    (p : RealCover D I P) :
    directs D omegaZ ∅ (Cantor D) I P (powers D I) (cutMap D I P) := by
  have g := (decoder_onto m ad a o p).2.1
  have d := window_self m
  have k := board_zf m
  refine ⟨p.2.1,?_,g,fun _ h _ e => (mem_powers.mp h).2 e,_,
    positions_in m m.omega_mem,k,(adjoinLaw_iff p.2.1 g).mpr ?_,?_⟩
  · intro i b
    obtain ⟨_,y,rfl⟩ := im_iff.mp (p.2.2 b)
    exact ⟨_,y,Boundary.entry p.2.1 y⟩
  · intro x b y c
    refine ⟨_,(links m 0 b c).1,?_⟩
    intro i h
    rw [cutMap,ev_graph (links m 0 b c).1,ev_graph b]
    exact add_iff m a p.1 h b c
  intro F f u
  obtain ⟨σ,rfl⟩ := graph_strategy m u
  obtain ⟨_,i,j⟩ := decoder_first m a p.1 f
  obtain ⟨_,t,s,_,c,b⟩ := decoder_layers m a p.1 f
  exact ⟨⟨_,i,(d.firstLaw_iff k g i).mpr j⟩,_,t,s,_,c,(d.secondLaw_iff k p.2.1 g s c).mpr b⟩

def actualParts (U w o X I E : Z) :=
  ∃ P ∈ U, ∃ G ∈ U, directs U w o X I P E G

theorem actualParts_code (w o x i e : α) :
    Expressible (fun U v => actualParts U (v w) (v o) (v x) (v i) (v e)) := by
  unfold actualParts
  iterate 2 apply Expressible.bound
  exact directs_code _ _ _ _ _ _ _

theorem actualParts_zf (m : ModelsZF D) (ad : AD D) (a : I ∈ D) (o : I.IsOrdinal)
    (p : RealCover D I P) : actualParts D omegaZ ∅ (Cantor D) I (powers D I) :=
  ⟨_,p.1,_,(decoder_onto m ad a o p).1,decoder_directs m ad a o p⟩

theorem Window.parts_eq (d : Window D U) (ad : AD D) (o : I.IsOrdinal) (a : E ∈ U)
    (k : actualParts U omegaZ ∅ (Cantor D) I E) : E = powers D I := by
  obtain ⟨_,p,_,g,q⟩ := k
  exact d.power ad o p g a q

end
end VerificationMaster.Goldberg
