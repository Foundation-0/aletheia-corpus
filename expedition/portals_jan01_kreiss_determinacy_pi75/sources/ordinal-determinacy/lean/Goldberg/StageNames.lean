import Goldberg.Boards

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

theorem names_in_level (lr : IsLR W D) (a : x ∈ D) :
    ∃ n : ℕ, ∃ τ : Form (Option (Fin n)), ∃ v : Fin n → Z,
      (∀ i, Admits (Cantor D) (v i)) ∧
      ∃ T ∈ D, T.IsOrdinal ∧ NamesOne (strata (Cantor D) T) τ v x := by
  obtain ⟨_,n,p,v,h,b,r⟩ := Support.real_parameters lr a
  have m := lr.1.1
  have c := cantor_mem m
  have u := Support.internal_section lr
  have y : InModel (sectionL D (Cantor D) ∅) (bindVar x v) := by
    rw [←u]
    exact Limit.in_bind a h
  obtain ⟨_,i,j⟩ := tuple_stage m c m.empty y
  obtain ⟨δ,t,s,k⟩ := Construct.reflects m c m.empty i p
  have e : (fun x : Z => x ∈ (∅ : Z)) = (fun _ => False) :=
    funext fun _ => propext (iff_false_intro (notMem_empty _))
  rw [e,←u] at k
  have h' := stage_sub m c m.empty s
  rw [←u] at h'
  have f : InModel (Construct.stage (Cantor D) ∅ δ) v :=
    fun i => Construct.mono t.le (j (some i))
  refine ⟨n,p,v,b,_,s,isOrdinal_toZFSet _,?_⟩
  rw [strata,Ordinal.rank_toZFSet]
  exact ⟨f,Construct.mono t.le (j none),fun _ l =>
    (k _ (Limit.in_bind l f)).trans (r _ (h' l))⟩

theorem namesOne_code (τ : Form (Option (Fin n))) (l x : α) (v : Fin n → α) :
    Expressible (fun _ w => NamesOne (w l) τ (w ∘ v) (w x)) := by
  unfold NamesOne InModel
  apply Expressible.conj
  · exact finite_conjunction (P := fun j _ w => w (v j) ∈ w l) l
      (fun j => Expressible.member _ _)
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.boundedAll
  apply Expressible.iff _ (Expressible.eq _ _)
  refine ⟨Limit.relativize (some l) (Option.map v) τ,?_⟩
  intro W h S w t
  rw [Limit.sat_relativize_pred S (h _ (t (some l))) _ _ _ _ rfl]
  have e : w ∘ Option.map v = bindVar (w none) ((w ∘ some) ∘ v) := by
    funext j; cases j <;> rfl
  rw [e]
  rfl

end
end VerificationMaster.Goldberg
