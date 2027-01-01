import Goldberg.NameAddress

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

theorem Grid.address_rel (q : Grid D K P) (a : z ∈ D)
    (τ : Form (Option (Fin n))) (mask : Fin n → Bool) (i x : α) :
    Boundary.Rel D (fun v => addressFor τ mask D omegaZ ∅ (Cantor D) K P z (v i) (v x)) := by
  have m := q.zf
  apply (Tm.const m.omega_mem).subst
    (P := fun v w => addressFor τ mask D w ∅ (Cantor D) K P z (v i) (v x))
  apply (Tm.const m.empty).subst
    (P := fun v o => addressFor τ mask D (v none) o (Cantor D) K P z (v (some i)) (v (some x)))
  apply (Tm.const (cantor_mem m)).subst
    (P := fun v b => addressFor τ mask D (v (some none)) (v none) b K P z
      (v (some (some i))) (v (some (some x))))
  apply (Tm.const q.bound).subst
    (P := fun v k => addressFor τ mask D (v (some (some none))) (v (some none)) (v none) k P z
      (v (some (some (some i)))) (v (some (some (some x)))))
  apply (Tm.const q.old).subst
    (P := fun v p => addressFor τ mask D (v (some (some (some none)))) (v (some (some none)))
      (v (some none)) (v none) p z (v (some (some (some (some i)))))
      (v (some (some (some (some x))))))
  apply (Tm.const a).subst
    (P := fun v y => addressFor τ mask D (v (some (some (some (some none)))))
      (v (some (some (some none)))) (v (some (some none))) (v (some none)) (v none) y
      (v (some (some (some (some (some i)))))) (v (some (some (some (some (some x)))))))
  exact (desk_zf m).express (addressFor_code _ _ _ _ _ _ _ _ _ _)

def atIndex (τ : Form (Option (Fin n))) (mask : Fin n → Bool) (u : Fin n → Z) (D K P i : Z) :=
  pickValue D (addressFor τ mask D omegaZ ∅ (Cantor D) K P (stack D u) i)

theorem Grid.index_fn (q : Grid D K P) (b : InModel (Cantor D) uₙ)
    (τ : Form (Option (Fin n))) (mask : Fin n → Bool) :
    Fn D (atIndex τ mask uₙ D K P) := by
  have a := (mem_powers.mp (stack_in (cantor_names q.zf) b)).1
  exact Tm.pickValueOf (p := fun v x =>
    addressFor τ mask D omegaZ ∅ (Cantor D) K P (stack D uₙ) (v ()) x)
    q.zf (q.address_rel a τ mask (some ()) none)
    (fun _ _ _ _ _ _ => q.at_most_one b)

theorem Grid.listing (q : Grid D K P) (b : InModel (Cantor D) uₙ)
    (τ : Form (Option (Fin n))) (mask : Fin n → Bool) :
    ∃ L ∈ D, ∀ x ∈ D, left x ∈ K → earlyName τ mask uₙ D K x →
      ∃ i ∈ K, left x ∈ i ∧ ev L i = x := by
  refine ⟨_,graph_mem q.zf q.bound (q.index_fn b τ mask),?_⟩
  intro x a s e
  obtain ⟨_,i,y,r⟩ := q.locate b s e
  refine ⟨_,i,y,?_⟩
  rw [ev_graph i]
  exact pickValue_eq (fun _ _ _ _ => q.at_most_one b) a r

end
end VerificationMaster.Goldberg
