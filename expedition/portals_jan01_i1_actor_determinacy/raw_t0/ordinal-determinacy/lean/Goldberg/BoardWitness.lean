import Goldberg.RealPins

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

def depicts (U x L F G H : Z) :=
  ∃ a ∈ U, a = pair G H ∧ ∃ b ∈ U, b = pair F a ∧ x = pair L b

theorem depicts_iff (d : Window D U) (f : F ∈ U) (g : G ∈ U) (h : H ∈ U) :
    depicts U x L F G H ↔ x = Sample.pack L F G H := by
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,v⟩
    exact v
  intro v
  have a := d.home.pairing g h
  exact ⟨_,a,rfl,_,d.home.pairing f a,rfl,v⟩

def boardSeen (U w o X x s t : Z) :=
  ∃ B ∈ U, ∃ L ∈ U, ∃ F ∈ U, ∃ G ∈ U, ∃ H ∈ U, depicts U x L F G H ∧
    rawBoard U X B L F G H ∧ agreesOnBatch U w o X L F G H s t

theorem boardSeen_code (w o x y s t : α) :
    Expressible (fun U v => boardSeen U (v w) (v o) (v x) (v y) (v s) (v t)) := by
  unfold boardSeen
  iterate 5 apply Expressible.bound
  apply Expressible.conj
  · unfold depicts
    firstOrder
  exact (rawBoard_code _ _ _ _ _ _).conj (agreesOnBatch_code _ _ _ _ _ _ _ _ _)

def batchOK (D x s t : Z) :=
  ∀ z ∈ listValue D s, Sample.test x (ev (queryGraph D) z) ↔ z ∈ listValue D t

theorem boardSeen_zf (m : ModelsZF D) (r : T ∈ D) (o : T.IsOrdinal)
    (a : x ∈ Sample.tuples D T) (b : s ∈ Cantor D) (c : t ∈ Cantor D)
    (k : batchOK D x s t) : boardSeen D omegaZ ∅ (Cantor D) x s t := by
  obtain ⟨_,l,_,f,_,g,_,h,rfl,q⟩ := rawBoard_start m r o a
  have d := window_self m
  exact ⟨_,r,_,l,_,f,_,g,_,h,(depicts_iff d f g h).mpr rfl,q,
    (d.agreesOnBatch_iff l f g h (d.board_points l f q) b c).mpr k⟩

theorem Early.boardSeen_end (d : Early D K U) (a : Theta D K) (r : firstSup D K ∈ K)
    (b : s ∈ Cantor D) (c : t ∈ Cantor D) (k : boardSeen U omegaZ ∅ (Cantor D) x s t) :
    x ∈ Sample.tuples D K ∧ left x ∈ firstSup D K ∧ batchOK D x s t := by
  obtain ⟨_,e,_,l,_,f,_,g,_,h,p,q,z⟩ := k
  obtain rfl := (depicts_iff d.toWindow f g h).mp p
  obtain ⟨y,j⟩ := d.board_end a r e l f g h q
  exact ⟨y,by rwa [Sample.pack,left_pair],
    (d.agreesOnBatch_iff l f g h (d.board_points l f q) b c).mp z⟩

end
end VerificationMaster.Goldberg
