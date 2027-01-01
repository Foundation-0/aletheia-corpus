import Goldberg.Slots

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def instrument (D A K S O r : Z) :=
  slot D A K S (left r) O (left (right r)) (right (right r))

def signal (D A K S O H i x : Z) :=
  instrument D A K S O (pair H (pair i x))

theorem signal_eq : signal D A K S O H i x = slot D A K S H O i x := by
  simp only [signal,instrument,left_pair,right_pair]

def Progresses (D A n H G : Z) :=
  ∀ x ∈ A, ∀ z ∈ Cantor D, SameTo n (ev H (pair x z)) (ev G (pair x z))

theorem signal_agree (m : ModelsZF D) (dc : DC D) (d : K ∈ D) (k : K.IsOrdinal)
    (s : Dense D S) (p : Assign D A K H) (q : Assign D A K G)
    (v : n ∈ omegaZ) (u : Progresses D A n H G) (t : i ∈ insert n n) :
    signal D A K S O H i x = signal D A K S O G i x := by
  rw [signal_eq,signal_eq]
  unfold slot
  split
  · rfl
  split
  · rename_i r
    apply same_mark m dc d k s p q
    intro a e z f j g
    apply u _ e _ f
    have o := (natural_bound m).ord.mem v
    rcases mem_insert_iff.mp t with h|h
    · rw [← h]
      exact ((natural_bound m).ord.mem (by rwa [h])).mem_trans g r
    exact o.mem_trans g (o.mem_trans r h)
  rfl

theorem signal_small (m : ModelsZF D) (dc : DC D) (ad : AD D) (a : A ∈ D)
    (v : Envelope D A K) (s : Dense D S) (h : Assign D A K H)
    (o : ∀ x ∈ A, ev O x ∈ sequences D K) (b : x ∈ A) :
    signal D A K S O H i x ∈ K := by
  rw [signal_eq]
  unfold slot
  split
  · exact value (stream.mp (o _ b)).2 (width_nat D i)
  split
  · exact marked m dc ad a v s h b
  exact v.2.2.1

def gesture (D A K S O H x : Z) := graphOn omegaZ fun i => signal D A K S O H i x
def record (D A K S O H : Z) := graphOn A (gesture D A K S O H)

theorem recording (m : ModelsZF D) (d : K ∈ D) (a : A ∈ D) (s : S ∈ D)
    (o : O ∈ D) (h : H ∈ D) : record D A K S O H ∈ D := by
  have f : Fn D (instrument D A K S O) := slot_fn m d a s o
  have w := m.omega_mem
  apply graph_mem m a
  unfold gesture signal
  generalize instrument D A K S O = r at f ⊢
  repeat' first | apply f.use | modelStep

end
end VerificationMaster.Goldberg
