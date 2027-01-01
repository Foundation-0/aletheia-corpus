import Goldberg.Witnesses

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def fiber (T y : Z) := T.sep fun p => left (right p) = y

theorem fiber_at : SuslinSelect.At (fiber T z) x y t ↔ SuslinSelect.At T x y t ∧ y = z := by
  rw [SuslinSelect.At,fiber,mem_sep,right_pair,left_pair]
  rfl

theorem fiber_closed (m : ModelsZF D) (c : Closed D K T) (v : z ∈ Cantor D) :
    Closed D K (fiber T z) := by
  have old : fiber T z ∈ D := by
    have y := (mem_powers.mp v).1
    apply Rel.sep m c.old
    unfold left right
    model
  refine ⟨c.labels,c.ord,old,fun _ e => c.typed (mem_sep.mp e).1,?_⟩
  intro x a y b t d r
  apply fiber_at.mpr
  constructor
  · apply c.limit _ a _ b _ d
    intro n h
    obtain ⟨_,l,_,e,_,q,j,p,w⟩ := r n h
    exact ⟨_,l,_,e,_,q,(fiber_at.mp j).1,p,w⟩
  ext i
  by_cases q : i ∈ omegaZ
  · obtain ⟨n,rfl⟩ := omegaZ_cases q
    obtain ⟨_,_,b',_,_,_,e,_,w⟩ := r _ (natZ_in_omega (n+1))
    rw [← (fiber_at.mp e).2]
    exact (w _ (natZ_lt.mpr (Nat.lt_succ_self _))).1
  exact iff_of_false (fun a' => q ((mem_powers.mp b).2 a')) (fun a' => q ((mem_powers.mp v).2 a'))

def chosen (D K T u : Z) := labels D K (fiber T (right u)) (left u)

theorem chosen_fn (m : ModelsZF D) (c : Closed D K T) : Fn D (chosen D K T) := by
  have b := c.old
  have w := m.omega_mem
  have o := cantor_mem m
  have q := sequences_in m c.labels
  have s := m.product w c.labels
  have p : Fn D left := by unfold left; model
  have l : Fn D right := by unfold right; model
  have f : Fn D (fiber T) := by unfold fiber; model
  unfold chosen labels Best Agree SuslinSelect.At
  repeat' first | apply f.use | apply p.use | apply l.use | modelStep

theorem chosen_at (m : ModelsZF D) (c : Closed D K T) (v : z ∈ Cantor D)
    (a : Projection D K T x z) :
    SuslinSelect.At T x z (chosen D K T (pair x z)) := by
  obtain ⟨t,_,e⟩ := a
  have d := fiber_closed m c v
  obtain ⟨p,q⟩ := fiber_at.mp (branch m d (fiber_at.mpr ⟨e,rfl⟩))
  unfold chosen
  rw [left_pair,right_pair]
  rw [q] at p
  exact p

end
end VerificationMaster.Goldberg
