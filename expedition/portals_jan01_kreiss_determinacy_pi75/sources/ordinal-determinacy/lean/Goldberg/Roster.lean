import Goldberg.MixedGame

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

def roster (N : Z) := im omegaZ (ev N)
def weights (N s : Z) := im omegaZ (fun i => pair (ev N i) (ev s i))
def entry (N R s : Z) := pair (roster N) (pair R (weights N s))

def recorded (f g : Z → Z) (a : Z) := entry (f (left a)) (g (left a)) (right a)

theorem recorded_fn (m : ModelsZF D) (u : Fn D f) (v : Fn D g) :
    Fn D (recorded f g) := by
  have w := m.omega_mem
  unfold Fn recorded entry roster weights left right
  repeat' first | apply u.use | apply v.use | apply Tm.image m (Tm.const w) | modelStep

theorem entry_region : region (entry N R s) = roster N := left_pair
theorem entry_claims : claims (entry N R s) = R := by
  rw [claims,entry,right_pair,left_pair]
theorem entry_labels : labelsOf (entry N R s) = weights N s := by
  rw [labelsOf,entry,right_pair,right_pair]

def ConsistentAt (N s : Z) :=
  ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, ev N i = ev N j → ev s i = ev s j

theorem ConsistentAt.read (a : ConsistentAt N s) (i' : i ∈ omegaZ) :
    ev (weights N s) (ev N i) = ev s i := by
  refine ev_eq (F := weights N s) ?_ ?_
  swap; · exact im_iff.mpr ⟨_,i',rfl⟩
  intro x y z b c
  obtain ⟨j,u,l⟩ := im_iff.mp b
  obtain ⟨k,v,r⟩ := im_iff.mp c
  obtain ⟨e,rfl⟩ := pair_inj.mp l
  obtain ⟨d,rfl⟩ := pair_inj.mp r
  exact a _ u _ v (e.trans d.symm)

end
end VerificationMaster.Goldberg
