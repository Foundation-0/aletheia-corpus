import Goldberg.Profile

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def width (D i : Z) := if Heights.fst D i ∈ omegaZ then Heights.fst D i else natZ 0
def item (D i : Z) := if Heights.snd D i ∈ omegaZ then Heights.snd D i else natZ 0

def viewAt (D S i : Z) := ev (ev S (width D i)) (item D i)

def mark (D A K S H i x : Z) :=
  valueAt D A K H (width D i) (viewAt D S i) x

def notes (D A K S H x : Z) := graphOn omegaZ fun i => mark D A K S H i x

theorem width_nat (D i : Z) : width D i ∈ omegaZ := by
  unfold width
  split <;> first | assumption | exact natZ_in_omega _

theorem view_real (s : Dense D S) (i : Z) : viewAt D S i ∈ Cantor D := by
  exact value (s.2 _ (width_nat D i)).1 (show item D i ∈ omegaZ by
    unfold item; split <;> first | assumption | exact natZ_in_omega _)

theorem tune (m : ModelsZF D) (s : Dense D S) (p : n ∈ omegaZ) (t : z ∈ Cantor D) :
    ∃ i ∈ omegaZ, width D i = n ∧ Prefix z (viewAt D S i) n := by
  obtain ⟨j,q,e⟩ := (s.2 _ p).2 _ t
  obtain ⟨b,c⟩ := Heights.decodes m p q
  refine ⟨_,num_mem m p q,?_⟩
  simp only [viewAt,width,item,b,c,ite_eq_left p,ite_eq_left q,true_and]
  exact e

theorem gaps_fn (m : ModelsZF D) (a : A ∈ D) : Fn D (gaps D A) := by
  have o := m.omega_mem
  have c := cantor_mem m
  have z := m.empty
  have t : Fn D left := by unfold left; model
  have d : Fn D right := by unfold right; model
  have p := m.product a a
  unfold gaps Precedes Controls Lip Prefix pay
  uniform

theorem notes_fn (m : ModelsZF D) (d : K ∈ D) (a : A ∈ D) (s : S ∈ D)
    (h : H ∈ D) : Fn D (notes D A K S H) := by
  have q := table_mem m
  have w := m.omega_mem
  have z := natZ_mem m 0
  have f : Fn D (width D) := by unfold width Heights.fst num; model
  have g : Fn D (item D) := by unfold item Heights.snd num; model
  have r : Fn D (viewAt D S) := by unfold viewAt; model
  unfold notes mark valueAt gameRank
  apply Tm.graphOn' m (Tm.const w)
  apply score_term m a
  · apply (gaps_fn m a).use
    apply desk_tm m d a h
    · exact f.use (Tm.var _)
    exact r.use (Tm.var _)
  exact Tm.var _

end
end VerificationMaster.Goldberg
