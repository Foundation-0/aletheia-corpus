import Goldberg.Frames

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

def live (D P r : Z) := ev P (col D (natZ 0) r)
def moment (D r : Z) := col D (natZ 1) r
def context (D S r : Z) := readFrame D S (col D (natZ 2) r)

def Board (D I P c S r : Z) :=
  moment D r ∈ omegaZ ∧ live D P r ∈ powers D I ∧
  Lip D (context D S r) ∧ Safe D P c (live D P r) (context D S r) (moment D r)

theorem live_fn (m : ModelsZF D) (p : P ∈ D) : Fn D (live D P) := by
  have l := col_fn m (natZ_mem m 0)
  unfold live
  model

theorem moment_fn (m : ModelsZF D) : Fn D (moment D) := col_fn m (natZ_mem m 1)

theorem context_fn (m : ModelsZF D) (s : S ∈ D) : Fn D (context D S) := by
  have l := col_fn m (natZ_mem m 2)
  have f := frame_fn m s
  unfold context
  apply f.use
  apply l.use
  model

theorem code_board (m : ModelsZF D) (s : Dense D S) (p : Cuts.CodesCuts D I P)
    (n' : n ∈ omegaZ) (b : B ∈ powers D I) (f : F ∈ D) (u : Lip D F)
    (w : Safe D P c B F n) :
    ∃ r ∈ Cantor D, Board D I P c S r ∧ live D P r = B ∧ context D S r = F ∧ moment D r = n := by
  obtain ⟨x,a,e⟩ := im_iff.mp (p.2.2 b)
  obtain ⟨k,rfl⟩ := omegaZ_cases n'
  have j := tag_real m k
  have t := snapshot_real m s.1 f
  obtain ⟨l,g,h⟩ := find_cols m a j t
  refine ⟨_,triple_old m (mem_powers.mp a).1 (natZ_mem m k) (mem_powers.mp t).1,?_⟩
  unfold Board live context moment
  rw [l,g,h,e,recover m s f u]
  exact ⟨⟨n',b,u,w⟩,rfl,rfl,rfl⟩

theorem initial (m : ModelsZF D) (s : Dense D S) (p : Cuts.CodesCuts D I P) (i : I ∈ D)
    (q : Defeats D I P c) :
    ∃ r ∈ Cantor D, Board D I P c S r ∧ live D P r = I := by
  let F := graphOn (Cantor D) fun x => x
  have f : F ∈ D := graph_mem m (cantor_mem m) (by model)
  have l : Lip D F := by
    refine ⟨graph_fn fun _ h => h,?_⟩
    intro x a y b j u v
    rwa [ev_graph a,ev_graph b]
  have w : Safe D P c I F (natZ 0) := by
    intro σ u a v h
    rw [ev_graph u] at h
    exact q.2.2 _ u ⟨_,v,h⟩
  obtain ⟨r,h,a,b,_⟩ := code_board m s p (natZ_in_omega _) (mem_powers.mpr ⟨i,fun _ h => h⟩) f l w
  exact ⟨_,h,a,b⟩

theorem board_pred (m : ModelsZF D) (i : I ∈ D) (p : P ∈ D) (d : c ∈ D) (s : S ∈ D) :
    Pred D (Board D I P c S) := by
  have z := m.empty
  have o := m.omega_mem
  have h := cantor_mem m
  have u := natZ_mem m 0
  have v := natZ_mem m 1
  have w := natZ_mem m 2
  have x := table_mem m
  have a := m.power _ i
  have f := context_fn m s
  have g := live_fn m p
  have j := moment_fn m
  unfold Board Lip Prefix Safe Walk Follow kid bitAt plus root col num
  uniform

end
end VerificationMaster.Goldberg
