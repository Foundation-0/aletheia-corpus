import Goldberg.Board

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

def Edge (D P c S r t H : Z) :=
  moment D t = insert (moment D r) (moment D r) ∧
  Transition D P c (context D S r) (moment D r) (live D P t) (context D S t) H

def MovesTo (D I P c S r t : Z) := Board D I P c S r → ∃ H ∈ D, Edge D P c S r t H
def Remains (D I P c S r a : Z) := Board D I P c S r ∧ a ∈ live D P r

theorem relations (m : ModelsZF D) (i : I ∈ D) (p : P ∈ D) (d : c ∈ D) (s : S ∈ D) :
    Pred₂ D (MovesTo D I P c S) ∧ Pred₂ D (Remains D I P c S) := by
  have z := m.empty
  have o := m.omega_mem
  have h := cantor_mem m
  have u := natZ_mem m 0
  have v := natZ_mem m 1
  have w := natZ_mem m 2
  have x := table_mem m
  have f := context_fn m s
  have g := live_fn m p
  have j := moment_fn m
  have y : Fn D (root D) := col_fn m u
  have b := board_pred m i p d s
  constructor
  · unfold MovesTo Edge Transition Lip Delayed Prefix kid root col num
    uniform
  unfold Remains
  uniform

def OnRun (D P c S q i H : Z) := Edge D P c S (ev q i) (ev q (insert i i)) H

theorem run_pred (m : ModelsZF D) (p : P ∈ D) (d : c ∈ D) (s : S ∈ D) (r : q ∈ D) :
    Pred₂ D (OnRun D P c S q) := by
  have z := m.empty
  have o := m.omega_mem
  have h := cantor_mem m
  have u := natZ_mem m 0
  have v := natZ_mem m 1
  have w := natZ_mem m 2
  have x := table_mem m
  have f := context_fn m s
  have g := live_fn m p
  have j := moment_fn m
  unfold OnRun Edge Transition Lip Delayed Prefix kid root col num
  uniform

theorem replies (m : ModelsZF D) (ad : AD D) (s : Dense D S) (d : c ∈ D)
    (p : Cuts.CodesCuts D I P) (h : r ∈ Cantor D) (k : A ∈ powers D I) :
    ∃ t ∈ Cantor D, MovesTo D I P c S r t ∧
      ((∀ a ∈ I, Remains D I P c S t a ↔ Remains D I P c S r a ∧ a ∈ A) ∨
       (∀ a ∈ I, Remains D I P c S t a ↔ Remains D I P c S r a ∧ a ∉ A)) := by
  by_cases j : Board D I P c S r
  · have f := (context_fn m s.1).val (mem_powers.mp h).1
    obtain ⟨T,b,G,g,u,v,⟨H,l,o⟩,e⟩ := progress m ad d p j.1 j.2.1 f j.2.2.1 j.2.2.2 k
    have n : insert (moment D r) (moment D r) ∈ omegaZ := by
      obtain ⟨k,x⟩ := omegaZ_cases j.1
      rw [← x,← natZ_step]; exact natZ_in_omega _
    obtain ⟨t,a,w,w',e',b'⟩ := code_board m s p n b g u v
    refine ⟨t,a,fun _ => ⟨H,l,b',?_⟩,?_⟩
    · rwa [w',e']
    simp only [Remains,w,j,true_and,w']
    exact e
  exact ⟨_,h,fun u => (j u).elim,.inl (by intro a _; simp [Remains,j])⟩

end
end VerificationMaster.Goldberg
