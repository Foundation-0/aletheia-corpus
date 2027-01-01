import Goldberg.Horizon

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


def thread (D F i : Z) := omegaZ.sep fun j =>
  ∃ l ∈ omegaZ, ∀ n ∈ omegaZ, l ∈ n → ∀ q ∈ D, Approx D F n q → j ∈ ev q i

theorem thread_fn (m : ModelsZF D) (f : F ∈ D) : Fn D (thread D F) := by
  have o := m.omega_mem
  have c := cantor_mem m
  have z := m.empty
  unfold thread Approx Search.Code.Succ
  model

theorem thread_real (m : ModelsZF D) (f : F ∈ D) (h : i ∈ omegaZ) :
    thread D F i ∈ Cantor D :=
  mem_powers.mpr ⟨(thread_fn m f).val (m.trans _ m.omega_mem h),sep_subset⟩

theorem read (m : ModelsZF D) (h : Cascade D F) {i j n : ℕ}
    (q' : Approx D F (natZ n) q) (r : horizon i j ≤ n) :
    natZ j ∈ thread D F (natZ i) ↔ natZ j ∈ ev q (natZ i) := by
  constructor
  · intro e
    obtain ⟨_,l,d,g⟩ := mem_sep.mp e
    obtain ⟨l,rfl⟩ := omegaZ_cases d
    obtain ⟨p,v,a⟩ := approximation m h (max (l+1) n)
    exact (same_bit h a q' _ _ (by omega) r).mp
      (g _ (natZ_in_omega _) (natZ_lt.mpr (by omega)) _ v a)
  · intro e
    refine mem_sep.mpr ⟨natZ_in_omega _,_,natZ_in_omega n,?_⟩
    intro l d v p _ a
    obtain ⟨l,rfl⟩ := omegaZ_cases d
    exact (same_bit h q' a _ _ r (le_trans r (Nat.le_of_lt (natZ_lt.mp v)))).mp e

theorem recursive (m : ModelsZF D) (f : F ∈ D) (h : Cascade D F) (i : ℕ) :
    thread D F (natZ i) = ev (ev F (natZ i)) (thread D F (natZ (i+1))) := by
  have a := natZ_in_omega i
  have b := natZ_in_omega (i+1)
  have d := (h _ a).1
  have u := thread_real m f b
  ext t
  by_cases t' : t ∈ omegaZ
  · obtain ⟨j,rfl⟩ := omegaZ_cases t'
    let n := horizon (i+1) j
    obtain ⟨q,_,r⟩ := approximation m h n
    have e : horizon i j ≤ n := by unfold n horizon; omega
    have k : i < n := by unfold n horizon; omega
    rw [read m h r e,step r k]
    apply d.2 _ (r.1 _ b) _ u _ (natZ_in_omega (j+1)) _ _ (natZ_lt.mpr (Nat.lt_succ_self j))
    intro z s
    obtain ⟨l,w,rfl⟩ := natZ_cases s
    exact (read m h r (show horizon (i+1) l ≤ n by unfold n horizon; omega)).symm
  exact iff_of_false (fun e => t' (mem_sep.mp e).1)
    (fun e => t' ((mem_powers.mp (value d.1 u)).2 e))

theorem cascade (m : ModelsZF D) (f : F ∈ D) (h : Cascade D F) :
    ∃ Q ∈ D, IsFunc omegaZ (Cantor D) Q ∧ ∀ n : ℕ,
      ev Q (natZ n) = ev (ev F (natZ n)) (ev Q (natZ (n+1))) := by
  refine ⟨_,graph_mem m m.omega_mem (thread_fn m f),graph_fn (fun _ d => thread_real m f d),?_⟩
  intro n
  rw [ev_graph (natZ_in_omega _),ev_graph (natZ_in_omega _)]
  exact recursive m f h n

end
end VerificationMaster.Goldberg
