import Literature.History
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}
open Game CodesAD
variable {n' m' : ℕ}


theorem bound (h : ∀ n : ℕ, Step D (ev Q (natZ n)) (ev Q (natZ (n+1)))) (n : ℕ) :
    natZ n ⊆ roundsPlayed D (ev Q (natZ n)) := by
  induction n with
  | zero => intro i v; simp [natZ] at v
  | succ n ih =>
    rw [(h n).1]
    intro i e
    obtain ⟨k,a,rfl⟩ := natZ_cases e
    obtain ⟨l,z⟩ := omegaZ_cases (count D (ev Q (natZ n)))
    rw [← z,← natZ_step]
    rw [← z] at ih
    have b : n ≤ l := by
      by_contra! c
      exact mem_irrefl _ (ih (natZ_lt.mpr c))
    exact natZ_lt.mpr (by omega)

theorem agrees (h : ∀ n : ℕ, Step D (ev Q (natZ n)) (ev Q (natZ (n+1)))) {k n : ℕ}
    (e : k ≤ n) : row D (ev Q (natZ (n+1))) (natZ k) =
      row D (ev Q (natZ (k+1))) (natZ k) := by
  induction e with
  | refl => rfl
  | @step l e ih => exact ((h (l+1)).2 _ (bound h (l+1) (natZ_lt.mpr (Nat.lt_succ_of_le e)))).trans ih

def play (D Q i : Z) := row D (ev Q (insert i i)) i

theorem play_fn (m : ModelsZF D) (q : Q ∈ D) : Fn D (play D Q) := by
  have zero := m.empty
  have v := m.omega_mem
  have j := natZ_mem m 1
  have u := table_mem m
  unfold play row col num
  uniform

theorem outcome (m : ModelsZF D) (d : Q ∈ D) (q : IsFunc omegaZ (Cantor D) Q)
    (h : ∀ n : ℕ, Step D (ev Q (natZ n)) (ev Q (natZ (n+1))) ∧
      present D P G (ev Q (natZ n)) a) :
    ∃ Z' ∈ D, IsFunc omegaZ (Cantor D) Z' ∧ ∀ i ∈ omegaZ, Keeps P G a (ev Z') i := by
  have s (n) := (h n).1
  let F := graphOn omegaZ (play D Q)
  refine ⟨F,graph_mem (q := play D Q) m m.omega_mem (play_fn m d),graph_fn ?_,?_⟩
  · intro i b
    obtain ⟨n,rfl⟩ := omegaZ_cases b
    rw [play,← natZ_step]
    exact row_in m (value q (natZ_in_omega _)) (natZ_in_omega _)
  intro i b
  obtain ⟨n,rfl⟩ := omegaZ_cases b
  have e : ∀ j ∈ insert (natZ n) (natZ n), ev F j = row D (ev Q (natZ (n+1))) j := by
    intro j z
    rw [← natZ_step] at z
    obtain ⟨k,v,rfl⟩ := natZ_cases z
    unfold F
    rw [ev_graph (natZ_in_omega _),play,← natZ_step]
    exact (agrees s (Nat.le_of_lt_succ v)).symm
  exact (keeps_eq (natZ_in_omega n) e).mpr ((h (n+1)).2 _ (bound s _ (natZ_lt.mpr (Nat.lt_succ_self n))))

end Cuts
end
end UniversalDet.Literature
