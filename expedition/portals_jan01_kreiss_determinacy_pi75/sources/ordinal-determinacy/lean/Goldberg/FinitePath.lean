import Goldberg.DecoderEdges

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
open CodesAD
variable {n : Z}

def Route (D P i x q n : Z) :=
  col D n q = x ∧ i ∈ terminals D P (col D (natZ 0) q) ∧
  ∀ j ∈ omegaZ, j ∈ n → col D j q ∈ edges D P (col D (insert j j) q)

def Reachable (D P i x : Z) :=
  ∃ q ∈ Cantor D, ∃ n ∈ omegaZ, Route D P i x q n

theorem stop_reached (m : ModelsZF D) (t : x ∈ Cantor D) (v : i ∈ terminals D P x) :
    Reachable D P i x := by
  have h := (mem_powers.mp t).1
  have j := find_cols m t t t
  exact ⟨_,triple_old m h h h,_,natZ_in_omega 0,j.1,by rwa [j.1],by simp [natZ]⟩

theorem reached_step (m : ModelsZF D) (t : x ∈ Cantor D) (v : y ∈ edges D P x)
    (u : Reachable D P i y) : Reachable D P i x := by
  obtain ⟨q,a,_,b,e,l,r⟩ := u
  obtain ⟨n,rfl⟩ := omegaZ_cases b
  let f := fun j => if j = natZ (n+1) then x else col D j q
  let Q := graphOn omegaZ f
  have w := table_mem m
  have s := m.omega_mem
  have h := (mem_powers.mp t).1
  have j := (mem_powers.mp a).1
  have d := natZ_mem m (n+1)
  have k : Q ∈ D := graph_mem m m.omega_mem (by unfold f col num; model)
  have z (p : ℕ) : col D (natZ p) (joinReal D Q) = f (natZ p) := by
    have r : ev Q (natZ p) = f (natZ p) := ev_graph (natZ_in_omega _)
    have c : ev Q (natZ p) ∈ Cantor D := by
      rw [r]
      unfold f
      split
      · exact t
      exact col_mem m p a
    exact (unjoin m (natZ_in_omega _) c).trans r
  have small (p : ℕ) (b' : p ≤ n) :
      col D (natZ p) (joinReal D Q) = col D (natZ p) q := by
    rw [z]
    simp [f,natZ_inj,show p ≠ n+1 by omega]
  refine ⟨_,join_real m k,_,natZ_in_omega (n+1),by simp [z,f],?_,?_⟩
  · rwa [small 0 (Nat.zero_le _)]
  intro i m' o
  obtain ⟨p,d',rfl⟩ := natZ_cases o
  rw [← natZ_step,small p (by omega)]
  by_cases t' : p = n
  · subst p
    rw [e,z]
    simpa [f] using v
  rw [small (p+1) (by omega),natZ_step]
  exact r _ m' (natZ_lt.mpr (by omega))

theorem reached_old (m : ModelsZF D) (p : P ∈ D) (j : i ∈ D) :
    (Cantor D).sep (Reachable D P i) ∈ powers D (Cantor D) := by
  have o := m.omega_mem
  have c := cantor_mem m
  have l := natZ_mem m 0
  have z := m.empty
  have q := table_mem m
  have t := terminals_fn m p
  have g := next_fn m p
  refine mem_powers.mpr ⟨Rel.sep m c ?_,sep_subset⟩
  unfold Reachable Route col num
  generalize terminals D P = t' at t ⊢
  generalize edges D P = g' at g ⊢
  uniform

end
end VerificationMaster.Goldberg
