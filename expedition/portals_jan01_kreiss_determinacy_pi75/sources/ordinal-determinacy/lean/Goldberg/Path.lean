import Goldberg.Universal

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

def bitAt (D n b i : Z) := ∃ k ∈ omegaZ, plus D n i k ∧ k ∈ b

def root (D σ : Z) := col D (natZ 0) σ

def kid (D σ : Z) (r : Prop) := if r then col D (natZ 1) σ else col D (natZ 2) σ

def Follow (D P σ n b a Q : Z) :=
  (∀ i ∈ omegaZ, ev Q i ∈ Cantor D) ∧ ev Q (natZ 0) = σ ∧
  ∀ i ∈ omegaZ, ev Q (insert i i) = kid D (ev Q i) (bitAt D n b i) ∧
    (bitAt D n b i ↔ a ∈ ev P (root D (ev Q i)))

def Walk (D P σ n b a : Z) := ∃ Q ∈ D, Follow D P σ n b a Q

def Miss (D I P σ b : Z) := ¬ ∃ a ∈ I, Walk D P σ (natZ 0) b a

theorem bit_nat (m : ModelsZF D) (k i : ℕ) :
    bitAt D (natZ k) b (natZ i) ↔ natZ (k+i) ∈ b := by
  simp only [bitAt,plus_nat m]
  exact ⟨by rintro ⟨_,_,rfl,h⟩; exact h,fun h => ⟨_,natZ_in_omega _,rfl,h⟩⟩

theorem follow_at (m : ModelsZF D) {k : ℕ} (f : Follow D P σ (natZ k) b a Q) (i : ℕ) :
    ev Q (natZ (i+1)) = kid D (ev Q (natZ i)) (natZ (k+i) ∈ b) ∧
    (natZ (k+i) ∈ b ↔ a ∈ ev P (root D (ev Q (natZ i)))) := by
  rw [natZ_step,← bit_nat m]
  exact f.2.2 _ (natZ_in_omega _)

theorem path_unique (m : ModelsZF D) (h : b ∈ Cantor D) (g : c ∈ Cantor D)
    (x : Walk D P σ (natZ 0) b a) (y : Walk D P σ (natZ 0) c a) : b = c := by
  obtain ⟨Q,_,f⟩ := x
  obtain ⟨R,_,t⟩ := y
  have e (i : ℕ) (l : ev Q (natZ i) = ev R (natZ i)) : natZ i ∈ b ↔ natZ i ∈ c := by
    simpa only [Nat.zero_add,l] using
      ((follow_at m f i).2.trans (by rw [l]; exact (follow_at m t i).2.symm :
        a ∈ ev P (root D (ev Q (natZ i))) ↔ natZ (0+i) ∈ c))
  ext j
  by_cases u : j ∈ omegaZ
  · obtain ⟨i,rfl⟩ := omegaZ_cases u
    clear u
    apply e
    induction i with
    | zero => exact f.2.1.trans t.2.1.symm
    | succ i ih => rw [(follow_at m f i).1,(follow_at m t i).1,Nat.zero_add,e i ih,ih]
  exact iff_of_false (fun r => u ((mem_powers.mp h).2 r)) (fun r => u ((mem_powers.mp g).2 r))

theorem walk_pred (m : ModelsZF D) (p : P ∈ D) (d : σ ∈ D) (r : n ∈ D) :
    Pred₂ D (Walk D P σ n) := by
  have z := m.empty
  have o := m.omega_mem
  have h := cantor_mem m
  have u := natZ_mem m 0
  have v := natZ_mem m 1
  have w := natZ_mem m 2
  have x := table_mem m
  unfold Walk Follow kid bitAt plus root col num
  uniform

theorem miss_pred (m : ModelsZF D) (p : P ∈ D) (i : I ∈ D) :
    Pred₂ D (Miss D I P) := by
  have z := m.empty
  have o := m.omega_mem
  have h := cantor_mem m
  have u := natZ_mem m 0
  have v := natZ_mem m 1
  have w := natZ_mem m 2
  have x := table_mem m
  unfold Miss Walk Follow kid bitAt plus root col num
  uniform

end
end VerificationMaster.Goldberg
