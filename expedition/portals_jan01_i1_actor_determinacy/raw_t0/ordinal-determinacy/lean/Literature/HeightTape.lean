import Literature.HeightTracks
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


def move (D x y R i j : Z) :=
  if pair i j ∈ R then firstIn (Replies D x y R i j) else omegaZ

def tape (D x y R a j F n : Z) :=
  if fst D n = natZ 0 then (if snd D n = natZ 0 then a else j)
  else if fst D n = natZ 1 then ev F (snd D n)
  else move D x y R (fst D (snd D n)) (snd D (snd D n))

def safe (K z : Z) := if z ∈ K then z else omegaZ

theorem tape_fn (m : ModelsZF D) (k : K ∈ D) (d : x ∈ D) (e : y ∈ D)
    (r : R ∈ D) (p : a ∈ D) (q : j ∈ D) (f : F ∈ D) :
    Fn D (fun n => safe K (tape D x y R a j F n)) := by
  have w := m.omega_mem
  have n := table_mem m
  have z := m.empty
  have g := natZ_mem m 0
  have o := natZ_mem m 1
  have h : Fn D (fst D) := by unfold fst num; model
  have l : Fn D (snd D) := by unfold snd num; model
  have b : Fn D (tape D x y R a j F) := by
    unfold tape
    unfold move firstIn Replies Step Child Node num
    model
  unfold safe
  model

theorem answer_valid (s : i ∈ omegaZ) (t : j ∈ omegaZ) (h : Simulation D x y R) :
    (move D x y R i j ∈ omegaZ ↔ pair i j ∈ R) ∧
    (pair i j ∈ R → Step D x y R i j (move D x y R i j)) := by
  unfold move
  split
  · rename_i e
    exact ⟨iff_of_true (response s t h e).2 e,fun _ => (response s t h e).1⟩
  · rename_i e
    exact ⟨iff_of_false (mem_irrefl _) e,fun f => (e f).elim⟩

end Heights
end
end UniversalDet.Literature
