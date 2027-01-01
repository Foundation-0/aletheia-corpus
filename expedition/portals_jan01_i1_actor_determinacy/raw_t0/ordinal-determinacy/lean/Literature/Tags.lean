import Literature.Opponent
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
open Game
namespace CodesAD
variable {n : Z}


def triple (D n x y : Z) := joinReal D (graphOn omegaZ fun i =>
  if i = natZ 0 then n else if i = natZ 1 then x else y)

theorem triple_old (m : ModelsZF D) (hn : n ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    triple D n x y ∈ Cantor D := by
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  apply join_real m
  apply graph_mem m m.omega_mem
  model

theorem triple_fn (m : ModelsZF D) (hn : n ∈ D) :
    Fn D (fun z => triple D n (left z) (right z)) := by
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  have c := table_mem m
  have w := m.omega_mem
  have u := m.empty
  unfold triple joinReal num left right
  model

theorem find_cols (m : ModelsZF D) (hn : n ∈ Cantor D) (hx : x ∈ Cantor D) (hy : y ∈ Cantor D) :
    col D (natZ 0) (triple D n x y) = n ∧ col D (natZ 1) (triple D n x y) = x ∧
      col D (natZ 2) (triple D n x y) = y := by
  let F := graphOn omegaZ fun i => if i = natZ 0 then n else if i = natZ 1 then x else y
  have a : ev F (natZ 0) = n := by simp [F,ev_graph (natZ_in_omega _)]
  have b : ev F (natZ 1) = x := by simp [F,ev_graph (natZ_in_omega _),natZ_inj]
  have c : ev F (natZ 2) = y := by simp [F,ev_graph (natZ_in_omega _),natZ_inj]
  exact ⟨(unjoin m (natZ_in_omega _) (a.symm ▸ hn)).trans a,
    (unjoin m (natZ_in_omega _) (b.symm ▸ hx)).trans b,
    (unjoin m (natZ_in_omega _) (c.symm ▸ hy)).trans c⟩

theorem tag_real (m : ModelsZF D) (n : ℕ) : natZ n ∈ Cantor D :=
  mem_powers.mpr ⟨natZ_mem m n,(show omegaZ.IsOrdinal from isOrdinal_toZFSet _).subset_of_mem
    (natZ_in_omega _)⟩

def link (D n x y : Z) := triple D n (left (pair x y)) (right (pair x y))

theorem links (m : ModelsZF D) (n : ℕ) (hx : x ∈ Cantor D) (hy : y ∈ Cantor D) :
    link D (natZ n) x y ∈ Cantor D ∧ col D (natZ 0) (link D (natZ n) x y) = natZ n ∧
    col D (natZ 1) (link D (natZ n) x y) = x ∧ col D (natZ 2) (link D (natZ n) x y) = y := by
  rw [link,left_pair,right_pair]
  exact ⟨triple_old m (natZ_mem m n) (mem_powers.mp hx).1 (mem_powers.mp hy).1,
    find_cols m (tag_real m n) hx hy⟩

end CodesAD

end
end UniversalDet.Literature
