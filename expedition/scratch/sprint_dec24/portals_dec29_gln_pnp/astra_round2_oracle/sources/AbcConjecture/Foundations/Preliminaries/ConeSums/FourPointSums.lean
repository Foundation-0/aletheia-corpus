module

public import AbcConjecture.Foundations.HadamardValuedLattices.ConeOpposite

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.HCone
variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {n n' m m' x y : X}

theorem Par.box_box_comm (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (nx : Par n n' x) (ny : Par n n' y)
    (mx : Par m m' x) (my : Par m m' y) (mn : Par m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← Par.assoc hm (Par.box hm mx mn) my, box_comm (x ⊞₂ n), ← Par.assoc hn ny nx, box_comm y,
    Par.assoc hm (Par.box hm mx my) mn]

theorem Par.box_box_cancel (hn : n ⊞₂ n' = 0) (nx : Par n n' x) (ny : Par n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (box_comm _ _).trans hn
  rw [Par.box_box_comm hn hn' nx ny nx.symm ny.symm (par_self hn).symm, hn, box_zero]

theorem Par.inner_box_box₂ (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (nx : Par n n' x) (ny : Par n n' y)
    (nm : Par n n' m) (mx : Par m m' x) (my : Par m m' y) (mn : Par m m' n) :
    ip (x ⊞₂ n) (y ⊞₂ m) = ip x y + ip n y + (ip x m + ip n m) := by
  rw [Par.inner_box_of_parallel hm my (Par.box hm mx mn), coneInner_comm _ y, coneInner_comm _ m, Par.inner_box_of_parallel hn nx ny, Par.inner_box_of_parallel hn nx nm,
    coneInner_comm y, coneInner_comm y, coneInner_comm m, coneInner_comm m]

end AbcFoundations.HCone
