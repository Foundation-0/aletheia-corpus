import Ising.Shared.HighField.Virial.ControlsEval

/-!
# The scalar block equation, low orders: the cubic lattice and the tree `T₆` (stage K7)

Both host graphs are Cayley graphs with six generators `±e_d`, resp. `a^{±1}, b^{±1}, c^{±1}`:
the neighbours of `x` are the six points `x + s`, resp. `x s`.  The finite facts needed for the
general evaluation (`blockEq_ctrl_blockSum_one/two/three`) are decided by kernel evaluation on
the generators: they are pairwise distinct, none is trivial, no product of two generators is a
generator (no triangles), and the number of closed walks of length four at the root is `90` in
`ℤ³` and `66` in `T₆`.  Hence

* `S_{2}` and `S_{3}` agree on the two graphs, and
* `S_{4,ℤ³} - S_{4,T₆} = 3 · 24 (β - 1)⁴ = 72 (β - 1)⁴`.

This file deliberately does not open the classical instances: all `Decidable` instances involved
are the computable ones, as required by `decide`.
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ## Generators and neighbourhoods (computable part) -/

/-- The six lattice steps `±e_d`. -/
def blockEq_ctrl_cubicStep (s : Fin 3 × Bool) : Site :=
  if s.2 then unitVec s.1 else -unitVec s.1

/-- The six neighbours of a lattice site. -/
def blockEq_ctrl_cubicNbr (x : Site) : Finset Site :=
  Finset.univ.image fun s : Fin 3 × Bool ↦ x + blockEq_ctrl_cubicStep s

/-- The six generators `a^{±1}, b^{±1}, c^{±1}` of the free group. -/
def blockEq_ctrl_treeStep (s : Fin 3 × Bool) : FreeGroup (Fin 3) :=
  if s.2 then FreeGroup.of s.1 else (FreeGroup.of s.1)⁻¹

/-- The six neighbours of a vertex of the tree `T₆`. -/
def blockEq_ctrl_treeNbr (x : FreeGroup (Fin 3)) : Finset (FreeGroup (Fin 3)) :=
  Finset.univ.image fun s : Fin 3 × Bool ↦ x * blockEq_ctrl_treeStep s

/-- The six lattice steps are pairwise distinct. -/
theorem blockEq_ctrl_cubicStep_inj :
    ∀ s s' : Fin 3 × Bool, blockEq_ctrl_cubicStep s = blockEq_ctrl_cubicStep s' → s = s' := by
  decide +kernel

/-- No lattice step is zero. -/
theorem blockEq_ctrl_cubicStep_ne_zero : ∀ s : Fin 3 × Bool, blockEq_ctrl_cubicStep s ≠ 0 := by
  decide +kernel

/-- The sum of two lattice steps is not a lattice step (no triangles). -/
theorem blockEq_ctrl_cubicStep_add :
    ∀ s₁ s₂ s₃ : Fin 3 × Bool,
      blockEq_ctrl_cubicStep s₁ + blockEq_ctrl_cubicStep s₂ ≠ blockEq_ctrl_cubicStep s₃ := by
  decide +kernel

/-- The cubic lattice has `90` closed walks of length four at the origin. -/
theorem blockEq_ctrl_cubic_walks :
    ∑ a ∈ blockEq_ctrl_cubicNbr 0, ∑ b ∈ blockEq_ctrl_cubicNbr a,
      (blockEq_ctrl_cubicNbr b ∩ blockEq_ctrl_cubicNbr 0).card = 90 := by
  decide +kernel

/-- The six generators are pairwise distinct. -/
theorem blockEq_ctrl_treeStep_inj :
    ∀ s s' : Fin 3 × Bool, blockEq_ctrl_treeStep s = blockEq_ctrl_treeStep s' → s = s' := by
  decide +kernel

/-- No generator is trivial. -/
theorem blockEq_ctrl_treeStep_ne_one : ∀ s : Fin 3 × Bool, blockEq_ctrl_treeStep s ≠ 1 := by
  decide +kernel

/-- The product of two generators is not a generator (no triangles). -/
theorem blockEq_ctrl_treeStep_mul :
    ∀ s₁ s₂ s₃ : Fin 3 × Bool,
      blockEq_ctrl_treeStep s₁ * blockEq_ctrl_treeStep s₂ ≠ blockEq_ctrl_treeStep s₃ := by
  decide +kernel

/-- The tree `T₆` has `66` closed walks of length four at the root. -/
theorem blockEq_ctrl_tree_walks :
    ∑ a ∈ blockEq_ctrl_treeNbr 1, ∑ b ∈ blockEq_ctrl_treeNbr a,
      (blockEq_ctrl_treeNbr b ∩ blockEq_ctrl_treeNbr 1).card = 66 := by
  decide +kernel

/-! ## The cubic lattice -/

/-- The neighbour finsets describe adjacency in the cubic lattice. -/
theorem blockEq_ctrl_cubic_mem (x y : Site) :
    y ∈ blockEq_ctrl_cubicNbr x ↔ blockRed_cubicGraph.Adj x y := by
  rw [blockEq_local_cubic_adj]
  unfold blockEq_ctrl_cubicNbr
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨d, b⟩, -, rfl⟩
    refine ⟨fun h ↦ blockEq_ctrl_cubicStep_ne_zero (d, b) (by simpa using h.symm), ?_⟩
    cases b
    · exact Or.inr ⟨d, by simp [blockEq_ctrl_cubicStep]⟩
    · exact Or.inl ⟨d, by simp [blockEq_ctrl_cubicStep]⟩
  · rintro ⟨-, ⟨d, rfl⟩ | ⟨d, rfl⟩⟩
    · exact ⟨(d, true), Finset.mem_univ _, by simp [blockEq_ctrl_cubicStep]⟩
    · exact ⟨(d, false), Finset.mem_univ _, by simp [blockEq_ctrl_cubicStep]⟩

/-- The cubic lattice is 6-regular. -/
theorem blockEq_ctrl_cubic_card (x : Site) : (blockEq_ctrl_cubicNbr x).card = 6 := by
  unfold blockEq_ctrl_cubicNbr
  rw [Finset.card_image_of_injective _ fun s s' h ↦
    blockEq_ctrl_cubicStep_inj s s' (add_left_cancel h)]
  rfl

/-- The cubic lattice has no triangles. -/
theorem blockEq_ctrl_cubic_triangleFree (x y z : Site) (hxy : blockRed_cubicGraph.Adj x y)
    (hyz : blockRed_cubicGraph.Adj y z) : ¬blockRed_cubicGraph.Adj x z := by
  intro hxz
  rw [← blockEq_ctrl_cubic_mem] at hxy hyz hxz
  unfold blockEq_ctrl_cubicNbr at hxy hyz hxz
  rw [Finset.mem_image] at hxy hyz hxz
  obtain ⟨s₁, -, rfl⟩ := hxy
  obtain ⟨s₂, -, rfl⟩ := hyz
  obtain ⟨s₃, -, h⟩ := hxz
  refine blockEq_ctrl_cubicStep_add s₁ s₂ s₃ ?_
  rw [add_assoc] at h
  exact (add_left_cancel h).symm

/-! ## The tree `T₆` -/

/-- The neighbour finsets describe adjacency in the tree `T₆`. -/
theorem blockEq_ctrl_tree_mem (x y : FreeGroup (Fin 3)) :
    y ∈ blockEq_ctrl_treeNbr x ↔ blockRed_treeGraph.Adj x y := by
  rw [blockEq_local_tree_adj]
  unfold blockEq_ctrl_treeNbr
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, b⟩, -, rfl⟩
    refine ⟨fun h ↦ blockEq_ctrl_treeStep_ne_one (i, b) (by simpa using h.symm), ?_⟩
    cases b
    · exact Or.inr ⟨i, by simp [blockEq_ctrl_treeStep]⟩
    · exact Or.inl ⟨i, by simp [blockEq_ctrl_treeStep]⟩
  · rintro ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    · exact ⟨(i, true), Finset.mem_univ _, by simp [blockEq_ctrl_treeStep]⟩
    · exact ⟨(i, false), Finset.mem_univ _, by simp [blockEq_ctrl_treeStep]⟩

/-- The tree `T₆` is 6-regular. -/
theorem blockEq_ctrl_tree_card (x : FreeGroup (Fin 3)) : (blockEq_ctrl_treeNbr x).card = 6 := by
  unfold blockEq_ctrl_treeNbr
  rw [Finset.card_image_of_injective _ fun s s' h ↦
    blockEq_ctrl_treeStep_inj s s' (mul_left_cancel h)]
  rfl

/-- The tree `T₆` has no triangles. -/
theorem blockEq_ctrl_tree_triangleFree (x y z : FreeGroup (Fin 3))
    (hxy : blockRed_treeGraph.Adj x y) (hyz : blockRed_treeGraph.Adj y z) :
    ¬blockRed_treeGraph.Adj x z := by
  intro hxz
  rw [← blockEq_ctrl_tree_mem] at hxy hyz hxz
  unfold blockEq_ctrl_treeNbr at hxy hyz hxz
  rw [Finset.mem_image] at hxy hyz hxz
  obtain ⟨s₁, -, rfl⟩ := hxy
  obtain ⟨s₂, -, rfl⟩ := hyz
  obtain ⟨s₃, -, h⟩ := hxz
  refine blockEq_ctrl_treeStep_mul s₁ s₂ s₃ ?_
  rw [mul_assoc] at h
  exact (mul_left_cancel h).symm

/-! ## The block sums of the two host graphs -/

/-- `S_{2,ℤ³} = -1 + 6(β - 1)`. -/
theorem blockEq_ctrl_cubic_one (β : ℝ) :
    blockRed_blockSum blockRed_cubicGraph 0 β 1 = -1 + 6 * (β - 1) :=
  blockEq_ctrl_blockSum_one _ β _ blockEq_ctrl_cubic_mem blockEq_ctrl_cubic_card 0

/-- `S_{2,T₆} = -1 + 6(β - 1)`. -/
theorem blockEq_ctrl_tree_one (β : ℝ) :
    blockRed_blockSum blockRed_treeGraph 1 β 1 = -1 + 6 * (β - 1) :=
  blockEq_ctrl_blockSum_one _ β _ blockEq_ctrl_tree_mem blockEq_ctrl_tree_card 1

/-- `S_{3,ℤ³} = -1 - 18(β - 1)²`. -/
theorem blockEq_ctrl_cubic_two (β : ℝ) :
    blockRed_blockSum blockRed_cubicGraph 0 β 2 = -1 - 18 * (β - 1) ^ 2 :=
  blockEq_ctrl_blockSum_two _ β _ blockEq_ctrl_cubic_mem blockEq_ctrl_cubic_card
    blockEq_ctrl_cubic_triangleFree 0

/-- `S_{3,T₆} = -1 - 18(β - 1)²`. -/
theorem blockEq_ctrl_tree_two (β : ℝ) :
    blockRed_blockSum blockRed_treeGraph 1 β 2 = -1 - 18 * (β - 1) ^ 2 :=
  blockEq_ctrl_blockSum_two _ β _ blockEq_ctrl_tree_mem blockEq_ctrl_tree_card
    blockEq_ctrl_tree_triangleFree 1

/-- `S_{4,ℤ³} = -2 + 36u² + 120u³ + 72u⁴`, `u = β - 1`. -/
theorem blockEq_ctrl_cubic_three (β : ℝ) :
    blockRed_blockSum blockRed_cubicGraph 0 β 3 =
      -2 + 36 * (β - 1) ^ 2 + 120 * (β - 1) ^ 3 + 72 * (β - 1) ^ 4 := by
  rw [blockEq_ctrl_blockSum_three _ β _ blockEq_ctrl_cubic_mem blockEq_ctrl_cubic_card
    blockEq_ctrl_cubic_triangleFree 0 90 blockEq_ctrl_cubic_walks]
  push_cast
  ring

/-- `S_{4,T₆} = -2 + 36u² + 120u³`, `u = β - 1`. -/
theorem blockEq_ctrl_tree_three (β : ℝ) :
    blockRed_blockSum blockRed_treeGraph 1 β 3 =
      -2 + 36 * (β - 1) ^ 2 + 120 * (β - 1) ^ 3 := by
  rw [blockEq_ctrl_blockSum_three _ β _ blockEq_ctrl_tree_mem blockEq_ctrl_tree_card
    blockEq_ctrl_tree_triangleFree 1 66 blockEq_ctrl_tree_walks]
  push_cast
  ring

end

end Ising3D
