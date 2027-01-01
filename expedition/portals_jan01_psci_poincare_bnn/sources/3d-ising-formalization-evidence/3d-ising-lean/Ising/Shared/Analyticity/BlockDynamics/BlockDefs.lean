import Ising.Shared.Lattice.SiteFields.DSS
import Ising.Shared.Lattice.GibbsStates.GibbsBetaMono

/-!
# Stage B of the Ott route: blocks, boundaries and the block conditional measure (definitions)

Geometry of `ℤ³` in the sup norm and the conditional law of the zero-field Ising model on a
finite region `Λ` (free boundary) inside a block `Q ⊆ Λ`, given the spins outside.

* `ottBlock_ball x r` is the sup-norm ball `B_r(x)`, a cube of side `2 r + 1`.
* `ottBlock_adj x y` says that `x` and `y` are nearest neighbours.
* `ottBlock_bdry Λ Q` is the exterior boundary `∂Q` of `Q` inside `Λ`: the sites of `Λ \ Q` with
  a neighbour in `Q`.
* `ottBlock_field β Λ Q σ` is the field exerted on `Q` by the spins of the configuration `σ`
  (a set of minus spins) on `Λ \ Q`, and `ottBlock_gibbs β Λ Q σ` is the block conditional
  measure `μ^σ_Q`, the site-field Gibbs state on `Q` with that field
  (`siteField_gibbs`, stage A).

Configurations are sets of minus spins, as everywhere in the library; `σ' ⊆ σ` means that `σ'`
is the larger configuration in the spin order.
-/

namespace Ising3D

/-- The sup-norm ball `B_r(x) = {y : |y_i - x_i| ≤ r for all i}` of `ℤ³`. -/
def ottBlock_ball (x : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun i ↦ Finset.Icc (x i - r) (x i + r)

/-- Membership in a sup-norm ball. -/
theorem ottBlock_mem_ball {x y : Site} {r : ℕ} :
    y ∈ ottBlock_ball x r ↔ ∀ i, |y i - x i| ≤ r := by
  simp only [ottBlock_ball, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- The centre belongs to its ball. -/
theorem ottBlock_self_mem_ball (x : Site) (r : ℕ) : x ∈ ottBlock_ball x r :=
  ottBlock_mem_ball.2 fun i ↦ by simp

/-- Membership in a ball is symmetric. -/
theorem ottBlock_mem_ball_comm {x y : Site} {r : ℕ} :
    y ∈ ottBlock_ball x r ↔ x ∈ ottBlock_ball y r := by
  simp only [ottBlock_mem_ball]
  exact forall_congr' fun i ↦ by rw [abs_sub_comm]

/-- Balls grow with the radius. -/
theorem ottBlock_ball_mono (x : Site) {r r' : ℕ} (h : r ≤ r') :
    ottBlock_ball x r ⊆ ottBlock_ball x r' := fun _ hy ↦
  ottBlock_mem_ball.2 fun i ↦ (ottBlock_mem_ball.1 hy i).trans (by exact_mod_cast h)

/-- The triangle inequality for sup-norm balls. -/
theorem ottBlock_mem_ball_add {x y z : Site} {r r' : ℕ} (hy : y ∈ ottBlock_ball x r)
    (hz : z ∈ ottBlock_ball y r') : z ∈ ottBlock_ball x (r + r') :=
  ottBlock_mem_ball.2 fun i ↦ by
    have h1 := ottBlock_mem_ball.1 hy i
    have h2 := ottBlock_mem_ball.1 hz i
    have h3 : z i - x i = z i - y i + (y i - x i) := by ring
    rw [h3]
    push_cast
    linarith [abs_add_le (z i - y i) (y i - x i)]

/-- A ball of radius `r` has `(2 r + 1)³` sites. -/
theorem ottBlock_card_ball (x : Site) (r : ℕ) : (ottBlock_ball x r).card = (2 * r + 1) ^ 3 := by
  have h : ∀ i : Fin 3, (Finset.Icc (x i - r) (x i + r)).card = 2 * r + 1 := by
    intro i
    rw [Int.card_Icc]
    have : x i + r + 1 - (x i - r) = ((2 * r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [ottBlock_ball, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ ↦ h i,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `x` and `y` are nearest neighbours of `ℤ³`. -/
def ottBlock_adj (x y : Site) : Prop :=
  (∃ d : Fin 3, y = x + unitVec d) ∨ ∃ d : Fin 3, x = y + unitVec d

instance ottBlock_adjDecidable : DecidableRel ottBlock_adj := fun x y ↦ by
  unfold ottBlock_adj
  infer_instance

/-- Adjacency is symmetric. -/
theorem ottBlock_adj_comm {x y : Site} : ottBlock_adj x y ↔ ottBlock_adj y x := by
  unfold ottBlock_adj
  exact or_comm

/-- The exterior boundary `∂Q` of `Q` inside `Λ`: the sites of `Λ \ Q` with a nearest neighbour
in `Q`. -/
def ottBlock_bdry (Λ Q : Finset Site) : Finset Site :=
  (Λ \ Q).filter fun y ↦ ∃ x ∈ Q, ottBlock_adj x y

/-- Membership in the exterior boundary. -/
theorem ottBlock_mem_bdry {Λ Q : Finset Site} {y : Site} :
    y ∈ ottBlock_bdry Λ Q ↔ (y ∈ Λ ∧ y ∉ Q) ∧ ∃ x ∈ Q, ottBlock_adj x y := by
  simp only [ottBlock_bdry, Finset.mem_filter, Finset.mem_sdiff]

/-- The field exerted on the sites of `Q` by the spins of the configuration `σ` on `Λ \ Q`:
`g_x = β Σ_{y ∈ Λ \ Q, y ∼ x} σ_y`, written with the lattice coupling of stage A. -/
noncomputable def ottBlock_field (β : ℝ) (Λ Q σ : Finset Site) : Site → ℝ := fun x ↦
  ∑ y ∈ Λ \ Q, spin σ y * siteField_link (siteField_latticeCoupling β) y x

/-- The block conditional measure `μ^σ_Q`: the law of the spins of the block `Q ⊆ Λ` in the
zero-field model on `Λ` (free boundary, coupling `β`) given that the spins of `Λ \ Q` are those
of `σ`. It is the site-field Gibbs state on `Q` with the boundary field `ottBlock_field`;
observables are functions of the set of minus spins of `Q`. -/
noncomputable def ottBlock_gibbs (β : ℝ) (Λ Q σ : Finset Site) (A : Finset Site → ℝ) : ℝ :=
  siteField_gibbs Q (siteField_latticeCoupling β) (ottBlock_field β Λ Q σ) A

/-- The boundary field at `x` is `β` times the sum of the spins of the neighbours of `x` in
`Λ \ Q`. -/
theorem ottBlock_field_eq (β : ℝ) (Λ Q σ : Finset Site) (x : Site) :
    ottBlock_field β Λ Q σ x = β * ∑ y ∈ (Λ \ Q).filter (ottBlock_adj x), spin σ y := by
  unfold ottBlock_field
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [siteField_link_latticeCoupling]
  have h : ottBlock_adj x y ↔ (∃ d : Fin 3, x = y + unitVec d) ∨ ∃ d : Fin 3, y = x + unitVec d :=
    or_comm
  by_cases hxy : ottBlock_adj x y
  · simp only [hxy, h.1 hxy, ↓reduceIte]
    ring
  · have hxy' : ¬((∃ d : Fin 3, x = y + unitVec d) ∨ ∃ d : Fin 3, y = x + unitVec d) :=
      fun h' ↦ hxy (h.2 h')
    simp only [hxy, hxy', ↓reduceIte, mul_zero]

/-- The boundary field only depends on the configuration on the exterior boundary. -/
theorem ottBlock_field_congr (β : ℝ) (Λ Q : Finset Site) {σ σ' : Finset Site}
    (h : ∀ y ∈ ottBlock_bdry Λ Q, (y ∈ σ ↔ y ∈ σ')) {x : Site} (hx : x ∈ Q) :
    ottBlock_field β Λ Q σ x = ottBlock_field β Λ Q σ' x := by
  rw [ottBlock_field_eq, ottBlock_field_eq]
  congr 1
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
  have hyb : y ∈ ottBlock_bdry Λ Q :=
    ottBlock_mem_bdry.2 ⟨Finset.mem_sdiff.1 hy1, x, hx, hy2⟩
  simp only [spin, h y hyb]

end Ising3D
