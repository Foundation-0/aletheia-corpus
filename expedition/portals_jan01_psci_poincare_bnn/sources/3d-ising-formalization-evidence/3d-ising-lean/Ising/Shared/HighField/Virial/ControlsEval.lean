import Ising.Shared.HighField.Virial.ControlsSum
import Ising.Shared.HighField.Virial.ControlsBlocks

/-!
# The scalar block equation, low orders: evaluation in a regular triangle-free graph (stage K7)

Let `G` be a graph whose neighbourhoods are finsets `N x` of six elements each, without
triangles.  With `u = β - 1`, the Mayer bond is `f = -1 + u A` (`A` the adjacency matrix), and
the transfer identity `Σ_y f(x, y) g(y) = -g(x) + u Σ_{y ∈ N x} g(y)` evaluates all iterated
sums occurring in `S_2`, `S_3`, `S_4`:

* `Σ_a f(o, a) = -1 + 6u`;
* `Σ_{a,b} f(o,a) f(a,b) f(b,o) = -1 - 18u²`;
* the 4-cycle `Σ f(o,a) f(a,b) f(b,c) f(c,o) = 1 + 36u² + u⁴ W`, where `W` is the number of
  closed walks of length four at the root, `W = Σ_{a ∈ N o} Σ_{b ∈ N a} |N b ∩ N o|`;
* `K₄` minus an edge, in both positions relative to the root: `-(1 + 6u²)² + 24u³`;
* `K₄`: `1 - 24u³ + 18u⁴`.
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

variable {V : Type*}

/-! ## The Mayer bond near a vertex -/

/-- `f(x, x) = -1`. -/
theorem blockEq_ctrl_F_self (G : SimpleGraph V) (β : ℝ) (x : V) :
    blockRed_mayerF G β x x = -1 := by
  simp [blockRed_mayerF]

/-- `f(x, y) = β - 1` on adjacent pairs. -/
theorem blockEq_ctrl_F_adj (G : SimpleGraph V) (β : ℝ) {x y : V} (h : G.Adj x y) :
    blockRed_mayerF G β x y = β - 1 := by
  simp [blockRed_mayerF, h.ne, h]

/-- The Mayer bond as a combination of the two indicators `[c = y]` and `[c ∈ N y]`. -/
theorem blockEq_ctrl_F_eq [DecidableEq V] (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (c y : V) :
    blockRed_mayerF G β c y =
      (if c = y then -1 else 0) + (β - 1) * (if c ∈ N y then 1 else 0) := by
  by_cases h : c = y
  · subst h
    have h' : c ∉ N c := fun h' ↦ G.irrefl ((hN c c).1 h')
    simp [blockRed_mayerF, h']
  · by_cases ha : G.Adj c y
    · have h' : c ∈ N y := (hN y c).2 ha.symm
      simp [blockRed_mayerF, h, ha, h']
    · have h' : c ∉ N y := fun h' ↦ ha ((hN y c).1 h').symm
      simp [blockRed_mayerF, h, ha, h']

/-- `Σ_{c ∈ N x} f(c, y) = -[x ~ y] + (β - 1) |N x ∩ N y|`. -/
theorem blockEq_ctrl_sum_nbr [DecidableEq V] (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (x y : V) :
    ∑ c ∈ N x, blockRed_mayerF G β c y =
      -(if G.Adj x y then 1 else 0) + (β - 1) * ((N x ∩ N y).card : ℝ) := by
  rw [Finset.sum_congr rfl fun c _ ↦ blockEq_ctrl_F_eq G β N hN c y, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_boole, Finset.filter_mem_eq_inter]
  congr 1
  by_cases h : G.Adj x y
  · simp [h, (hN x y).2 h]
  · have h' : y ∉ N x := fun h' ↦ h ((hN x y).1 h')
    simp [h, h']

/-- The closed form of the two-step kernel `Σ_z f(x, z) f(z, y)`:
`[x = y] - 2(β - 1)[x ~ y] + (β - 1)² |N x ∩ N y|`. -/
def blockEq_ctrl_two [DecidableEq V] (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (x y : V) : ℝ :=
  (if x = y then 1 else 0) - 2 * (β - 1) * (if G.Adj x y then 1 else 0) +
    (β - 1) ^ 2 * ((N x ∩ N y).card : ℝ)

/-- `Σ_z f(x, z) f(z, y)` in closed form. -/
theorem blockEq_ctrl_F2 [DecidableEq V] (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (x y : V) :
    ∑' z, blockRed_mayerF G β x z * blockRed_mayerF G β z y = blockEq_ctrl_two G β N x y := by
  rw [blockEq_ctrl_transfer G β N hN x fun z ↦ blockRed_mayerF G β z y,
    blockEq_ctrl_sum_nbr G β N hN]
  unfold blockEq_ctrl_two
  by_cases h : x = y
  · subst h
    simp [blockRed_mayerF]
    ring
  · by_cases ha : G.Adj x y
    · simp [blockRed_mayerF, h, ha]
      ring
    · simp [blockRed_mayerF, h, ha]
      ring

/-- The two-step kernel on the diagonal of a 6-regular graph: `1 + 6(β - 1)²`. -/
theorem blockEq_ctrl_two_self [DecidableEq V] (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hreg : ∀ x, (N x).card = 6) (x : V) :
    blockEq_ctrl_two G β N x x = 1 + 6 * (β - 1) ^ 2 := by
  simp [blockEq_ctrl_two, hreg]
  ring

/-- In a triangle-free graph adjacent vertices have no common neighbour. -/
theorem blockEq_ctrl_inter_empty [DecidableEq V] (G : SimpleGraph V) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z)
    {x y : V} (h : G.Adj x y) : N x ∩ N y = ∅ := by
  ext z
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hz hz'
  exact htf x y z h ((hN y z).1 hz') ((hN x z).1 hz)

/-- The two-step kernel on an edge of a triangle-free graph: `-2(β - 1)`. -/
theorem blockEq_ctrl_two_adj [DecidableEq V] (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z)
    {x y : V} (h : G.Adj x y) : blockEq_ctrl_two G β N x y = -2 * (β - 1) := by
  simp [blockEq_ctrl_two, h.ne, h, blockEq_ctrl_inter_empty G N hN htf h]

/-- The two-step kernel on a non-adjacent pair: `[x = y] + (β - 1)² |N x ∩ N y|`. -/
theorem blockEq_ctrl_two_nonadj [DecidableEq V] (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    {x y : V} (h : ¬G.Adj x y) :
    blockEq_ctrl_two G β N x y =
      (if x = y then 1 else 0) + (β - 1) ^ 2 * ((N x ∩ N y).card : ℝ) := by
  simp [blockEq_ctrl_two, h]

/-! ## The iterated sums -/

/-- `Σ_a f(o, a) = -1 + 6(β - 1)` in a 6-regular graph. -/
theorem blockEq_ctrl_eval_one (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (hreg : ∀ x, (N x).card = 6) (o : V) :
    ∑' a, blockRed_mayerF G β o a = -1 + 6 * (β - 1) := by
  have h := blockEq_ctrl_transfer G β N hN o fun _ ↦ 1
  simp only [mul_one, Finset.sum_const, hreg, nsmul_eq_mul] at h
  rw [h]
  push_cast
  ring

/-- The triangle: `Σ_{a,b} f(o,a) f(a,b) f(b,o) = -1 - 18(β - 1)²` in a 6-regular triangle-free
graph. -/
theorem blockEq_ctrl_eval_two (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (hreg : ∀ x, (N x).card = 6)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) (o : V) :
    ∑' a, ∑' b, blockRed_mayerF G β o a * (blockRed_mayerF G β a b * blockRed_mayerF G β b o) =
      -1 - 18 * (β - 1) ^ 2 := by
  simp only [tsum_mul_left, blockEq_ctrl_F2 G β N hN]
  rw [blockEq_ctrl_transfer G β N hN, blockEq_ctrl_two_self G β N hreg,
    Finset.sum_congr rfl fun a ha ↦ blockEq_ctrl_two_adj G β N hN htf ((hN o a).1 ha).symm,
    Finset.sum_const, hreg]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- The 4-cycle: `Σ f(o,a) f(a,b) f(b,c) f(c,o) = 1 + 36(β - 1)² + (β - 1)⁴ W`, where
`W = Σ_{a ∈ N o} Σ_{b ∈ N a} |N b ∩ N o|` counts the closed walks of length four at `o`. -/
theorem blockEq_ctrl_eval_cyc [DecidableEq V] (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (hreg : ∀ x, (N x).card = 6)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) (o : V) (W : ℕ)
    (hW : ∑ a ∈ N o, ∑ b ∈ N a, (N b ∩ N o).card = W) :
    ∑' a, ∑' b, ∑' c, blockRed_mayerF G β o a * (blockRed_mayerF G β a b *
      (blockRed_mayerF G β b c * blockRed_mayerF G β c o)) =
      1 + 36 * (β - 1) ^ 2 + (β - 1) ^ 4 * W := by
  simp only [tsum_mul_left, blockEq_ctrl_F2 G β N hN]
  simp only [blockEq_ctrl_transfer G β N hN]
  have h1 : ∀ a ∈ N o, blockEq_ctrl_two G β N a o = -2 * (β - 1) := fun a ha ↦
    blockEq_ctrl_two_adj G β N hN htf ((hN o a).1 ha).symm
  have h2 : ∀ a ∈ N o, ∑ b ∈ N a, blockEq_ctrl_two G β N b o =
      1 + (β - 1) ^ 2 * ∑ b ∈ N a, ((N b ∩ N o).card : ℝ) := by
    intro a ha
    have hao : G.Adj o a := (hN o a).1 ha
    have h3 : ∀ b ∈ N a, blockEq_ctrl_two G β N b o =
        (if b = o then 1 else 0) + (β - 1) ^ 2 * ((N b ∩ N o).card : ℝ) := fun b hb ↦
      blockEq_ctrl_two_nonadj G β N fun h ↦ htf o a b hao ((hN a b).1 hb) h.symm
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
    simp [(hN a o).2 hao.symm]
  have h4 : ∑ a ∈ N o, (-blockEq_ctrl_two G β N a o +
      (β - 1) * ∑ b ∈ N a, blockEq_ctrl_two G β N b o) =
      ∑ a ∈ N o, (3 * (β - 1) + (β - 1) ^ 3 * ∑ b ∈ N a, ((N b ∩ N o).card : ℝ)) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [h1 a ha, h2 a ha]
      ring
  have hW' : ∑ a ∈ N o, ∑ b ∈ N a, ((N b ∩ N o).card : ℝ) = W := by
    rw [← hW]
    push_cast
    rfl
  rw [h4, Finset.sum_congr rfl h1, blockEq_ctrl_two_self G β N hreg, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, ← Finset.mul_sum, hW', hreg]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- `K₄` minus an edge not at the root, summed with the hub `a` outermost:
`Σ f(o,a) f(o,b) f(b,a) f(o,c) f(c,a) = -(1 + 6(β - 1)²)² + 24(β - 1)³`. -/
theorem blockEq_ctrl_eval_hub (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (hreg : ∀ x, (N x).card = 6)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) (o : V) :
    ∑' a, ∑' b, ∑' c, blockRed_mayerF G β o a *
      ((blockRed_mayerF G β o b * blockRed_mayerF G β b a) *
        (blockRed_mayerF G β o c * blockRed_mayerF G β c a)) =
      -(1 + 6 * (β - 1) ^ 2) ^ 2 + 24 * (β - 1) ^ 3 := by
  simp only [tsum_mul_left, tsum_mul_right, blockEq_ctrl_F2 G β N hN]
  rw [blockEq_ctrl_transfer G β N hN, blockEq_ctrl_two_self G β N hreg,
    Finset.sum_congr rfl fun a ha ↦ by
      rw [blockEq_ctrl_two_adj G β N hN htf ((hN o a).1 ha)],
    Finset.sum_const, hreg]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- `K₄` minus an edge at the root, the far vertex `c` innermost:
`Σ f(o,a) f(a,b) f(o,b) f(a,c) f(c,b) = -(1 + 6(β - 1)²)² + 24(β - 1)³`. -/
theorem blockEq_ctrl_eval_far (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (hreg : ∀ x, (N x).card = 6)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) (o : V) :
    ∑' a, ∑' b, ∑' c, blockRed_mayerF G β o a * (blockRed_mayerF G β a b *
      (blockRed_mayerF G β o b * (blockRed_mayerF G β a c * blockRed_mayerF G β c b))) =
      -(1 + 6 * (β - 1) ^ 2) ^ 2 + 24 * (β - 1) ^ 3 := by
  simp only [tsum_mul_left, blockEq_ctrl_F2 G β N hN]
  simp only [blockEq_ctrl_transfer G β N hN]
  have h1 : ∀ b ∈ N o, blockRed_mayerF G β o b * blockEq_ctrl_two G β N o b =
      (β - 1) * (-2 * (β - 1)) := fun b hb ↦ by
    rw [blockEq_ctrl_F_adj G β ((hN o b).1 hb), blockEq_ctrl_two_adj G β N hN htf ((hN o b).1 hb)]
  have h2 : ∀ a ∈ N o, ∑ b ∈ N a, blockRed_mayerF G β o b * blockEq_ctrl_two G β N a b =
      2 * (β - 1) := by
    intro a ha
    have hao : G.Adj o a := (hN o a).1 ha
    have h3 : ∀ b ∈ N a, blockRed_mayerF G β o b * blockEq_ctrl_two G β N a b =
        blockRed_mayerF G β b o * (-2 * (β - 1)) := fun b hb ↦ by
      rw [blockEq_ctrl_two_adj G β N hN htf ((hN a b).1 hb), blockEq_local_mayerF_comm]
    rw [Finset.sum_congr rfl h3, ← Finset.sum_mul, blockEq_ctrl_sum_nbr G β N hN,
      blockEq_ctrl_inter_empty G N hN htf hao.symm]
    simp [hao.symm]
  have h4 : ∑ a ∈ N o, (-(blockRed_mayerF G β o a * blockEq_ctrl_two G β N a a) +
      (β - 1) * ∑ b ∈ N a, blockRed_mayerF G β o b * blockEq_ctrl_two G β N a b) =
      ∑ _a ∈ N o, (-((β - 1) * (1 + 6 * (β - 1) ^ 2)) + (β - 1) * (2 * (β - 1))) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [blockEq_ctrl_F_adj G β ((hN o a).1 ha), blockEq_ctrl_two_self G β N hreg, h2 a ha]
  rw [h4, Finset.sum_congr rfl h1, blockEq_ctrl_F_self, blockEq_ctrl_two_self G β N hreg,
    Finset.sum_const, Finset.sum_const, hreg]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- Two neighbours of a vertex of a triangle-free graph: the bond is `-1` if they coincide and
`0` otherwise. -/
theorem blockEq_ctrl_F_nbrs (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z)
    {o n n' : V} (hn : n ∈ N o) (hn' : n' ∈ N o) :
    blockRed_mayerF G β n n' = if n = n' then -1 else 0 := by
  by_cases h : n = n'
  · subst h
    simp [blockRed_mayerF]
  · have ha : ¬G.Adj n n' := htf n o n' ((hN o n).1 hn).symm ((hN o n').1 hn')
    simp [blockRed_mayerF, h, ha]

/-- `K₄`: `Σ f(o,a) f(o,b) f(a,b) f(o,c) f(a,c) f(b,c) = 1 - 24(β - 1)³ + 18(β - 1)⁴` (all
positions lie in the closed neighbourhood of the root, a star with six leaves). -/
theorem blockEq_ctrl_eval_full (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (hreg : ∀ x, (N x).card = 6)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) (o : V) :
    ∑' a, ∑' b, ∑' c, blockRed_mayerF G β o a * (blockRed_mayerF G β o b *
      (blockRed_mayerF G β a b * (blockRed_mayerF G β o c *
        (blockRed_mayerF G β a c * blockRed_mayerF G β b c)))) =
      1 - 24 * (β - 1) ^ 3 + 18 * (β - 1) ^ 4 := by
  simp only [tsum_mul_left, blockEq_ctrl_transfer G β N hN]
  have hoo : blockRed_mayerF G β o o = -1 := blockEq_ctrl_F_self G β o
  have hon : ∀ n ∈ N o, blockRed_mayerF G β o n = β - 1 := fun n hn ↦
    blockEq_ctrl_F_adj G β ((hN o n).1 hn)
  have hno : ∀ n ∈ N o, blockRed_mayerF G β n o = β - 1 := fun n hn ↦
    blockEq_ctrl_F_adj G β ((hN o n).1 hn).symm
  have hnn : ∀ n ∈ N o, ∀ n' ∈ N o, blockRed_mayerF G β n n' = if n = n' then -1 else 0 :=
    fun n hn n' hn' ↦ blockEq_ctrl_F_nbrs G β N hN htf hn hn'
  have k1 : ∑ c ∈ N o, blockRed_mayerF G β o c * blockRed_mayerF G β o c = 6 * (β - 1) ^ 2 := by
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [hon c hc], Finset.sum_const, hreg]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have k2 : ∀ b ∈ N o, ∑ c ∈ N o, blockRed_mayerF G β o c * blockRed_mayerF G β b c =
      -(β - 1) := by
    intro b hb
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [hon c hc, hnn b hb c hc, mul_ite, mul_zero],
      Finset.sum_ite_eq]
    simp only [hb, ↓reduceIte]
    ring
  have k3 : ∀ a ∈ N o, ∑ c ∈ N o, blockRed_mayerF G β a c * blockRed_mayerF G β o c =
      -(β - 1) := by
    intro a ha
    rw [← k2 a ha]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have k4 : ∀ a ∈ N o, ∀ b ∈ N o,
      ∑ c ∈ N o, blockRed_mayerF G β a c * blockRed_mayerF G β b c = if a = b then 1 else 0 := by
    intro a ha b hb
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [hnn a ha c hc, hnn b hb c hc, ite_mul, zero_mul],
      Finset.sum_ite_eq]
    simp only [ha, ↓reduceIte]
    by_cases h : a = b
    · have h' : b = a := h.symm
      simp [h']
    · have h' : ¬b = a := fun e ↦ h e.symm
      simp [h, h']
  have m1 : ∑ b ∈ N o, blockRed_mayerF G β o b *
      (-(blockRed_mayerF G β o o * blockRed_mayerF G β b o) +
        (β - 1) * ∑ c ∈ N o, blockRed_mayerF G β o c * blockRed_mayerF G β b c) =
      6 * ((β - 1) * ((β - 1) - (β - 1) ^ 2)) := by
    rw [Finset.sum_congr rfl fun b hb ↦ by rw [hon b hb, hoo, hno b hb, k2 b hb],
      Finset.sum_const, hreg]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have m2 : ∀ a ∈ N o, ∑ b ∈ N o, blockRed_mayerF G β a b *
      (-(blockRed_mayerF G β a o * blockRed_mayerF G β b o) +
        (β - 1) * ∑ c ∈ N o, blockRed_mayerF G β a c * blockRed_mayerF G β b c) =
      (β - 1) ^ 2 - (β - 1) := by
    intro a ha
    have h : ∀ b ∈ N o, blockRed_mayerF G β a b *
        (-(blockRed_mayerF G β a o * blockRed_mayerF G β b o) +
          (β - 1) * ∑ c ∈ N o, blockRed_mayerF G β a c * blockRed_mayerF G β b c) =
        if a = b then (β - 1) ^ 2 - (β - 1) else 0 := by
      intro b hb
      rw [hnn a ha b hb, hno a ha, hno b hb, k4 a ha b hb]
      by_cases h : a = b
      · simp [h]
        ring
      · simp [h]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
    simp only [ha, ↓reduceIte]
  have m3 : ∑ a ∈ N o, (-(blockRed_mayerF G β a o *
      (-(blockRed_mayerF G β a o * blockRed_mayerF G β o o) +
        (β - 1) * ∑ c ∈ N o, blockRed_mayerF G β a c * blockRed_mayerF G β o c)) +
      (β - 1) * ∑ b ∈ N o, blockRed_mayerF G β a b *
        (-(blockRed_mayerF G β a o * blockRed_mayerF G β b o) +
          (β - 1) * ∑ c ∈ N o, blockRed_mayerF G β a c * blockRed_mayerF G β b c)) =
      6 * (-2 * (β - 1) ^ 2 + 2 * (β - 1) ^ 3) := by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [m2 a ha, k3 a ha, hno a ha, hoo],
      Finset.sum_const, hreg]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [m3, m1, k1, hoo]
  ring

/-! ## The block sums of orders two, three and four -/

/-- A labelled graph on four labels containing a spanning 4-cycle is connected. -/
theorem blockEq_ctrl_connected_four (H : SimpleGraph (Fin 4))
    (h : (H.Adj 0 1 ∧ H.Adj 1 2 ∧ H.Adj 2 3 ∧ H.Adj 0 3) ∨
      (H.Adj 0 1 ∧ H.Adj 1 3 ∧ H.Adj 2 3 ∧ H.Adj 0 2) ∨
      (H.Adj 0 2 ∧ H.Adj 1 2 ∧ H.Adj 1 3 ∧ H.Adj 0 3)) : H.Connected :=
  (Finset.mem_filter.1 ((blockEq_ctrl_mem_blocks_four H).2 h)).2.1

/-- `S_{2,G} = -1 + 6(β - 1)` in a 6-regular graph. -/
theorem blockEq_ctrl_blockSum_one (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (hreg : ∀ x, (N x).card = 6) (o : V) :
    blockRed_blockSum G o β 1 = -1 + 6 * (β - 1) := by
  have hG := blockEq_ctrl_locallyFinite G N hN
  rw [blockEq_ctrl_blockSum_split G hG o β 1]
  change ∑ H ∈ blockRed_blocks 2, ∑' y : Fin 1 → V,
    blockRed_weight G β H (Fin.cons o y : Fin 2 → V) = _
  rw [blockEq_ctrl_blocks_two, Finset.sum_singleton,
    blockEq_ctrl_tsum_one _ (blockEq_ctrl_support_finite G hG o β 1 SimpleGraph.connected_top),
    ← blockEq_ctrl_eval_one G β N hN hreg o]
  refine tsum_congr fun a ↦ ?_
  rw [blockEq_ctrl_weight_two]
  simp

/-- `S_{3,G} = -1 - 18(β - 1)²` in a 6-regular triangle-free graph. -/
theorem blockEq_ctrl_blockSum_two (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (hreg : ∀ x, (N x).card = 6)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) (o : V) :
    blockRed_blockSum G o β 2 = -1 - 18 * (β - 1) ^ 2 := by
  have hG := blockEq_ctrl_locallyFinite G N hN
  rw [blockEq_ctrl_blockSum_split G hG o β 2]
  change ∑ H ∈ blockRed_blocks 3, ∑' y : Fin 2 → V,
    blockRed_weight G β H (Fin.cons o y : Fin 3 → V) = _
  rw [blockEq_ctrl_blocks_three, Finset.sum_singleton,
    blockEq_ctrl_tsum_two _ (blockEq_ctrl_support_finite G hG o β 2 SimpleGraph.connected_top),
    ← blockEq_ctrl_eval_two G β N hN hreg htf o]
  refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
  rw [blockEq_ctrl_weight_three]
  simp only [SimpleGraph.top_adj, ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true,
    ↓reduceIte]
  rw [blockEq_local_mayerF_comm G β o b]
  ring

/-- **`S_{4,G}` in a 6-regular triangle-free graph**:
`S_4 = -2 + 36u² + 120u³ - 198u⁴ + 3u⁴ W` with `u = β - 1` and `W` the number of closed walks
of length four at the root (three 4-cycles `1 + 36u² + u⁴W`, six graphs `K₄` minus an edge
`-(1 + 6u²)² + 24u³`, and `K₄`: `1 - 24u³ + 18u⁴`). -/
theorem blockEq_ctrl_blockSum_three [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (N : V → Finset V) (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (hreg : ∀ x, (N x).card = 6)
    (htf : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) (o : V) (W : ℕ)
    (hW : ∑ a ∈ N o, ∑ b ∈ N a, (N b ∩ N o).card = W) :
    blockRed_blockSum G o β 3 =
      -2 + 36 * (β - 1) ^ 2 + 120 * (β - 1) ^ 3 - 198 * (β - 1) ^ 4 + 3 * (β - 1) ^ 4 * W := by
  have hG := blockEq_ctrl_locallyFinite G N hN
  have hadj := And.intro (And.intro (And.intro @blockEq_ctrl_gr_adj01 @blockEq_ctrl_gr_adj02)
    (And.intro @blockEq_ctrl_gr_adj03 @blockEq_ctrl_gr_adj12))
    (And.intro @blockEq_ctrl_gr_adj13 @blockEq_ctrl_gr_adj23)
  have t1 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr true false true true false true)
        (Fin.cons o y : Fin 4 → V) = 1 + 36 * (β - 1) ^ 2 + (β - 1) ^ 4 * W := by
    rw [blockEq_ctrl_tsum_three _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_cyc G β N hN hreg htf o W hW]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [blockEq_local_mayerF_comm G β o c]
    ring
  have t2 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr true true false false true true)
        (Fin.cons o y : Fin 4 → V) = 1 + 36 * (β - 1) ^ 2 + (β - 1) ^ 4 * W := by
    rw [blockEq_ctrl_tsum_three_swap12 _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_cyc G β N hN hreg htf o W hW]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [blockEq_local_mayerF_comm G β o c, blockEq_local_mayerF_comm G β c b]
    ring
  have t3 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr false true true true true false)
        (Fin.cons o y : Fin 4 → V) = 1 + 36 * (β - 1) ^ 2 + (β - 1) ^ 4 * W := by
    rw [blockEq_ctrl_tsum_three_swap01 _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_cyc G β N hN hreg htf o W hW]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
    rw [blockEq_local_mayerF_comm G β b a, blockEq_local_mayerF_comm G β o c]
    ring
  have t4 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr false true true true true true)
        (Fin.cons o y : Fin 4 → V) = -(1 + 6 * (β - 1) ^ 2) ^ 2 + 24 * (β - 1) ^ 3 := by
    rw [blockEq_ctrl_tsum_three_swap02 _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_far G β N hN hreg htf o]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [blockEq_local_mayerF_comm G β c a, blockEq_local_mayerF_comm G β b a]
    ring
  have t5 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr true false true true true true)
        (Fin.cons o y : Fin 4 → V) = -(1 + 6 * (β - 1) ^ 2) ^ 2 + 24 * (β - 1) ^ 3 := by
    rw [blockEq_ctrl_tsum_three_swap12 _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_far G β N hN hreg htf o]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, Bool.false_eq_true, ↓reduceIte, mul_one]
    ring
  have t6 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr true true false true true true)
        (Fin.cons o y : Fin 4 → V) = -(1 + 6 * (β - 1) ^ 2) ^ 2 + 24 * (β - 1) ^ 3 := by
    rw [blockEq_ctrl_tsum_three _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_far G β N hN hreg htf o]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [blockEq_local_mayerF_comm G β b c]
    ring
  have t7 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr true true true false true true)
        (Fin.cons o y : Fin 4 → V) = -(1 + 6 * (β - 1) ^ 2) ^ 2 + 24 * (β - 1) ^ 3 := by
    rw [blockEq_ctrl_tsum_three_swap02 _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_hub G β N hN hreg htf o]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, Bool.false_eq_true, ↓reduceIte, mul_one]
    ring
  have t8 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr true true true true false true)
        (Fin.cons o y : Fin 4 → V) = -(1 + 6 * (β - 1) ^ 2) ^ 2 + 24 * (β - 1) ^ 3 := by
    rw [blockEq_ctrl_tsum_three_swap01 _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_hub G β N hN hreg htf o]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [blockEq_local_mayerF_comm G β a c]
    ring
  have t9 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr true true true true true false)
        (Fin.cons o y : Fin 4 → V) = -(1 + 6 * (β - 1) ^ 2) ^ 2 + 24 * (β - 1) ^ 3 := by
    rw [blockEq_ctrl_tsum_three _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_hub G β N hN hreg htf o]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [blockEq_local_mayerF_comm G β a b, blockEq_local_mayerF_comm G β a c]
    ring
  have t10 : ∑' y : Fin 3 → V,
      blockRed_weight G β (blockEq_ctrl_gr true true true true true true)
        (Fin.cons o y : Fin 4 → V) = 1 - 24 * (β - 1) ^ 3 + 18 * (β - 1) ^ 4 := by
    rw [blockEq_ctrl_tsum_three _ (blockEq_ctrl_support_finite G hG o β 3
      (blockEq_ctrl_connected_four _ (by simp [hadj]))),
      ← blockEq_ctrl_eval_full G β N hN hreg htf o]
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ ?_
    rw [blockEq_ctrl_weight_four]
    simp only [hadj, ↓reduceIte]
    ring
  rw [blockEq_ctrl_blockSum_split G hG o β 3]
  change ∑ H ∈ blockRed_blocks 4, ∑' y : Fin 3 → V,
    blockRed_weight G β H (Fin.cons o y : Fin 4 → V) = _
  rw [blockEq_ctrl_sum_blocks_four, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
  ring

end

end Ising3D
