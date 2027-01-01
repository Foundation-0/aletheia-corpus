import Ising.Shared.HighField.Scalar.Main
import Ising.Shared.HighField.LatticeGas.MayerValuesMain

/-!
# The scalar block (virial) equation: definitions (stage K0)

Module BLOCK (SCALAR-BLOCK-REDUCTION-v1, `block_statement.md`).  Fixed `K ≥ 0`; `w = e^{-2K}`,
`a = w⁶ = e^{-12K}`, `β = w⁻² = e^{4K}`.  For a host graph `G` (the cubic lattice `ℤ³`, the
6-regular tree `T₆`, realised as the Cayley graph of the free group on three generators, or the
chain `ℤ`) and a root `o`:

* the Mayer bond `f_G(x, y) = -1` if `x = y`, `β - 1` if `x ~ y`, `0` otherwise
  (`blockRed_mayerF`);
* `D_n` (`blockRed_blocks n`) = labelled graphs on `Fin n` that are connected and stay connected
  after deleting any single vertex (for `n = 2` this is exactly the single edge; `D_1 = ∅`
  because the empty graph is not connected in Mathlib).  The source's literal wording ("remain
  connected after removal of any one vertex") would allow the edgeless graph on two vertices;
  requiring connectedness is the repair recorded in the catalog report;
* `C_n` (`blockRed_connGraphs n`) = connected labelled graphs on `Fin n`;
* `S_{n,G} = Σ_{x₂..x_n ∈ V(G)} Σ_{H ∈ D_n} Π_{ij ∈ E(H)} f_G(x_i, x_j)`, `x₁ = o`
  (`blockRed_blockSum G o β m = S_{m+1,G}`; the sum is a finitely supported `tsum`), and the
  analogous rooted connected sums `c_{n,G}` (`blockRed_connSum G o β m = c_{m+1,G}`);
* `B_K(ρ) = Σ_{n ≥ 2} S_{n,ℤ³} ρⁿ / n!` (`blockRed_bfun`), its derivative `blockRed_bder`, and
  the kernel `I_K(ρ) = Σ_{n ≥ 2} (S_{n,ℤ³} - S_{n,T₆}) ρ^{n-1}/(n-1)!` (`blockRed_kernel`);
* `D_K(ρ) = √(1 + 4(β-1)ρ(1-ρ))`, `A_K = (1 - 2ρ + D_K)/2`, `g_K = 6 log A_K - 5 log(1-ρ)`
  (principal branches; on `|ρ| < a²/32` these are the branches normalised at `ρ = 0`);
* the scalar density equation `ρ = a z A_K(ρ)⁶ (1 - ρ)⁻⁵ exp I_K(ρ)` (`blockRed_DensityEq`);
* the formal series `ρ(λ) = Σ_{n ≥ 1} c_n λⁿ/(n-1)!` (`blockRed_rhoSer`) and
  `B'(ρ) = Σ_{m ≥ 1} S_{m+1} ρ^m/m!` (`blockRed_bderSer`).

The names of the catalog skeleton (prefix `blockRed_`) are kept; all further declarations of the
module carry the prefix `blockEq_`.  This file also records the elementary facts about the
constants `a`, `β`, `R_K` and the vanishing of the order-zero block coefficients.
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-! ## Definitions -/

/-- The nearest-neighbour graph of `ℤ³`. -/
def blockRed_cubicGraph : SimpleGraph Site :=
  SimpleGraph.fromRel fun x y ↦ ∃ d : Fin 3, y = x + unitVec d

/-- The 6-regular tree `T₆`: the Cayley graph of the free group on three generators with respect
to `{a^{±1}, b^{±1}, c^{±1}}`. -/
def blockRed_treeGraph : SimpleGraph (FreeGroup (Fin 3)) :=
  SimpleGraph.fromRel fun x y ↦ ∃ i : Fin 3, y = x * FreeGroup.of i

/-- The chain `ℤ` (the 2-regular tree), for the one-dimensional control. -/
def blockRed_chainGraph : SimpleGraph ℤ := SimpleGraph.fromRel fun x y ↦ y = x + 1

/-- The Mayer bond `f_G(x, y)`: `-1` on coincidence, `β - 1` on adjacent pairs, `0` otherwise. -/
def blockRed_mayerF {V : Type*} (G : SimpleGraph V) (β : ℝ) (x y : V) : ℝ :=
  if x = y then -1 else if G.Adj x y then β - 1 else 0

/-- `D_n`: connected labelled graphs on `Fin n` that remain connected after deleting any one
vertex (the 2-connected graphs, plus the single edge for `n = 2`). -/
def blockRed_blocks (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun H ↦ H.Connected ∧ ∀ v : Fin n, (H.induce ({v}ᶜ : Set (Fin n))).Connected

/-- `C_n`: connected labelled graphs on `Fin n`. -/
def blockRed_connGraphs (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun H ↦ H.Connected

/-- The weight `Π_{ij ∈ E(H)} f_G(x_i, x_j)` of a labelled graph with positions. -/
def blockRed_weight {V : Type*} {n : ℕ} (G : SimpleGraph V) (β : ℝ) (H : SimpleGraph (Fin n))
    (x : Fin n → V) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j ∧ H.Adj i j then blockRed_mayerF G β (x i) (x j) else 1

/-- `S_{m+1,G}`: rooted block sum with `m` non-root labels (`x₀ = o`). -/
def blockRed_blockSum {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) (m : ℕ) : ℝ :=
  ∑' y : Fin m → V, ∑ H ∈ blockRed_blocks (m + 1),
    blockRed_weight G β H (Fin.cons o y : Fin (m + 1) → V)

/-- `c_{m+1,G}`: rooted connected sum with `m` non-root labels. -/
def blockRed_connSum {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) (m : ℕ) : ℝ :=
  ∑' y : Fin m → V, ∑ H ∈ blockRed_connGraphs (m + 1),
    blockRed_weight G β H (Fin.cons o y : Fin (m + 1) → V)

/-- `β = e^{4K}`. -/
def blockRed_beta (K : ℝ) : ℝ := Real.exp (4 * K)

/-- `a = e^{-12K}`. -/
def blockRed_act (K : ℝ) : ℝ := Real.exp (-12 * K)

/-- The local radius `R_K = a²/32 = e^{-24K}/32`. -/
def blockRed_radius (K : ℝ) : ℝ := blockRed_act K ^ 2 / 32

/-- `S_{m+1,ℤ³}` at coupling `K`. -/
def blockRed_SZ (K : ℝ) (m : ℕ) : ℝ := blockRed_blockSum blockRed_cubicGraph 0 (blockRed_beta K) m

/-- `S_{m+1,T₆}` at coupling `K`. -/
def blockRed_ST (K : ℝ) (m : ℕ) : ℝ := blockRed_blockSum blockRed_treeGraph 1 (blockRed_beta K) m

/-- Coefficient of `ρ^m` in `B_K'(ρ)`: `S_{m+1,ℤ³}/m!`. -/
def blockRed_bderCoeff (K : ℝ) (m : ℕ) : ℝ := blockRed_SZ K m / m.factorial

/-- Coefficient of `ρ^m` in `I_K(ρ)`: `(S_{m+1,ℤ³} - S_{m+1,T₆})/m!`. -/
def blockRed_kernelCoeff (K : ℝ) (m : ℕ) : ℝ := (blockRed_SZ K m - blockRed_ST K m) / m.factorial

/-- `B_K(ρ) = Σ_{n ≥ 2} S_{n,ℤ³} ρⁿ/n!` (indexed by `n = m + 2`). -/
def blockRed_bfun (K : ℝ) (ρ : ℂ) : ℂ :=
  ∑' m : ℕ, ((blockRed_SZ K (m + 1) / (m + 2).factorial : ℝ) : ℂ) * ρ ^ (m + 2)

/-- `B_K'(ρ)`. -/
def blockRed_bder (K : ℝ) (ρ : ℂ) : ℂ := ∑' m : ℕ, (blockRed_bderCoeff K m : ℂ) * ρ ^ m

/-- The irreducible lattice kernel `I_K(ρ)`. -/
def blockRed_kernel (K : ℝ) (ρ : ℂ) : ℂ := ∑' m : ℕ, (blockRed_kernelCoeff K m : ℂ) * ρ ^ m

/-- `D_K(ρ) = √(1 + 4(β - 1)ρ(1 - ρ))` (principal branch). -/
def blockRed_D (K : ℝ) (ρ : ℂ) : ℂ :=
  (1 + 4 * ((blockRed_beta K : ℂ) - 1) * ρ * (1 - ρ)) ^ (1 / 2 : ℂ)

/-- `A_K(ρ) = (1 - 2ρ + D_K(ρ))/2`. -/
def blockRed_A (K : ℝ) (ρ : ℂ) : ℂ := (1 - 2 * ρ + blockRed_D K ρ) / 2

/-- The regular-tree block derivative `g_K(ρ) = 6 log A_K(ρ) - 5 log(1 - ρ)`. -/
def blockRed_g (K : ℝ) (ρ : ℂ) : ℂ := 6 * Complex.log (blockRed_A K ρ) - 5 * Complex.log (1 - ρ)

/-- The scalar density equation `ρ = a z A_K(ρ)⁶ (1 - ρ)⁻⁵ exp I_K(ρ)` at the point `z`. -/
def blockRed_DensityEq (K : ℝ) (z r : ℂ) : Prop :=
  r = (blockRed_act K : ℂ) * z * blockRed_A K r ^ 6 / (1 - r) ^ 5 *
    Complex.exp (blockRed_kernel K r)

/-- The rooted connected series `ρ(λ) = Σ_{n ≥ 1} c_n λⁿ/(n-1)!` as a formal power series. -/
def blockRed_rhoSer {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else blockRed_connSum G o β (n - 1) / (n - 1).factorial

/-- The block series `B'(ρ) = Σ_{m ≥ 1} S_{m+1} ρ^m/m!` as a formal power series. -/
def blockRed_bderSer {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun m ↦ blockRed_blockSum G o β m / m.factorial

/-! ## The constants `a`, `β`, `R_K` -/

/-- `a = e^{-12K} > 0`. -/
theorem blockEq_act_pos (K : ℝ) : 0 < blockRed_act K := Real.exp_pos _

/-- `a ≤ 1` for `K ≥ 0`. -/
theorem blockEq_act_le_one {K : ℝ} (hK : 0 ≤ K) : blockRed_act K ≤ 1 :=
  Real.exp_le_one_iff.2 (by linarith)

/-- `β = e^{4K} > 0`. -/
theorem blockEq_beta_pos (K : ℝ) : 0 < blockRed_beta K := Real.exp_pos _

/-- `β ≥ 1` for `K ≥ 0`. -/
theorem blockEq_one_le_beta {K : ℝ} (hK : 0 ≤ K) : 1 ≤ blockRed_beta K :=
  Real.one_le_exp (by linarith)

/-- `β a² = e^{-20K} ≤ 1` for `K ≥ 0`. -/
theorem blockEq_beta_mul_act_sq_le_one {K : ℝ} (hK : 0 ≤ K) :
    blockRed_beta K * blockRed_act K ^ 2 ≤ 1 := by
  unfold blockRed_beta blockRed_act
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  exact Real.exp_le_one_iff.2 (by push_cast; linarith)

/-- `β³ a = 1`: the three constants are tied by `β = a^{-1/3}`. -/
theorem blockEq_beta_pow_three_mul_act (K : ℝ) : blockRed_beta K ^ 3 * blockRed_act K = 1 := by
  unfold blockRed_beta blockRed_act
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  have : ((3 : ℕ) : ℝ) * (4 * K) + -12 * K = 0 := by push_cast; ring
  rw [this, Real.exp_zero]

/-- `R_K = a²/32 > 0`. -/
theorem blockEq_radius_pos (K : ℝ) : 0 < blockRed_radius K := by
  unfold blockRed_radius
  have := blockEq_act_pos K
  positivity

/-- `R_K ≤ 1/32` for `K ≥ 0`. -/
theorem blockEq_radius_le {K : ℝ} (hK : 0 ≤ K) : blockRed_radius K ≤ 1 / 32 := by
  unfold blockRed_radius
  have h0 := blockEq_act_pos K
  have h1 := blockEq_act_le_one hK
  have : blockRed_act K ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  linarith

/-- `R_K ≤ a/32` for `K ≥ 0`. -/
theorem blockEq_radius_le_act {K : ℝ} (hK : 0 ≤ K) : blockRed_radius K ≤ blockRed_act K / 32 := by
  unfold blockRed_radius
  have h0 := blockEq_act_pos K
  have h1 := blockEq_act_le_one hK
  have : blockRed_act K ^ 2 ≤ blockRed_act K := by nlinarith
  linarith

/-- The first Mayer coefficient is the activity constant: `b₁(K) = a`. -/
theorem blockEq_mayerCoeff_one (K : ℝ) : mayerCoeff 1 K = blockRed_act K := mayerCoeff_one K

/-! ## Order zero -/

/-- `D_1 = ∅`: deleting the only vertex leaves the empty graph, which is not connected. -/
theorem blockEq_blocks_one : blockRed_blocks 1 = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun H _ h ↦ ?_
  obtain ⟨⟨v, hv⟩⟩ := (h.2 0).nonempty
  exact hv (Subsingleton.elim v 0)

/-- `S_{1,G} = 0` (there is no block on one vertex). -/
theorem blockEq_blockSum_zero {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) :
    blockRed_blockSum G o β 0 = 0 := by
  simp [blockRed_blockSum, blockEq_blocks_one]

/-- The constant coefficient of `B_K'` vanishes. -/
theorem blockEq_bderCoeff_zero (K : ℝ) : blockRed_bderCoeff K 0 = 0 := by
  simp [blockRed_bderCoeff, blockRed_SZ, blockEq_blockSum_zero]

/-- The constant coefficient of `I_K` vanishes. -/
theorem blockEq_kernelCoeff_zero (K : ℝ) : blockRed_kernelCoeff K 0 = 0 := by
  simp [blockRed_kernelCoeff, blockRed_SZ, blockRed_ST, blockEq_blockSum_zero]

/-- The coefficients of the formal block series. -/
theorem blockEq_coeff_bderSer {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) (m : ℕ) :
    PowerSeries.coeff m (blockRed_bderSer G o β) = blockRed_blockSum G o β m / m.factorial := by
  simp [blockRed_bderSer]

/-- The formal block series has no constant term. -/
theorem blockEq_constantCoeff_bderSer {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) :
    PowerSeries.constantCoeff (blockRed_bderSer G o β) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, blockEq_coeff_bderSer,
    blockEq_blockSum_zero, zero_div]

/-- The coefficients of the formal rooted connected series, in positive degree. -/
theorem blockEq_coeff_rhoSer_succ {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (blockRed_rhoSer G o β) =
      blockRed_connSum G o β m / m.factorial := by
  simp [blockRed_rhoSer]

/-- The formal rooted connected series has no constant term. -/
theorem blockEq_constantCoeff_rhoSer {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) :
    PowerSeries.constantCoeff (blockRed_rhoSer G o β) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [blockRed_rhoSer]

/-- The cubic block series of the coupling `K` has the coefficients `blockRed_bderCoeff K`. -/
theorem blockEq_coeff_bderSer_cubic (K : ℝ) (m : ℕ) :
    PowerSeries.coeff m (blockRed_bderSer blockRed_cubicGraph 0 (blockRed_beta K)) =
      blockRed_bderCoeff K m := by
  rw [blockEq_coeff_bderSer]
  rfl

end

end Ising3D
