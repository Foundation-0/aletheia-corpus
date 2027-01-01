import Ising.Shared.HighField.Virial.Local

/-!
# The scalar block equation, low orders: transfer identity and iterated sums (stage K7)

Tools for evaluating the rooted block sums `S_{m+1,G}` of a locally finite host graph `G` whose
neighbourhoods are given by finsets `N x` (`y ∈ N x ↔ x ~ y`):

* `blockEq_ctrl_transfer`: `Σ_y f(x, y) g(y) = -g(x) + (β - 1) Σ_{y ∈ N x} g(y)` (the sum has
  finite support, so no summability hypothesis is needed);
* `blockEq_ctrl_tsum_cons`, `blockEq_ctrl_tsum_one/two/three`: a finitely supported sum over
  position vectors `Fin m → V` is an iterated sum over the positions (Fubini), also with the
  positions relabelled (`blockEq_ctrl_tsum_three_swap01/12/02`);
* `blockEq_ctrl_blockSum_split`: `S_{m+1,G} = Σ_{H ∈ D_{m+1}} Σ_y w_H(o, y)`.
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

variable {V : Type*}

/-- A function with finite support is summable. -/
theorem blockEq_ctrl_summable {ι : Type*} (f : ι → ℝ) (hf : (Function.support f).Finite) :
    Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun b hb ↦ by
    rw [Set.Finite.mem_toFinset] at hb
    exact Function.notMem_support.1 hb

/-- A neighbour-finset description of a graph makes it locally finite. -/
theorem blockEq_ctrl_locallyFinite (G : SimpleGraph V) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (v : V) : (G.neighborSet v).Finite :=
  (N v).finite_toSet.subset fun y hy ↦ (hN v y).2 hy

/-- **Transfer identity.** `Σ_y f(x, y) g(y) = -g(x) + (β - 1) Σ_{y ~ x} g(y)`. -/
theorem blockEq_ctrl_transfer (G : SimpleGraph V) (β : ℝ) (N : V → Finset V)
    (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (x : V) (g : V → ℝ) :
    ∑' y, blockRed_mayerF G β x y * g y = -g x + (β - 1) * ∑ y ∈ N x, g y := by
  have hx : x ∉ N x := fun h ↦ G.irrefl ((hN x x).1 h)
  rw [tsum_eq_sum (s := insert x (N x)), Finset.sum_insert hx, Finset.mul_sum]
  · congr 1
    · simp [blockRed_mayerF]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hadj := (hN x y).1 hy
      have hne : x ≠ y := hadj.ne
      simp [blockRed_mayerF, hne, hadj]
  · intro y hy
    rw [Finset.mem_insert, not_or] at hy
    have h1 : ¬x = y := fun h ↦ hy.1 h.symm
    have h2 : ¬G.Adj x y := fun h ↦ hy.2 ((hN x y).2 h)
    simp [blockRed_mayerF, h1, h2]

/-- Fubini for finitely supported functions of a tuple: split off the first entry. -/
theorem blockEq_ctrl_tsum_cons {n : ℕ} (f : (Fin (n + 1) → V) → ℝ)
    (hf : (Function.support f).Finite) :
    ∑' y, f y = ∑' a : V, ∑' y' : Fin n → V, f (Fin.cons a y') := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ V).tsum_eq f]
  have hs : Summable fun p : V × (Fin n → V) ↦ f (Fin.consEquiv (fun _ : Fin (n + 1) ↦ V) p) :=
    blockEq_ctrl_summable _ (hf.preimage (Fin.consEquiv fun _ : Fin (n + 1) ↦ V).injective.injOn)
  exact hs.tsum_prod

/-- A sum over the empty tuple is a single term. -/
theorem blockEq_ctrl_tsum_zero (f : (Fin 0 → V) → ℝ) : ∑' y, f y = f ![] := by
  rw [tsum_eq_single ![]]
  intro y hy
  exact absurd (Subsingleton.elim y _) hy

/-- Fixing the first entry preserves finiteness of the support. -/
theorem blockEq_ctrl_support_cons {n : ℕ} (f : (Fin (n + 1) → V) → ℝ)
    (hf : (Function.support f).Finite) (a : V) :
    (Function.support fun y' : Fin n → V ↦ f (Fin.cons a y')).Finite :=
  hf.preimage (Fin.cons_right_injective (α := fun _ : Fin (n + 1) ↦ V) a).injOn

/-- Sums over one position. -/
theorem blockEq_ctrl_tsum_one (f : (Fin 1 → V) → ℝ) (hf : (Function.support f).Finite) :
    ∑' y, f y = ∑' a : V, f ![a] := by
  rw [blockEq_ctrl_tsum_cons f hf]
  refine tsum_congr fun a ↦ ?_
  rw [blockEq_ctrl_tsum_zero]
  rfl

/-- Sums over two positions. -/
theorem blockEq_ctrl_tsum_two (f : (Fin 2 → V) → ℝ) (hf : (Function.support f).Finite) :
    ∑' y, f y = ∑' a : V, ∑' b : V, f ![a, b] := by
  rw [blockEq_ctrl_tsum_cons f hf]
  refine tsum_congr fun a ↦ ?_
  rw [blockEq_ctrl_tsum_one _ (blockEq_ctrl_support_cons f hf a)]
  rfl

/-- Sums over three positions. -/
theorem blockEq_ctrl_tsum_three (f : (Fin 3 → V) → ℝ) (hf : (Function.support f).Finite) :
    ∑' y, f y = ∑' a : V, ∑' b : V, ∑' c : V, f ![a, b, c] := by
  rw [blockEq_ctrl_tsum_cons f hf]
  refine tsum_congr fun a ↦ ?_
  rw [blockEq_ctrl_tsum_two _ (blockEq_ctrl_support_cons f hf a)]
  rfl

/-- Sums over three positions, with the positions relabelled by a permutation. -/
theorem blockEq_ctrl_tsum_three_perm (σ : Equiv.Perm (Fin 3)) (f : (Fin 3 → V) → ℝ)
    (hf : (Function.support f).Finite) :
    ∑' y, f y = ∑' a : V, ∑' b : V, ∑' c : V, f (![a, b, c] ∘ σ) := by
  rw [← (σ.symm.arrowCongr (Equiv.refl V)).tsum_eq f, blockEq_ctrl_tsum_three _
    (hf.preimage (σ.symm.arrowCongr (Equiv.refl V)).injective.injOn)]
  rfl

/-- Relabelled sums: exchange of the first two positions. -/
theorem blockEq_ctrl_tsum_three_swap01 (f : (Fin 3 → V) → ℝ) (hf : (Function.support f).Finite) :
    ∑' y, f y = ∑' a : V, ∑' b : V, ∑' c : V, f ![b, a, c] := by
  rw [blockEq_ctrl_tsum_three_perm (Equiv.swap 0 1) f hf]
  refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ congrArg f ?_
  funext i
  fin_cases i <;> rfl

/-- Relabelled sums: exchange of the last two positions. -/
theorem blockEq_ctrl_tsum_three_swap12 (f : (Fin 3 → V) → ℝ) (hf : (Function.support f).Finite) :
    ∑' y, f y = ∑' a : V, ∑' b : V, ∑' c : V, f ![a, c, b] := by
  rw [blockEq_ctrl_tsum_three_perm (Equiv.swap 1 2) f hf]
  refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ congrArg f ?_
  funext i
  fin_cases i <;> rfl

/-- Relabelled sums: exchange of the outer two positions. -/
theorem blockEq_ctrl_tsum_three_swap02 (f : (Fin 3 → V) → ℝ) (hf : (Function.support f).Finite) :
    ∑' y, f y = ∑' a : V, ∑' b : V, ∑' c : V, f ![c, b, a] := by
  rw [blockEq_ctrl_tsum_three_perm (Equiv.swap 0 2) f hf]
  refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun c ↦ congrArg f ?_
  funext i
  fin_cases i <;> rfl

/-- For a connected labelled graph, the rooted weight has finite support in the positions. -/
theorem blockEq_ctrl_support_finite (G : SimpleGraph V) (hG : ∀ v : V, (G.neighborSet v).Finite)
    (o : V) (β : ℝ) (m : ℕ) {H : SimpleGraph (Fin (m + 1))} (hH : H.Connected) :
    (Function.support fun y : Fin m → V ↦
      blockRed_weight G β H (Fin.cons o y : Fin (m + 1) → V)).Finite :=
  (blockEq_finite_support G hG o β m).subset fun _ hy ↦ ⟨H, hH, hy⟩

/-- The rooted block sum, split into the contributions of the individual blocks. -/
theorem blockEq_ctrl_blockSum_split (G : SimpleGraph V) (hG : ∀ v : V, (G.neighborSet v).Finite)
    (o : V) (β : ℝ) (m : ℕ) :
    blockRed_blockSum G o β m = ∑ H ∈ blockRed_blocks (m + 1),
      ∑' y : Fin m → V, blockRed_weight G β H (Fin.cons o y : Fin (m + 1) → V) := by
  unfold blockRed_blockSum
  refine Summable.tsum_finsetSum fun H hH ↦ ?_
  exact blockEq_ctrl_summable _
    (blockEq_ctrl_support_finite G hG o β m (Finset.mem_filter.1 hH).2.1)

end

end Ising3D
