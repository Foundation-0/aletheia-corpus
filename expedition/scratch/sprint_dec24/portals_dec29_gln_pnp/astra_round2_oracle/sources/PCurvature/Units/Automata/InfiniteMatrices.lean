import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

namespace PCurvatureTheory.Diag.Kernel
open Filter Topology
variable {K I J L : Type*} [NormedField K] {v l : I → K} {u m : J → K} {A : I → J → K} {B : J → L → K}

def Bdd (l : I → K) : Prop := ∃ C, ∀ i, ‖l i‖ ≤ C

abbrev Null (v : I → K) : Prop := Tendsto v cofinite (𝓝 0)

structure Rows (A : I → J → K) : Prop where
  bdd : ∃ C ≥ 0, ∀ i j, ‖A i j‖ ≤ C
  null (i) : Null (A i)

theorem exists_le {c : I → ℝ} (h : Tendsto c cofinite (𝓝 0)) : ∃ C ≥ 0, ∀ i, c i ≤ C :=
  let ⟨C, hC⟩ := h.bddAbove_range_of_cofinite
  ⟨max C 0, le_max_right _ _, fun i => le_max_of_le_left (hC ⟨i, rfl⟩)⟩

theorem bdd_of_null (hv : Null v) : Bdd v :=
  let ⟨C, _, h⟩ := exists_le (tendsto_zero_iff_norm_tendsto_zero.1 hv); ⟨C, h⟩

theorem null_mul (hv : Null v) (hl : Bdd l) : Null fun i => v i * l i :=
  hv.zero_mul_isBoundedUnder_le (isBoundedUnder_of hl)

theorem rows_of_le {c : J → ℝ} (hc : Tendsto c cofinite (𝓝 0)) (h : ∀ i j, ‖A i j‖ ≤ c j) : Rows A :=
  let ⟨C, h0, hC⟩ := exists_le hc
  ⟨⟨C, h0, fun i j => (h i j).trans (hC j)⟩, fun i => squeeze_zero_norm (h i) hc⟩

theorem rows_one [DecidableEq I] : Rows fun i j : I => if i = j then (1 : K) else 0 :=
  ⟨⟨1, zero_le_one, fun i j => by split <;> simp⟩, fun i => tendsto_const_nhds.congr' <|
    (eventually_cofinite_ne i).mono fun j h => by simp [h.symm]⟩

theorem Rows.null_prod (hA : Rows A) (hv : Null v) : Null fun x : I × J => v x.1 * A x.1 x.2 := by
  obtain ⟨C, -, hC⟩ := hA.bdd
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  have h1 : ∀ᶠ i in cofinite, ‖v i‖ * C < ε := (hv.norm.mul_const C).eventually_lt_const (by simpa)
  have h2 (i) : ∀ᶠ j in cofinite, ‖v i * A i j‖ < ε := ((hA.null i).const_mul (v i)).norm.eventually_lt_const (by simpa)
  refine ((eventually_cofinite.1 h1).biUnion fun i _ => (eventually_cofinite.1 (h2 i)).image (Prod.mk i)).subset ?_
  refine fun x hx => Set.mem_biUnion (x := x.1) (fun h => hx (lt_of_le_of_lt ?_ h)) ⟨x.2, hx, rfl⟩
  rw [norm_mul]; gcongr; apply hC

theorem null_prod (hv : Null v) (hu : Null u) : Null fun x : I × J => v x.1 * u x.2 :=
  (rows_of_le (A := fun _ : I => u) (tendsto_zero_iff_norm_tendsto_zero.1 hu) fun _ _ => le_rfl).null_prod hv

theorem bdd_prod (hl : Bdd l) (hm : Bdd m) : Bdd fun x : I × J => l x.1 * m x.2 :=
  let ⟨C, hC⟩ := hl; let ⟨D, hD⟩ := hm; ⟨C * D, fun _ => norm_mul_le_of_le (hC _) (hD _)⟩

variable [IsUltrametricDist K]

theorem norm_tsum_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : ∀ i, ‖v i‖ ≤ a) (hl : ∀ i, ‖l i‖ ≤ b) : ‖∑' i, v i * l i‖ ≤ a * b :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun i => norm_mul_le_of_le (hv i) (hl i)

theorem Rows.bdd_mul (hA : Rows A) (hm : Bdd m) : Bdd fun i => ∑' j, A i j * m j :=
  let ⟨C, h0, hC⟩ := hA.bdd; let ⟨D, hD⟩ := hm
  ⟨C * max D 0, fun i => norm_tsum_le h0 (le_max_right _ _) (hC i) fun j => le_max_of_le_left (hD j)⟩

variable [CompleteSpace K]

theorem summable (hv : Null v) : Summable v := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hv

theorem summable_mul (hv : Null v) (hl : Bdd l) : Summable fun i => v i * l i := summable (null_mul hv hl)

theorem tsum_prod (hv : Null v) (hu : Null u) : ∑' x : I × J, v x.1 * u x.2 = (∑' i, v i) * ∑' j, u j :=
  ((summable hv).tsum_mul_tsum (summable hu) (summable (null_prod hv hu))).symm

theorem Rows.null_mul (hA : Rows A) (hv : Null v) : Null fun j => ∑' i, v i * A i j :=
  (summable (hA.null_prod hv)).prod_symm.prod.tendsto_cofinite_zero

theorem Rows.assoc (hA : Rows A) (hv : Null v) (hm : Bdd m) : ∑' j, (∑' i, v i * A i j) * m j = ∑' i, v i * ∑' j, A i j * m j := by
  simp only [← tsum_mul_left, ← tsum_mul_right, ← mul_assoc]
  exact Summable.tsum_comm (f := fun i j => v i * A i j * m j) (summable_mul (hA.null_prod hv) (hm.imp fun _ h x => h x.2))

theorem Rows.mul (hA : Rows A) (hB : Rows B) : Rows fun i k => ∑' j, A i j * B j k :=
  let ⟨C, h0, hC⟩ := hA.bdd; let ⟨D, h1, hD⟩ := hB.bdd
  ⟨⟨C * D, mul_nonneg h0 h1, fun i k => norm_tsum_le h0 h1 (hC i) (hD · k)⟩, fun i => hB.null_mul (hA.null i)⟩

theorem Rows.col (hA : Rows A) (j) : Bdd (A · j) := let ⟨C, _, h⟩ := hA.bdd; ⟨C, (h · j)⟩

end PCurvatureTheory.Diag.Kernel
