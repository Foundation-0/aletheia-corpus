/- Reading edition
Defines upper and lower cone bounds for subobjects through elimination chains with
auxiliary rank-one factors, and proves monotonicity, permutation invariance, base cases
and transfer under injective integer matrices and block extensions.
-/

module

public import P.Auxiliary.E.EliminationAssemblyRules
import P.Auxiliary.B.BasicEntropyBoundsForSubmoduleFamilies

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
open PointFamily
variable (A : ArithmeticModel) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]


def HasConeUpperBound (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.basicSubs) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.Elimination2 (ι ⊕ μ) (blockSum2 S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.weightedEntropyBound U a₀ ≤ y' ∧
        A.Elimination2 (Fin n ⊕ μ) (blockSum2 (LocalModels.productSub U) S') (Sum.elim a₀ a') 0 X' y'

def HasConeLowerBound (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ),
    (∀ j, U j ∈ A.basicSubs) ∧
    A.Elimination2 (ι ⊕ Fin n) (blockSum2 S (LocalModels.productSub U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.weightedEntropyBound U a)

variable {A}
private theorem upper_bound_iff_fintype_witness {S : A.M.Sub ι} {B : ℝ} : A.HasConeUpperBound S B ↔ A.hasBasicBound S B := by
  constructor
  · rintro ⟨n, U, a₀, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a₀, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc⟩
  · rintro ⟨ν, _, U, a₀, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a₀ ∘ e.symm, fun _ => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := ((h S' a').trans (canTransfer.left (b := a₀ ∘ e.symm) e
      (PointFamily.perm_matrix_sigmaTensor e U) fun i => congrArg a₀ (e.symm_apply_apply i))) X y hc
    have := weight_comp_equiv (A := A) e.symm U a₀
    exact ⟨X', y', hX, by linarith, hc⟩

private theorem lower_bound_of_fintype_witness {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.basicSubs)
    (hc : A.Elimination2 (ι ⊕ μ) (blockSum2 S (LocalModels.productSub U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.weightedEntropyBound U a) : A.HasConeLowerBound S α s := by
  let e := Fintype.equivFin μ
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X, y, fun _ => hU _, hc.reindex3 ((Equiv.refl ι).sumCongr e)
    (by rw [PointFamily.perm_matrix_sumCongr_directSum, PointFamily.perm_matrix_refl, PointFamily.perm_matrix_sigmaTensor]) (by simp), ?_⟩
  rw [weight_comp_equiv]
  exact (em (X = ∞)).imp_right hs

theorem exists_upper_bound_of_generated {S : A.M.Sub ι} (h : A.Generated S) : ∃ B, A.HasConeUpperBound S B :=
  (exists_bound_of_generated h).imp fun _ => upper_bound_iff_fintype_witness.2

theorem HasConeUpperBound.le {S : A.M.Sub ι} {B : ℝ} (h : A.HasConeUpperBound S B) (n : ℕ) {s : ℝ}
    (hs : A.HasConeLowerBound (replicate2 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, U, a, X, y, hU, hc, hs⟩ := hs
  obtain ⟨hX, hb⟩ := ((upper_bound_iff_fintype_witness.1 h).replicate2 n).bound hU hc
  exact hs.elim (absurd · hX) fun hs => by linarith

theorem matrix_cost_ne_top_of_generated (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) : A.globalMapDefect t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := exists_bound_of_generated h
  obtain ⟨B', hB'⟩ := hB.commutant_bound_of_pow_sub (g := Matrix.fromRows t 1) fun v w hvw => by
    have := congrArg (· ∘ Sum.inr) hvw
    simp only [Matrix.fromRows_mulVec, Sum.elim_comp_inr] at this
    convert this using 1 <;> exact (Matrix.one_mulVec _).symm
  exact ne_top_of_le_ne_top hB'.mapDefect_ne_top (mapDefect_le_graph t S)

variable {α s s' : ℝ}
theorem HasConeLowerBound.mono {S : A.M.Sub ι} (h : A.HasConeLowerBound S α s) (hs : s' ≤ s) :
    A.HasConeLowerBound S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, h.imp_right hs.trans⟩

theorem HasConeLowerBound.perm_matrix {S : A.M.Sub ι} (h : A.HasConeLowerBound S α s) (e : ι ≃ κ) :
    A.HasConeLowerBound (perm_matrix e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc.reindex3 (e.sumCongr (Equiv.refl _))
    (by rw [PointFamily.perm_matrix_sumCongr_directSum, PointFamily.perm_matrix_refl]) (by simp), h⟩

theorem HasConeLowerBound.self2 (S : A.M.Sub ι) (α : ℝ) : A.HasConeLowerBound S α (α * FiniteRankModel.size2 S) := by
  obtain ⟨X, hc⟩ := Elimination2.self2 S α
  refine ⟨0, Fin.elim0, Fin.elim0, X, _, fun j => j.elim0, hc.reindex3
    (Equiv.sumEmpty ι (Fin 0)).symm (PointFamily.perm_matrix_symm_of_eq PointFamily.perm_matrix_sumEmpty_directSum) fun _ => rfl, .inr ?_⟩
  rw [weight_of_isEmpty]
  linarith [ENNReal.toReal_nonneg (a := X)]

theorem HasConeLowerBound.of_flat_and_projection {S : A.M.Sub (ι ⊕ κ)} (h' : A.HasConeLowerBound (flat S) α s')
    (h : A.HasConeLowerBound (sharp_inequalities_and_all_degrees S) α s) :
    A.HasConeLowerBound S α (s + s' + (A.globalMapDefect (projLeft ι κ) S).toReal) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨X'', hX, hSumSpec⟩ := Elimination2.combine2 hc' hc
  rw [← PointFamily.sigmaTensor_sum_elim, Sum.elim_lam_const_lam_const] at hSumSpec
  refine lower_bound_of_fintype_witness (U := Sum.elim U U') (a := Sum.elim a a') (Sum.forall.2 ⟨hU, hU'⟩) hSumSpec
    fun hfin => ?_
  obtain ⟨h12, h0⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 h12
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h12 h0, ENNReal.toReal_add h1 h2] at this
  rw [weight_sum_elim]
  linarith [hs.resolve_left h0, hs'.resolve_left h1]

theorem HasConeLowerBound.binomialRowFactor {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {β : ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β)
    (h : A.HasConeLowerBound (mapIntMatrix g S) β s) :
    A.HasConeLowerBound S α (s + (A.globalMapDefect g S).toReal - logRowSupport g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := Elimination2.binomialRowFactor (a := fun _ => α) (b := fun _ => β) hg hab hc
  refine lower_bound_of_fintype_witness (U := Sum.elim (fun _ : κ => ⊥) U) (a := Sum.elim (fun _ => β) a)
    (Sum.forall.2 ⟨fun _ => A.bot_mem_basicSubs, hU⟩) (hc'.reindex3 (Equiv.sumAssoc ι κ (Fin n))
      (by rw [PointFamily.perm_matrix_sumAssoc_directSum, PointFamily.sigmaTensor_sum_elim, PointFamily.sigmaTensor_bot]) (by simp))
    fun hfin => ?_
  obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h0 h1] at this
  rw [weight_sum_elim, weight_bot]
  linarith [hs.resolve_left h0]

theorem HasConeLowerBound.remove_basic_tensor {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.basicSubs)
    (h : A.HasConeLowerBound (blockSum2 S (LocalModels.productSub U)) α s) :
    A.HasConeLowerBound S α (s - A.weightedEntropyBound U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  refine lower_bound_of_fintype_witness (U := Sum.elim U V) (a := Sum.elim (fun _ => α) a) (Sum.forall.2 ⟨hU, hV⟩)
    (hc.reindex3 (Equiv.sumAssoc ι μ (Fin n)) (by rw [PointFamily.perm_matrix_sumAssoc_directSum, PointFamily.sigmaTensor_sum_elim])
      (by simp)) fun hfin => ?_
  rw [weight_sum_elim]
  linarith [hs.resolve_left hfin]

end ArithmeticModel
end AuxiliaryTheory
