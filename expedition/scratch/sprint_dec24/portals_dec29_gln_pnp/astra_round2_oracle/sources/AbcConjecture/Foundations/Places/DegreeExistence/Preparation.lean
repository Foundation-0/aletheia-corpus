module

public import AbcConjecture.Foundations.Places.DegreeExistence.Nesting
import AbcConjecture.Foundations.Places.DegreeExistence.Preparation.Words

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Arith
open SubobjectElements
variable (A : Arith) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def Prepared (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.steps) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.Closes (ι ⊕ μ) (subDirectSum S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.freshCostRowWeight U a₀ ≤ y' ∧
        A.Closes (Fin n ⊕ μ) (subDirectSum (HarderNarasimhan.directSumSub U) S') (Sum.elim a₀ a') 0 X' y'

def Closable (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ), (∀ j, U j ∈ A.steps) ∧
    A.Closes (ι ⊕ Fin n) (subDirectSum S (HarderNarasimhan.directSumSub U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.freshCostRowWeight U a)

variable {A}
private theorem prepared_iff {S : A.M.Sub ι} {B : ℝ} : A.Prepared S B ↔ A.IsPreparable S B := by
  constructor
  · rintro ⟨n, U, a, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc'⟩
  · rintro ⟨ν, _, U, a, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a ∘ e.symm, fun j => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ :=
      (h S' a').trans (Lifts.left (b := a ∘ e.symm) e (perm_familyDirectSum e U) fun i => by simp) X y hc
    exact ⟨X', y', hX, by rw [freshCostRowWeight_comp]; linarith, hc'⟩

private theorem closable_of {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.steps) (hc : A.Closes (ι ⊕ μ) (subDirectSum S (HarderNarasimhan.directSumSub U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.freshCostRowWeight U a) : A.Closable S α s := by
  let e := Fintype.equivFin μ
  obtain ⟨X', y', hX, hy, hc'⟩ := Lifts.right (b := a ∘ e.symm) e (perm_familyDirectSum e U) (fun i => by simp) X y hc
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X', y', fun j => hU _, hc', or_iff_not_imp_left.2 fun hX' => ?_⟩
  have := hs (ne_top_of_le_ne_top hX' hX)
  have := ENNReal.toReal_mono hX' hX
  rw [freshCostRowWeight_comp]
  linarith

theorem exists_prepared {S : A.M.Sub ι} (h : A.Word S) : ∃ B, A.Prepared S B :=
  (exists_isPreparable h).imp fun _ => prepared_iff.2
theorem Prepared.le {S : A.M.Sub ι} {B : ℝ} (h : A.Prepared S B) (n : ℕ) {s : ℝ}
    (hs : A.Closable (copies n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, V, c, X, y, hV, hc, hs⟩ := hs
  obtain ⟨hX, hle⟩ := ((prepared_iff.1 h).copies n).bound hV hc
  exact (hs.resolve_left hX).trans hle
theorem eTotalTorsion_ne_top (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Word S) : A.eTotalTorsion t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := exists_isPreparable (word_map (intCastMatrix₂ ℚ (Matrix.fromRows t (1 : Matrix ι ι ℤ))) h)
  exact ne_top_of_le_ne_top hB.eTotalTorsion_cut_ne_top (eTotalTorsion_le_cut_graph t S)

variable {α s s' : ℝ}
theorem Closable.mono {S : A.M.Sub ι} (h : A.Closable S α s) (hs : s' ≤ s) : A.Closable S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, hX⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, hX.imp id fun h => hs.trans h⟩
theorem Closable.perm {S : A.M.Sub ι} (h : A.Closable S α s) (e : ι ≃ κ) : A.Closable (perm e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  refine ⟨n, U, a, X, y, hU, hc.reindex (e.sumCongr (Equiv.refl _)) ?_ (by rintro (i | i) <;> rfl), hs⟩
  rw [perm_sumCongr, perm_refl]
theorem Closable.closable_mul_length (S : A.M.Sub ι) (α : ℝ) : A.Closable S α (α * FiniteLengthSystem.lg S) := by
  obtain ⟨X, hc⟩ := Closes.closes_by_unit_columns S α
  refine closable_of (μ := Empty) (U := isEmptyElim) (a := 0) isEmptyElim (hc.reindex (Equiv.sumEmpty ι Empty).symm
    (perm_symm perm_sumEmpty) fun _ => rfl) fun _ => ?_
  rw [freshCostRowWeight_empty, sub_zero]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
theorem Closable.nest {S : A.M.Sub (ι ⊕ κ)} (h' : A.Closable (flat S) α s') (h : A.Closable (sharp S) α s) :
    A.Closable S α (s + s' + (A.eTotalTorsion (fstProjMatrix ι κ) S).toReal) := by
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X'', hX, hc''⟩ := hc'.nest_frame hc
  have hα : Sum.elim (fun _ : ι => α) (fun _ : κ => α) = fun _ => α := Sum.elim_const_const α
  rw [← tensorDirectSum_elim_eq_subDirectSum, hα] at hc''
  refine closable_of (Sum.forall.2 ⟨hU, hU'⟩) hc'' fun hfin => ?_
  obtain ⟨h₁, hXf⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨hX'f, hτ⟩ := ENNReal.add_ne_top.1 h₁
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h₁ hXf, ENNReal.toReal_add hX'f hτ] at hle
  have := hs.resolve_left hXf
  have := hs'.resolve_left hX'f
  rw [freshCostRowWeight_elim]
  linarith
theorem Closable.gate {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {β : ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β) (h : A.Closable (img g S) β s) :
    A.Closable S α (s + (A.eTotalTorsion g S).toReal - sumLogRowSupport g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hc.gate (a := fun _ => α) hg hab
  have hc'' := hc'.reindex (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => β) a)) _ perm_assoc
    (by rintro ((i | i) | i) <;> rfl)
  rw [← tensorDirectSum_bot, ← tensorDirectSum_elim_eq_subDirectSum] at hc''
  refine closable_of (Sum.forall.2 ⟨fun _ => A.bot_mem_steps, hU⟩) hc'' fun hfin => ?_
  obtain ⟨hXf, hτ⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add hXf hτ] at hle
  have := hs.resolve_left hXf
  rw [freshCostRowWeight_elim, freshCostRowWeight_bot]
  linarith
theorem Closable.fresh {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.steps)
    (h : A.Closable (subDirectSum S (HarderNarasimhan.directSumSub U)) α s) : A.Closable S α (s - A.freshCostRowWeight U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  have hc' := hc.reindex (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => α) a)) _ perm_assoc
    (by rintro ((i | i) | i) <;> rfl)
  rw [← tensorDirectSum_elim_eq_subDirectSum] at hc'
  refine closable_of (Sum.forall.2 ⟨hU, hV⟩) hc' fun hfin => ?_
  have := hs.resolve_left hfin
  rw [freshCostRowWeight_elim]
  linarith

end Arith
end AbcFoundations
