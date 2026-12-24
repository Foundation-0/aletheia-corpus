/- Reading edition
Defines a transfer relation between elimination chains with a gain parameter, proves
monotonicity, transitivity, reindexing, associativity and shift rules, and records
additivity properties of a weighted entropy bound.
-/

module

public import P.Auxiliary.E.EliminationAssemblyRules
public import P.Auxiliary.R.ReindexedSubmoduleSystemMembership

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
open PointFamily
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem Elimination2.reindex3 {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y}
    (h : A.Elimination2 ι S a 0 X y)
    (e : ι ≃ κ) (hT : ArithmeticModel.perm_matrix e S = T) (hb : ∀ i, b (e i) = a i) : A.Elimination2 κ T b 0 X y := by
  obtain rfl : b = fun k => a (e.symm k) := funext fun k => by simpa using hb (e.symm k)
  exact hT ▸ h.perm_matrix e

theorem mapDefect_le_blockSum (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.globalMapDefect (projLeft ι κ) S ≤
      A.globalMapDefect (projLeft (ι ⊕ μ) (κ ⊕ ν)) (perm_matrix (Equiv.sumSumSumComm ι κ μ ν) (blockSum2 S (blockSum2 T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  rw [PointFamily.leftProjectionMatrix_sum, extendedLocalDefect_reindex, extendedLocalDefect_blockDiagonal]
  exact le_self_add

theorem Elimination2.combine2 {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ}
    {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'}
    (h' : A.Elimination2 (κ ⊕ ν) (blockSum2 (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.Elimination2 (ι ⊕ μ) (blockSum2 (sharp_inequalities_and_all_degrees S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.globalMapDefect (projLeft ι κ) S + X ≤ X'' ∧
      A.Elimination2 ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (blockSum2 S (blockSum2 T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← PointFamily.flat_permuted_directSum (V := T)] at h'
  rw [← PointFamily.leftProjection_permuted_directSum (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := Elimination2.of_flat_and_projection h' h
  rw [Sum.elim_zero_zero] at hc
  refine ⟨X'', le_trans (by gcongr; exact mapDefect_le_blockSum S T T') hX,
    hc.reindex3 _ (PointFamily.perm_matrix_symm_of_eq rfl) ?_⟩
  rintro ((_ | _) | _ | _) <;> rfl

variable (A) in
def canTransfer (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.Elimination2 ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.Elimination2 κ T b 0 X' y'

namespace canTransfer
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ}
  {d d' : ℝ}

theorem mono (h : A.canTransfer S a T b d) (hd : d' ≤ d) : A.canTransfer S a T b d' := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  exact ⟨X', y', h1, by linarith, h3⟩

theorem trans (h : A.canTransfer S a T b d) (h' : A.canTransfer T b V c d') : A.canTransfer S a V c (d + d') := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  obtain ⟨X'', y'', hFirst, h2', hTLe⟩ := h' X' y' h3
  exact ⟨X'', y'', h1.trans hFirst, by linarith, hTLe⟩

theorem reindex3 (e : ι ≃ κ) (hT : perm_matrix e S = T) (hb : ∀ i, b (e i) = a i) : A.canTransfer S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.reindex3 e hT hb⟩

theorem box_assoc2 : A.canTransfer (blockSum2 (blockSum2 S T) V) (Sum.elim (Sum.elim a b) c)
    (blockSum2 S (blockSum2 T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  reindex3 _ PointFamily.perm_matrix_sumAssoc_directSum (by rintro ((_ | _) | _) <;> rfl)

theorem assoc_left : A.canTransfer (blockSum2 S (blockSum2 T V)) (Sum.elim a (Sum.elim b c))
    (blockSum2 (blockSum2 S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  reindex3 _ (PointFamily.perm_matrix_symm_of_eq PointFamily.perm_matrix_sumAssoc_directSum) (by rintro (_ | _ | _) <;> rfl)

theorem swap : A.canTransfer (blockSum2 S (blockSum2 T V)) (Sum.elim a (Sum.elim b c))
    (blockSum2 T (blockSum2 S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  reindex3 _ PointFamily.perm_matrix_sumLeftComm_directSum (by rintro (_ | _ | _) <;> rfl)

theorem left (e : ι ≃ κ) (hT : perm_matrix e S = T) (hb : ∀ i, b (e i) = a i) :
    A.canTransfer (blockSum2 S V) (Sum.elim a c) (blockSum2 T V) (Sum.elim b c) 0 :=
  reindex3 (e.sumCongr (Equiv.refl μ)) (by rw [PointFamily.perm_matrix_sumCongr_directSum, hT, PointFamily.perm_matrix_refl])
    (by rintro (i | _); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : perm_matrix e S = T) (hb : ∀ i, b (e i) = a i) :
    A.canTransfer (blockSum2 V S) (Sum.elim c a) (blockSum2 V T) (Sum.elim c b) 0 :=
  reindex3 ((Equiv.refl μ).sumCongr e) (by rw [PointFamily.perm_matrix_sumCongr_directSum, hT, PointFamily.perm_matrix_refl])
    (by rintro (_ | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.canTransfer S a S a' (α * FiniteRankModel.size2 S) := by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact fun X y hc => ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem binomialRowFactor {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.canTransfer (blockSum2 (mapIntMatrix g S) V) (Sum.elim b c) (blockSum2 (blockSum2 S ⊥) V) (Sum.elim (Sum.elim a b) c)
      (-logRowSupport g) := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := Elimination2.binomialRowFactor hg hab hc
  exact ⟨X', y', le_self_add.trans h1, by linarith, h3⟩

private theorem exists_elimination_zero {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)) :
    ∃ X, A.Elimination2 (ι ⊕ κ) S (Sum.elim 0 0) 0 X 0 := by
  obtain ⟨X, h⟩ := Elimination2.self2 S 0
  rw [zero_mul] at h
  exact ⟨X, by rw [Sum.elim_zero_zero]; exact h⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) :
    A.canTransfer (blockSum2 (flat Q) V) (Sum.elim 0 c) (blockSum2 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨xZeroBound, h0⟩ := exists_elimination_zero (blockSum2 (sharp_inequalities_and_all_degrees Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := hc.combine2 h0
  refine ⟨X'', _, le_self_add.trans (le_self_add.trans hX), by simp, hn.reindex3
    ((Equiv.refl _).sumCongr ((Equiv.sumComm Empty μ).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [PointFamily.perm_matrix_sumCongr_directSum, PointFamily.perm_matrix_refl, PointFamily.perm_matrix_trans, PointFamily.perm_matrix_sumComm_directSum, PointFamily.perm_matrix_sumEmpty_directSum]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

theorem sharp_inequalities_and_all_degrees (Q : A.M.Sub (ι ⊕ κ)) :
    A.canTransfer (blockSum2 (sharp_inequalities_and_all_degrees Q) V) (Sum.elim 0 c) (blockSum2 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨xZeroBound, h0⟩ := exists_elimination_zero (blockSum2 (ArithmeticModel.flat Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := h0.combine2 hc
  refine ⟨X'', _, le_add_self.trans hX, le_rfl, hn.reindex3
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [PointFamily.perm_matrix_sumCongr_directSum, PointFamily.perm_matrix_refl, PointFamily.perm_matrix_sumEmpty_directSum]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

end canTransfer

theorem weight_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.weightedEntropyBound (Sum.elim U U') (Sum.elim a a') = A.weightedEntropyBound U a + A.weightedEntropyBound U' a' := by
  simp [weightedEntropyBound, Fintype.sum_sum_type]

theorem weight_comp_equiv (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.weightedEntropyBound (U ∘ e) (a ∘ e) = A.weightedEntropyBound U a :=
  e.sum_comp fun i => a i * FiniteRankModel.size2 (U i) + Real.binEntropy (FiniteRankModel.size2 (U i))

theorem weight_bot (a : ι → ℝ) : A.weightedEntropyBound (fun _ => ⊥) a = 0 := by
  simp [weightedEntropyBound, FiniteRankModel.dim_bot]

theorem weight_of_isEmpty [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.weightedEntropyBound U a = 0 := by
  simp [weightedEntropyBound]

end ArithmeticModel
end AuxiliaryTheory
