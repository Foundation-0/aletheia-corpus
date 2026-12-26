/- Reading edition
Defines when a submodule family has a basic entropy bound through transfer to tensors of
basic one-dimensional pieces, then proves stability under permutation, block sums,
replication and injective integer maps, giving bounds for generated families.
-/

module

public import P.Auxiliary.E.EliminationTransferRelation

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
open PointFamily
variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def hasBasicBound (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.basicSubs) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.canTransfer (blockSum2 S S') (Sum.elim 0 a') (blockSum2 (LocalModels.productSub U) S') (Sum.elim a₀ a')
        (A.weightedEntropyBound U a₀ - B)

namespace hasBasicBound
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem of_mem_basicSubs {U : A.M.Sub Unit} (hU : U ∈ A.basicSubs) :
    A.hasBasicBound U (A.weightedEntropyBound (fun _ : Unit => U) 0) :=
  ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun _ _ => by
    rw [sub_self, PointFamily.constPow_unit_eq]
    exact canTransfer.reindex3 (Equiv.refl _) PointFamily.perm_matrix_refl fun _ => rfl⟩

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.hasBasicBound S 0 :=
  ⟨ι, inferInstance, fun _ => ⊥, 0, fun _ => A.bot_mem_basicSubs, fun _ _ => by
    rw [weight_of_isEmpty, sub_zero, PointFamily.eq_of_isEmpty (LocalModels.productSub _) S]
    exact canTransfer.reindex3 (Equiv.refl _) PointFamily.perm_matrix_refl fun _ => rfl⟩

theorem of_transfer (h : A.hasBasicBound S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.canTransfer (blockSum2 T S') (Sum.elim 0 a') (blockSum2 S S') (Sum.elim 0 a') 0) : A.hasBasicBound T B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' =>
    ((hT S' a').trans (hL S' a')).mono (zero_add _).ge⟩

theorem perm_matrix (h : A.hasBasicBound S B) (e : ι ≃ κ) : A.hasBasicBound (perm_matrix e S) B :=
  h.of_transfer fun _ _ => canTransfer.left e.symm (PointFamily.perm_matrix_symm_of_eq rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.hasBasicBound Q B) : A.hasBasicBound (flat Q) B :=
  h.of_transfer fun _ _ => canTransfer.flat Q

theorem sharp_inequalities_and_all_degrees {Q : A.M.Sub (ι ⊕ κ)} (h : A.hasBasicBound Q B) : A.hasBasicBound (sharp_inequalities_and_all_degrees Q) B :=
  h.of_transfer fun _ _ => canTransfer.sharp_inequalities_and_all_degrees Q

theorem blockSum2 (h : A.hasBasicBound S B) (h' : A.hasBasicBound T B') : A.hasBasicBound (blockSum2 S T) (B + B') := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨ν', _, U', auxCoeffs, hU', hL'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim auxCoeffs a₀, ?_, fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU' j, hU j]
  · rw [PointFamily.sigmaTensor_sum_elim, weight_sum_elim, ← Sum.elim_zero_zero]
    refine ((((canTransfer.box_assoc2.trans (hL _ _)).trans canTransfer.swap).trans (hL' _ _)).trans
      canTransfer.assoc_left).mono ?_
    linarith

theorem replicate2 (h : A.hasBasicBound S B) (n : ℕ) : A.hasBasicBound (replicate2 n S) (n * B) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact empty _
  | succ n ih =>
    rw [← PointFamily.repeatedCopies_succ, Nat.cast_succ, add_one_mul, add_comm (_ * B)]
    exact (h.blockSum2 ih).perm_matrix _

theorem commutant_bound_of_pow_sub (h : A.hasBasicBound S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ B', A.hasBasicBound (mapIntMatrix g S) B' := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  refine ⟨A.weightedEntropyBound (Sum.elim U fun _ : κ => ⊥) (Sum.elim (fun j => a₀ j + r) 0) -
      (-logRowSupport g - r * FiniteRankModel.size2 S + (A.weightedEntropyBound U a₀ - B) + r * FiniteRankModel.size2 (LocalModels.productSub U)),
    ν ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, Sum.elim (fun j => a₀ j + r) 0, ?_,
    fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU j, A.bot_mem_basicSubs]
  rw [sub_sub_cancel, PointFamily.sigmaTensor_sum_elim, PointFamily.sigmaTensor_bot]
  refine ((((((canTransfer.binomialRowFactor (a := fun _ => r) hg fun k i _ => by simpa using hr (k, i)).trans
    canTransfer.box_assoc2).trans
    (canTransfer.shift (-r) (a' := Sum.elim 0 (Sum.elim (fun _ => -r) fun m => a' m - r)) ?_)).trans
    (hL _ _)).trans (canTransfer.shift r ?_)).trans canTransfer.assoc_left).mono (le_of_eq ?_)
  iterate 2 rintro (_ | _ | _) <;> simp [sub_eq_add_neg]
  simp only [FiniteRankModel.dim_sum]
  ring

theorem bound (h : A.hasBasicBound S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.basicSubs) {c : μ → ℝ} {X y}
    (hc : A.Elimination2 (ι ⊕ μ) (ArithmeticModel.blockSum2 S (LocalModels.productSub V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.weightedEntropyBound V c ≤ B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hL (LocalModels.productSub V) c X y hc
  rw [← PointFamily.sigmaTensor_sum_elim] at hc'
  obtain ⟨witness, hle⟩ := hc'.ne_top_and_to_real_add_le (by rintro (j | j); exacts [hU j, hV j])
  rw [weight_sum_elim] at hle
  have := ENNReal.toReal_mono witness hX
  exact ⟨ne_top_of_le_ne_top witness hX, by linarith⟩

theorem mapDefect_ne_top {Q : A.M.Sub (ι ⊕ κ)} (h : A.hasBasicBound Q B) : A.globalMapDefect (projLeft ι κ) Q ≠ ∞ := by
  obtain ⟨X₁, h₁⟩ := Elimination2.self2 (ArithmeticModel.flat Q) 0
  obtain ⟨X₂, h₂⟩ := Elimination2.self2 (ArithmeticModel.sharp_inequalities_and_all_degrees Q) 0
  obtain ⟨X, hX, hQ⟩ := h₁.of_flat_and_projection h₂
  rw [Sum.elim_zero_zero] at hQ
  have hc := hQ.reindex3 (Equiv.sumEmpty (ι ⊕ κ) Empty).symm
    (PointFamily.perm_matrix_symm_of_eq (PointFamily.perm_matrix_sumEmpty_directSum (S := Q) (T := LocalModels.productSub fun _ : Empty => ⊥)))
    (b := Sum.elim 0 0) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound (fun j : Empty => j.elim) hc).1
    ((le_add_self.trans le_self_add).trans hX)

end hasBasicBound

theorem exists_bound_of_generated {S : A.M.Sub ι} (h : A.Generated S) : ∃ B, A.hasBasicBound S B :=
  generated_induction (P := fun _ _ S => ∃ B, A.hasBasicBound S B) (fun _ hU => ⟨_, hasBasicBound.of_mem_basicSubs hU⟩)
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.blockSum2 h'⟩) (fun e _ _ ⟨B, h⟩ => ⟨B, h.perm_matrix e⟩)
    (fun _ _ _ hg ⟨_, h⟩ => h.commutant_bound_of_pow_sub hg) (fun _ _ ⟨B, h⟩ => ⟨⟨B, h.flat⟩, ⟨B, h.sharp_inequalities_and_all_degrees⟩⟩) h

theorem mapDefect_le_graph [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalMapDefect t S ≤ A.globalMapDefect (projLeft κ ι) (mapIntMatrix (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  have hs : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  have := A.extendedLocalDefect_mul_le ℓ (projLeft κ ι) (Matrix.fromRows t 1) S
  rwa [PointFamily.leftProjectionMatrix_mul_fromRows, A.extendedLocalDefect_of_left_inverse ℓ hs, add_zero] at this

end ArithmeticModel
end AuxiliaryTheory
