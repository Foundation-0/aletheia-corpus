/- Reading edition
Relates kernels of left projections to right inclusions of flattened subobjects, splits
dimension across ι ⊕ κ, and combines local and global map defects to assemble an
elimination step over the sum.
-/

module

public import P.Auxiliary.M.MatrixActionMembershipLemmas
import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Foundations
open ArithmeticModel
variable {A : ArithmeticModel} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem arithmeticAction_fstProjection (x : ι ⊕ κ → A.M.W) :
    act2 A.M.W (intMatrixCast ℚ (projLeft ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arithmeticAction_apply, projLeft, intMatrixCast]

omit [Fintype ι] in
theorem arithmeticAction_sndInclusion (z : κ → A.M.W) :
    act2 A.M.W (intMatrixCast ℚ (inclRight ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  ext (i | k) <;> simp [arithmeticAction_apply, inclRight, intMatrixCast]

theorem inr_transpose_mul_inr [DecidableEq κ] : (inclRight ι κ).transpose * inclRight ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, inclRight, Matrix.one_apply, Fintype.sum_sum_type, eq_comm]

theorem reindex_eq_commutant (S : A.M.Sub (ι ⊕ κ)) : infKer (projLeft ι κ) S = mapIntMatrix (inclRight ι κ) (flat S) := by
  ext x
  simp only [Submodule.mem_inf, SubmoduleModel.Sub.mem_comap2, Submodule.mem_bot, SubmoduleModel.Sub.mem_map2, arithmeticAction_fstProjection,
    arithmeticAction_sndInclusion]
  refine ⟨fun ⟨hx, h0⟩ => ⟨fun k => x (.inr k), ?_⟩, ?_⟩
  · have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      ext (i | k)
      exacts [by simpa [arithmeticAction_fstProjection] using (congrFun h0 i).symm, rfl]
    exact ⟨e ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, (Submodule.mem_bot ℚ).2 (by rw [arithmeticAction_fstProjection]; rfl)⟩

theorem map_inr_injective {T T' : A.M.Sub κ} (h : mapIntMatrix (inclRight ι κ) T = mapIntMatrix (inclRight ι κ) T') :
    T = T' := by
  classical
  have key (T : A.M.Sub κ) : mapIntMatrix (inclRight ι κ).transpose (mapIntMatrix (inclRight ι κ) T) = T := by
    rw [intMap_intMap, inr_transpose_mul_inr, mapIntMatrix, castMatrix_one, SubmoduleModel.Sub.map_one2]
  rw [← key T, h, key]

theorem dim_eq_projection_add_flat (S : A.M.Sub (ι ⊕ κ)) :
    FiniteRankModel.size2 S = FiniteRankModel.size2 (sharp_inequalities_and_all_degrees S) + FiniteRankModel.size2 (flat S) := by
  classical
  rw [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (projLeft ι κ)) S]
  change _ + FiniteRankModel.size2 (infKer (projLeft ι κ) S) = _
  rw [reindex_eq_commutant, mapIntMatrix, dim_map_eq_of_left_inv (s := intMatrixCast ℚ (inclRight ι κ).transpose)
    (by rw [← castMatrix_mul, inr_transpose_mul_inr, castMatrix_one])]

theorem kernel_map_eq_map_kernel_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    infKer s (mapIntMatrix t S) = mapIntMatrix t (infKer (s * t) S) := by
  dsimp only [infKer, mapIntMatrix]
  rw [castMatrix_mul, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap]

section BlockMatrices
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : projLeft ι κ' * p = projLeft ι κ) (h₂ : p * inclRight ι κ = inclRight ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem projection_map_eq : sharp_inequalities_and_all_degrees (mapIntMatrix p S) = sharp_inequalities_and_all_degrees S := by
  show mapIntMatrix _ (mapIntMatrix p S) = mapIntMatrix _ S
  rw [intMap_intMap, h₁]

include h₂

theorem flat_map_eq_map_flat : flat (mapIntMatrix p S) = mapIntMatrix q (flat S) := by
  apply map_inr_injective (ι := ι)
  rw [← reindex_eq_commutant, kernel_map_eq_map_kernel_mul, h₁, reindex_eq_commutant, intMap_intMap, h₂, intMap_intMap]

theorem dim_drop_eq_flat_dim_drop :
    FiniteRankModel.size2 S - FiniteRankModel.size2 (mapIntMatrix p S) = FiniteRankModel.size2 (flat S) - FiniteRankModel.size2 (mapIntMatrix q (flat S)) := by
  rw [dim_eq_projection_add_flat S, dim_eq_projection_add_flat (mapIntMatrix p S), projection_map_eq h₁, flat_map_eq_map_flat h₁ h₂]
  ring

theorem local_defect_block_le (ℓ : Nat.Primes) :
    A.localMapDefect ℓ (projLeft ι κ) S + A.localMapDefect ℓ q (flat S) ≤
      A.localMapDefect ℓ (projLeft ι κ') (mapIntMatrix p S) + A.localMapDefect ℓ p S := by
  classical
  have e := extendedLocalDefect_mul_add_rel ℓ (projLeft ι κ') p S
  rw [h₁] at e
  rw [← e]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [reindex_eq_commutant, reindex_eq_commutant, flat_map_eq_map_flat h₁ h₂, lift_map_of_left_inverse ℓ inr_transpose_mul_inr,
    lift_map_of_left_inverse ℓ inr_transpose_mul_inr, SubmoduleModel.Sub.map_map2, h₂, ← SubmoduleModel.Sub.map_map2,
    (A.pl ℓ).T.rel_map_eq inr_transpose_mul_inr]
  rfl

theorem global_defect_block_le :
    A.globalMapDefect (projLeft ι κ) S + A.globalMapDefect q (flat S) ≤ A.globalMapDefect (projLeft ι κ') (mapIntMatrix p S) + A.globalMapDefect p S := by
  exact tsum_log_weighted_add_le fun ℓ => local_defect_block_le h₁ h₂ S ℓ

end BlockMatrices

def optionSumEquiv2 (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem projection_mul_block_elimination (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    projLeft ι κ' * eliminationMatrix (optionSumEquiv2 ι e) (Sum.elim 0 v) = projLeft ι κ := by
  classical
  ext i (i' | k)
  · simp [Matrix.mul_apply, projLeft, eliminationMatrix, optionSumEquiv2, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, projLeft, eliminationMatrix, optionSumEquiv2]

theorem block_elimination_mul_inr (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    eliminationMatrix (optionSumEquiv2 ι e) (Sum.elim 0 v) * inclRight ι κ = inclRight ι κ' * eliminationMatrix e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | m <;> cases o <;> simp [Matrix.mul_apply, inclRight, eliminationMatrix, optionSumEquiv2]

theorem of_flat_and_projection {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.Elimination2 κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S)
    (h : A.Elimination2 ι (sharp_inequalities_and_all_degrees S) a c X y) :
    ∃ X'', X' + A.globalMapDefect (projLeft ι κ) S + X ≤ X'' ∧
      A.Elimination2 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  induction h' with
  | nil κ T a' c' =>
    obtain ⟨h0, hS⟩ := defect_zero_of_reindex (Equiv.sumEmpty ι κ).symm (t := projLeft ι κ)
      (by
        ext i (j | j)
        · simp only [projLeft, equivMatrix]
          split_ifs <;> simp_all
        · exact isEmptyElim j) h
    refine ⟨X, by simp [h0], ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' hWitness _ ih =>
    subst hT
    have h₁ := projection_mul_block_elimination (ι := ι) e v
    have h₂ := block_elimination_mul_inr (ι := ι) e v
    obtain ⟨X₁, hX, hr⟩ := ih _ (flat_map_eq_map_flat h₁ h₂ S).symm (by rwa [projection_map_eq h₁])
    have key := Elimination2.step (optionSumEquiv2 ι e) (Sum.elim 0 v) S (Sum.elim a a')
      (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hk; exacts [(hk rfl).elim, hWitness k hk])
      (by convert hr using 1 <;> ext (i | k) <;> simp [optionSumEquiv2] <;> congr)
    have hn : optionSumEquiv2 ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert key using 1; rw [hn, dim_drop_eq_flat_dim_drop h₁ h₂ S]; simp only [Sum.elim_inr]; ring⟩
    calc _ = (A.globalMapDefect (projLeft ι _) S + A.globalMapDefect (eliminationMatrix e v) (flat S)) + (X' + X) := by ring
      _ ≤ _ := add_le_add (global_defect_block_le h₁ h₂ S) le_rfl
      _ = _ + (X' + A.globalMapDefect (projLeft ι _) (mapIntMatrix (eliminationMatrix (optionSumEquiv2 ι e) (Sum.elim 0 v)) S) + X) := by
        ring
      _ ≤ _ := add_le_add le_rfl hX

end Foundations
end AuxiliaryTheory
