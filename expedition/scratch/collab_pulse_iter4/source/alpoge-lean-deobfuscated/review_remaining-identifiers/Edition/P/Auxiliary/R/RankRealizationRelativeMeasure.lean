/- Reading edition
Builds a relative measure from rational submodule systems and relates single-column high
and low elements to U and K. Shows that shifting tags scales relations by exponential
factors.
-/

module

public import P.Auxiliary.T.TaggedMatrixRankRealizations
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.Auxiliary.T.TaggedLatticeModelSplitting

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SubmoduleEstimates

def unitRelativeMeasure (M : StrictMeasuredSystem.{0} ℚ) : RelativeMeasure (M.toSubmoduleModel.Sub Unit) where
  rel := M.rel
  of_le := M.rel_eq_zero_of_le
  inf := M.rel_refl
  sup A B := by simpa only [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

private theorem ones_unit_matrix_eq_one : (Matrix.of fun _ _ => (1 : ℚ) : Matrix Unit Unit ℚ) = 1 := by
  ext; simp

private theorem sigma_ones_eq_sup {ι : Type} [Fintype ι] {M : SubmoduleModel.{0} ℚ} (U : ι → M.Sub Unit) :
    span2 (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) U = univ.sup U := by
  simp only [span2, SubmoduleModel.Sub.mapVector, Matrix.of_apply, ones_unit_matrix_eq_one, SubmoduleModel.Sub.map_one2]

private theorem interpolation_ones_eq_inf {κ : Type} [Fintype κ] {M : SubmoduleModel.{0} ℚ} (K : κ → M.Sub Unit) :
    matrixComapInf (Matrix.of fun _ (_ : Unit) => (1 : ℚ)) K = univ.inf K :=
  Finset.inf_congr rfl fun k _ =>
    (congrArg (fun t : Matrix Unit Unit ℚ => (K k).comap2 t) ones_unit_matrix_eq_one).trans (SubmoduleModel.Sub.comap_one _)

section cmFieldPropertiesProof
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixRank C R} {ι κ integerShift : Type}
  [Fintype ι] [Fintype κ] [Fintype integerShift]

private theorem high_const (ρ : RankRealization r) (u : C) : ρ.high (fun _ : Unit => u) = ρ.U u := by
  simp [RankRealization.high]

private theorem low_const (ρ : RankRealization r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [RankRealization.low]

theorem compare_high_inf_low_sup_base (ρ : RankRealization r) (ρ' : RankRealization r') (b₀ : integerShift → R) (a : ι → C) (b : κ → R) :
    ρ.CorrespondingSubmodules ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := RankRealization.CorrespondingSubmodules.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b
    (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) (Matrix.of fun _ (_ : Unit) => (1 : ℚ))
    (1 : Matrix Unit Unit ℚ)
  simp only [sigma_ones_eq_sup, interpolation_ones_eq_inf, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.pow_unit] at h
  exact h

theorem compare_U_sup_base (ρ : RankRealization r) (ρ' : RankRealization r') (b₀ : integerShift → R) (u : C) :
    ρ.CorrespondingSubmodules ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [high_const, RankRealization.low] using
    compare_high_inf_low_sup_base ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem compare_high_inf_K_sup_base (ρ : RankRealization r) (ρ' : RankRealization r') (b₀ : integerShift → R) (a : ι → C) (k : R) :
    ρ.CorrespondingSubmodules ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa only [low_const] using compare_high_inf_low_sup_base ρ ρ' b₀ a (fun _ : Unit => k)

theorem high_option (ρ : RankRealization r) (u : C) (a : ι → C) :
    ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a := by
  simp [RankRealization.high, univ_option, Finset.insertNone, Function.comp_def]

theorem low_option (ρ : RankRealization r) (k : R) (b : κ → R) :
    ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b := by
  simp [RankRealization.low, univ_option, Finset.insertNone, Function.comp_def]

theorem high_pair (ρ : RankRealization r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [RankRealization.high, Finset.univ_fin2]

theorem low_pair (ρ : RankRealization r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [RankRealization.low, Finset.univ_fin2]

theorem rank_nonneg3 (r : OrderedMatrixRank C R) (b : κ → R) (a : ι → C) : 0 ≤ r.onesRank b a :=
  NNReal.coe_nonneg _

theorem rank_repeat_column (ρ : RankRealization r) (b : κ → R) (a : ι → C) (i : ι) :
    r.onesRank b (fun o : Option ι => o.elim (a i) a) = r.onesRank b a := by
  have hi : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (Finset.mem_univ i)
  have h := ρ.rel_high_low_eq_ofReal (fun o : Option ι => o.elim (a i) a) b
  rw [high_option, sup_eq_right.2 hi, ρ.rel_high_low_eq_ofReal] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (rank_nonneg3 _ _ _) (rank_nonneg3 _ _ _)).1 h).symm

theorem rank_repeat_row (ρ : RankRealization r) (b : κ → R) (a : ι → C) (k : κ) :
    r.onesRank (fun o : Option κ => o.elim (b k) b) a = r.onesRank b a := by
  have hk : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (Finset.mem_univ k)
  have h := ρ.rel_high_low_eq_ofReal a (fun o : Option κ => o.elim (b k) b)
  rw [low_option, inf_eq_right.2 hk, ρ.rel_high_low_eq_ofReal] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (rank_nonneg3 _ _ _) (rank_nonneg3 _ _ _)).1 h).symm

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : RankRealization r) (ρ' : RankRealization r')
include hN

theorem rel_inf_sup_eq_of_row_le (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have key {r₀ : OrderedMatrixRank C R} (σ : RankRealization r₀) :
      σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b)) (σ.U u ⊔ σ.K k) =
        σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b))
          (σ.U u ⊔ σ.low b ⊔ (σ.high ![u₀, u] ⊓ σ.K k ⊔ σ.low b)) :=
    (unitRelativeMeasure σ.M).rel_sup_restrict_to_inf
      (by rw [high_pair]; exact inf_le_left.trans (sup_le_sup_right le_sup_left _))
      (by rw [high_pair]; exact le_sup_right)
      ((Finset.inf_le (f := σ.K ∘ b) (Finset.mem_univ i)).trans (σ.monoRight hi))
  rw [key ρ', key ρ, RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure hN ((compare_U_sup_base ρ ρ' b u₀).inf (compare_U_sup_base ρ ρ' b u₁))
    ((compare_U_sup_base ρ ρ' b u).sup (compare_high_inf_K_sup_base ρ ρ' b ![u₀, u] k)), ENNReal.coe_one, one_mul]

theorem rel_sup_inf_eq_of_column_le (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  have key {r₀ : OrderedMatrixRank C R} (σ : RankRealization r₀) :
      σ.M.rel (σ.K k ⊓ σ.U u) (σ.K k₀ ⊓ σ.high a ⊔ σ.K k₁ ⊓ σ.high a) =
        σ.M.rel (σ.high (fun _ : Unit => u) ⊓ σ.K k ⊔ σ.low fun _ : Unit => k₀)
          (σ.high a ⊓ σ.K k₀ ⊔ σ.low (fun _ : Unit => k₀) ⊔
            (σ.high a ⊓ σ.K k₁ ⊔ σ.low fun _ : Unit => k₀)) := by
    rw [high_const, low_const, inf_comm (σ.U u), inf_comm (σ.high a), inf_comm (σ.high a),
      ← sup_sup_distrib_right]
    exact (unitRelativeMeasure σ.M).rel_eq_rel_sup_of_inf_le (S := σ.high a)
      (inf_le_right.trans
        ((σ.monoLeft hi).trans (Finset.le_sup (f := σ.U ∘ a) (Finset.mem_univ i))))
      (sup_le inf_le_right inf_le_right) le_sup_left
  rw [key ρ', key ρ, RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure hN (compare_high_inf_K_sup_base ρ ρ' _ _ k)
    ((compare_high_inf_K_sup_base ρ ρ' _ a k₀).sup (compare_high_inf_K_sup_base ρ ρ' _ a k₁)), ENNReal.coe_one, one_mul]
end cmFieldPropertiesProof

def tagShiftOrderHom (C : Type) (c : ℝ) : Tag C →o Tag C :=
  ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem neg_up_eq_up_neg {C : Type} (c : ℝ) (t : Tag C) : (t.up c).neg2 = t.neg2.up (-c) :=
  Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : TaggedMatrixRank C R} (h : r.IsEigen) (ρ : RankRealization r) {ι κ : Type} [Fintype ι]
  [Fintype κ]
include h

theorem pull_shift_both_N (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (tagShiftOrderHom C c) (tagShiftOrderHom R c)).N b a m = 1 * r.N b a m := by
  show r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m = 1 * r.N b a m
  rw [one_mul]
  apply NNReal.eq
  rw [h.row, h.col, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem rel_high_shift (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) =
      .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq_ofReal, ρ.rel_high_low_eq_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.col b a _ c)

theorem rel_low_shift (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) =
      .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_high_low_eq_ofReal, ρ.rel_high_low_eq_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row b a _ c)

end AuxiliaryTheory.PlanarValuation.SubmoduleEstimates
