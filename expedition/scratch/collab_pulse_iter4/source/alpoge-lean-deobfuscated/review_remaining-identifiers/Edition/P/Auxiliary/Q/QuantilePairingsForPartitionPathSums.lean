/- Reading edition
From IsLimitRelation F r, proves IsGaussianRealizable for scaleOrTop via quantileInner
on comparable normal paths and admissible x, x' with x.add x' on disjoint I, I'.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimits
public import P.Auxiliary.E.EuclideanTaggedMatrixLimit
import P.Auxiliary.P.PartitionChainProductCoordinates
import P.Auxiliary.C.CoordinateModelLimitTransfer

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open PartitionModels

variable {F : Flat} {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : IsLimitRelation F r)
include h

theorem IsLimitRelation.gaussianRealizable_quantileInner_of_comparable (I : Finset BinaryIndex) (x : Bool → PartitionPath BinaryIndex) (hx : ∀ j, (x j).IsPosAdapted)
    (hc : PartitionPath.ComparableOn I (x false) (x true)) :
    IsGaussianRealizable r (fun j => scaleOrTop (x j)) (fun j => scaleOrTop (x j)) fun j j' => PartitionPath.quantileInner I (x j) (x j') := by
  have hon : ∀ o, IsAdmissible I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : PartitionChain I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.HasThresholds (x o) (ξ o) := by
    obtain ⟨c, ξ, xi1, h₀, h₁⟩ := exists_common_chain_thresholds (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ xi1, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := exists_chain_realizations c
  refine criterion_of_coordinate_model_limits F n c.e c.entropy_drop_pos hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).quantileInner (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨scaleOrTop (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨scaleOrTop (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).scaleOrTop _) fun i => (hon _).scaleOrTop _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have target_matches : ∀ o (y : ℝ≥0), AttachEquiv (canonicalConfig I j (scaleOrTop (x o) y)) ((productConfig (n j) j ((y : ℝ) • ξ o)).comap2 R.e) :=
    fun o y => R.target_matches ((hξ o).shift3 y.2) ((hon o).scaleOrTop y).1.1
  exact (matrix_ex_eq_of_attach_equiv F one_pos (fun k => (target_matches _ _).up _) (fun i => (target_matches _ _).up _) m).trans
    (ex_matrix_pair_comap_equiv F R.e 1 1 (fun k => (productConfig (n j) j _).up _) (fun i => (productConfig (n j) j _).up _) m)

theorem IsLimitRelation.add (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : IsAdmissible I x) (hx' : IsAdmissible I' x') (hd : Disjoint I I') :
    IsGaussianRealizable r (fun j => scaleOrTop (![x, x', x.add x'] j)) (fun j => scaleOrTop (![x, x', x.add x'] j))
      !![PartitionPath.quantileInner I x x, 0, PartitionPath.quantileInner I x x;
        0, PartitionPath.quantileInner I' x' x', PartitionPath.quantileInner I' x' x';
        PartitionPath.quantileInner I x x, PartitionPath.quantileInner I' x' x', PartitionPath.quantileInner I x x + PartitionPath.quantileInner I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := exists_common_chain_thresholds hx hx hx.comparable_self
  obtain ⟨c', xiPrime, -, hCSpec, -⟩ := exists_common_chain_thresholds hx' hx' hx'.comparable_self
  obtain ⟨n, hR, hn⟩ := exists_chain_realizations c
  obtain ⟨n', hR', hn'⟩ := exists_chain_realizations c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → PartitionPath BinaryIndex × PartitionPath BinaryIndex := fun o y => (scaleOrTop x (y * α o), scaleOrTop x' (y * α' o))
  have hz : ∀ o y, IsAdmissible I (z o y).1 ∧ IsAdmissible I' (z o y).2 := fun o y => ⟨hx.scaleOrTop _, hx'.scaleOrTop _⟩
  have hPairAddEq : ∀ o y, (z o y).1.add (z o y).2 = scaleOrTop (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : PartitionPath BinaryIndex, scaleOrTop w 0 = PartitionPath.zeroPath := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, add_zero2, scaleOrTop_add]
  refine criterion_of_coordinate_model_limits F (fun j => appendFin (n j) (n' j)) (appendFin c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => appendFin (α o • ξ) (α' o • xiPrime)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [append_apply_fin_sum_equiv]
    exacts [c.entropy_drop_pos p, c'.entropy_drop_pos p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [append_apply_fin_sum_equiv]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [append_apply_fin_sum_equiv]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (hCSpec.nonneg p)]
  · rw [sum_fin_add_eq_sum_parts, hξ.quantileInner hξ hx hx, hCSpec.quantileInner hCSpec hx' hx']
    simp only [append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨scaleOrTop (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨scaleOrTop (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => hPairAddEq _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => hPairAddEq _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendsto_of_mul_sandwich (by simpa only [hPairAddEq] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (eventual_disjoint_path_estimate F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have target_matches : ∀ o (y : ℝ≥0), ∃ e, AttachEquiv ((canonicalConfig I j (z o y).1).mul (canonicalConfig I' j (z o y).2)) e ∧
      AttachEquiv e ((productConfig (appendFin (n j) (n' j)) j ((y : ℝ) • appendFin (α o • ξ) (α' o • xiPrime))).comap2
        ((R.e.prodCongr R'.e).trans (appendCoordinatesEquiv (n j) (n' j)))) := fun o y => by
    rw [smul_append, smul_smul, smul_smul]
    exact R.exists_product_comparison_bridge R' (hξ.shift3 (mul_nonneg y.2 (hα o).1)) (hCSpec.shift3 (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using target_matches
  exact ((matrix_ex_eq_of_attach_equiv F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (matrix_ex_eq_of_attach_equiv F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (ex_matrix_pair_comap_equiv F _ 1 1 (fun k => (productConfig _ j _).up _) (fun i => (productConfig _ j _).up _) m)

end AuxiliaryTheory.PlanarValuation
