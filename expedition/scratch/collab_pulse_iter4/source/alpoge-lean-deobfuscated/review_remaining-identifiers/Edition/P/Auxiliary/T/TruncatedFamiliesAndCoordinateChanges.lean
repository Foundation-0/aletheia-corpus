/- Reading edition
Constructs truncations of saturated families, computes their values from asymptotic
growth, and relates truncations after invertible coordinate changes to point evaluation.
-/

module

public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegree
public import P.Auxiliary.P.PolynomialMatricesAndSaturation

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialTruncation
open SubmoduleModel.Sub FiniteRankModel
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M)

theorem invariants_eq_of_values_eq {N : FiniteRankModel.{0} K} {𝔞 : SaturatedFamily N} {𝔟 : SaturatedFamily M} (h : ∀ e,
    relativeDimension (𝔞.b e) = relativeDimension (𝔟.b e)) :
    𝔞.growthRate = 𝔟.growthRate ∧ (𝔞.HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ 𝔞.degree4 = 𝔟.degree4 := by
  simp only [SaturatedFamily.HasFiniteDegree, SaturatedFamily.degree4, SaturatedFamily.growthRate, h, and_self]

theorem tendsto_value_shift_sub (q : ℕ) : Tendsto (fun e => relativeDimension (𝔟.b (e + q)) - relativeDimension (𝔟.b e)) atTop (𝓝 (q * 𝔟.growthRate)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.tendsto_dim_diff_growthRate.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.growthRate]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def truncatedFamily (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem monotone_truncated_images (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [trunc_eq_mulMatrix_one q e, ← trunc_mul_mulMatrix (e' := e + 1) (by simp), ← SubmoduleModel.Sub.map_map2]
    exact map_mono2 _ (map_poly_le_of_stable 𝔟.sat.mul fun j hj => by simp; omega)

theorem map_poly_le_truncatedFamily (p : K[X]) (e q : ℕ) : (𝔟.b e).map (multMatrix p e q) ≤ truncatedFamily 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← trunc_mul_mulMatrix le_rfl q, ← SubmoduleModel.Sub.map_map2]
  exact map_mono2 _ (map_poly_le_of_stable 𝔟.sat.mul fun j hj => by omega)

theorem val_truncatedFamily (q : ℕ) : relativeDimension (truncatedFamily 𝔟 q) = q * 𝔟.growthRate := by
  have h := (CompleteValuedLattice.tendsto_val_iSup (L := M.Sub (Fin q)) (monotone_truncated_images 𝔟 q)).comp
      (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (tendsto_value_shift_sub 𝔟 q)
  rw [dim_eq_map_add_comap_of_exact (comap_X_pow_bot q e) (ker_trunc_eq_range_X_pow q e) (𝔟.b (e + q)),
    (ExactPolynomialComap.X_pow2 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem map_trunc_truncatedFamily {q q' : ℕ} (h : q ≤ q') : (truncatedFamily 𝔟 q').map (trunc K q q') = truncatedFamily 𝔟 q := by
  simp only [truncatedFamily, map_iSup2, SubmoduleModel.Sub.map_map2, trunc_mul_trunc h]

theorem map_mul_X_pow_le_truncatedFamily (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (truncatedFamily 𝔟 q).map (multMatrix (r * X ^ i) q n) ≤ truncatedFamily 𝔟 n := by
  simp only [truncatedFamily, map_iSup2, SubmoduleModel.Sub.map_map2, mulMatrix_mul_X_pow_mul_trunc r hn]
  exact iSup_le fun e => map_poly_le_truncatedFamily 𝔟 _ e n

theorem map_poly_truncatedFamily_le (r : K[X]) (q : ℕ) : (truncatedFamily 𝔟 q).map (multMatrix r q q) ≤ truncatedFamily 𝔟 q := by
  simpa using map_mul_X_pow_le_truncatedFamily 𝔟 r (i := 0) (le_refl q)

theorem comap_X_pow_truncatedFamily (q i : ℕ) : (truncatedFamily 𝔟 (q + i)).comap2 (multMatrix (X ^ i) q (q + i)) =
    truncatedFamily 𝔟 q := by
  refine (eq_of_le_of_dim_le2 (map_le_iff_le_comap2.1 ?_) ?_).symm
  · simpa using map_mul_X_pow_le_truncatedFamily 𝔟 1 (le_refl (q + i))
  · have h := dim_eq_map_add_comap_of_exact (comap_X_pow_bot i q) (ker_trunc_eq_range_X_pow i q) (truncatedFamily 𝔟 (q + i))
    rw [map_trunc_truncatedFamily 𝔟 (Nat.le_add_left i q), val_truncatedFamily, val_truncatedFamily, Nat.cast_add] at h
    rw [val_truncatedFamily]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem coordChange_inv (e : ℕ) : (symPowMatrix g e)⁻¹ = symPowMatrix g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← symPowMatrix_mul, Matrix.mul_nonsing_inv g hg.isUnit, symPowMatrix_one])

theorem comap_coordChange_eq_map_inv {e : ℕ} (A : M.Sub (Fin e)) : A.comap2 (symPowMatrix g e) = A.map (symPowMatrix g⁻¹ e) := by
  rw [comap_eq_map_inv_of_det_ne_zero (det_symPowMatrix_ne_zero hg e), coordChange_inv hg]

theorem isSaturated_comap_coordChange : GradedSubspaceFamily.IsSaturated2 fun e => (𝔟.b e).comap2 (symPowMatrix g e) := by
  simp only [comap_coordChange_eq_map_inv hg]
  simpa using 𝔟.sat.changeCoordinates (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def chart2 : SaturatedFamily M := ⟨_, isSaturated_comap_coordChange 𝔟 hg⟩

theorem jet_eq_truncatedFamily_chart (q : ℕ) : 𝔟.jets g q = truncatedFamily (chart2 𝔟 hg) q := rfl

theorem growthRate_chart : (chart2 𝔟 hg).growthRate = 𝔟.growthRate :=
  (invariants_eq_of_values_eq fun e => (dim_map_of_comap_bot (comap_bot_of_det_ne_zero (det_symPowMatrix_ne_zero hg e)) _).symm.trans
    (congrArg relativeDimension (map_comap_of_det_ne_zero (det_symPowMatrix_ne_zero hg e) _))).1

theorem val_jet (q : ℕ) : relativeDimension (𝔟.jets g q) = q * 𝔟.growthRate := by rw [jet_eq_truncatedFamily_chart 𝔟 hg,
    val_truncatedFamily, growthRate_chart]

theorem map_jet_eq_comap_map_trunc (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (truncInvSymPow g q e) = (A.comap2 (symPowMatrix g e)).map (trunc K q e) := by
  rw [comap_eq_map_inv_of_det_ne_zero (det_symPowMatrix_ne_zero hg e), SubmoduleModel.Sub.map_map2, truncInvSymPow]

omit hg in
theorem eval_mul_coordChange (e : ℕ) : evalRow (firstRowKernelVector g) e * symPowMatrix g e = g.det ^ (e - 1) •
    (coord2 K 1 0 * trunc K 1 e) := by
  rw [evalRow_mul_symPowMatrix]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [evalRow, firstRowKernelVector, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, coord2, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem map_first_coord_jet_eq_eval : (𝔟.jets g 1).map (coord2 K 1 0) = 𝔟.eval2 (firstRowKernelVector g) := by
  rw [SaturatedFamily.jets, map_iSup2]
  refine iSup_congr fun e => ?_
  rw [SubmoduleModel.Sub.map_map2, ← map_smul_of_isUnit (hg.isUnit.pow (e - 1)), ← eval_mul_coordChange, ← SubmoduleModel.Sub.map_map2,
    map_comap_of_det_ne_zero (det_symPowMatrix_ne_zero hg e)]

omit hg in
theorem map_const_product_le {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (productSub fun _ => S).map t ≤ productSub fun _ => S := by
  have h : ∀ n, (productSub fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    ext2 fun x => (mem_productSub_iff _ x).trans mem_pow.symm
  rw [h, h]
  exact map_pow_le t S

theorem jet_const (S : M.Sub Unit) (q : ℕ) : (SaturatedFamily.const S).jets g q = productSub fun _ => S := by
  refine eq_of_le_of_dim_le2 (iSup_le fun e => ?_) ?_
  · rw [← map_jet_eq_comap_map_trunc hg]
    exact map_const_product_le _ S
  · simp [size_productSub, val_jet _ hg, SaturatedFamily.growthRate_const]

end PolynomialTruncation
end LocalModels
end AuxiliaryTheory
