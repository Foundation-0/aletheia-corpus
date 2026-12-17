/- Reading edition
Extends integral volume to rational matrices by clearing denominators, then proves
scaling, identity, kernel, block, permutation, determinant and composition identities,
plus a degree submodularity inequality with prime-local corrections.
-/

module
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.L.LocalMapDefectsAndReduction
import P.Auxiliary.M.MatrixVolumeAndRowSupportBounds
import P.Auxiliary.S.ScaledLeftInversesOfShiftMatrices

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem sizeLogCost_nonneg (m : ℕ) : 0 ≤ sizeLogCost m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [sizeLogCost]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
theorem sizeLogCost_mono : Monotone sizeLogCost := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [sizeLogCost] using sizeLogCost_nonneg b
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul h2 (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
    (by linarith)
theorem denominatorProduct_pos {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < denominatorProduct t := MatrixAndDegreeTheory.denominatorProduct_pos t
theorem intMatrixCast_clearDenominators {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    intMatrixCast ℚ (clearDenominators t) = (denominatorProduct t : ℚ) • t := MatrixAndDegreeTheory.intMatrixCast_clearDenominators t

namespace DegreeTheory
open ArithmeticModel MatrixAndDegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem deg_bot : d.deg (⊥ : A.M.Sub ι) = 0 := MatrixAndDegreeTheory.deg_bot d
theorem deg_top : d.deg (⊤ : A.M.Sub ι) = 0 := MatrixAndDegreeTheory.deg_top d
theorem deg_sigmaTensor {U : ι → A.M.Sub Unit} (h : ∀ j, A.Generated (U j)) : d.deg (LocalModels.productSub U) = ∑ j, d.deg (U j) :=
  MatrixAndDegreeTheory.deg_sigmaTensor d h
theorem deg_stack {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.Generated (S j)) :
    d.deg (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := MatrixAndDegreeTheory.deg_stack d J S h

private theorem denominatorProduct_cast_ne_zero {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (denominatorProduct t : ℚ) ≠ 0 := by
  exact_mod_cast (MatrixAndDegreeTheory.denominatorProduct_pos t).ne'
private theorem denominatorProduct_int_ne_zero {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (denominatorProduct t : ℤ) ≠ 0 := by
  exact_mod_cast (MatrixAndDegreeTheory.denominatorProduct_pos t).ne'

private theorem cast_clearDenominators_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) : intMatrixCast ℚ (clearDenominators s * clearDenominators t) = ((denominatorProduct s * denominatorProduct t : ℤ) : ℚ) • (s * t) := by
  rw [MatrixAndDegreeTheory.intMatrixCast_mul, MatrixAndDegreeTheory.intMatrixCast_clearDenominators, MatrixAndDegreeTheory.intMatrixCast_clearDenominators, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast
  ring_nf

theorem rationalVolume_of_clear_denominator (hS : A.Generated S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : intMatrixCast ℚ t' = (q : ℚ) • t) :
    d.rationalVolume S t = d.volume3 S t' - FiniteRankModel.size2 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have key : q • clearDenominators t = (denominatorProduct t : ℤ) • t' := MatrixAndDegreeTheory.intMatrixCast_injective <| by
    rw [MatrixAndDegreeTheory.intMatrixCast_smul, MatrixAndDegreeTheory.intMatrixCast_smul, MatrixAndDegreeTheory.intMatrixCast_clearDenominators, h, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have v := congrArg (d.volume3 S) key
  rw [MatrixAndDegreeTheory.height_smul_origin_fixed d hS hq, MatrixAndDegreeTheory.height_smul_origin_fixed d hS (denominatorProduct_int_ne_zero t), MatrixAndDegreeTheory.int_image_eq_map_of_smul (denominatorProduct_cast_ne_zero t) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t),
    MatrixAndDegreeTheory.int_image_eq_map_of_smul (by exact_mod_cast hq) h] at v
  rw [show Real.log |((denominatorProduct t : ℤ) : ℝ)| = Real.log (denominatorProduct t) by simp] at v
  unfold rationalVolume
  linarith
theorem rationalVolume_intMatrixCast (hS : A.Generated S) (t : Matrix κ ι ℤ) : d.rationalVolume S (intMatrixCast ℚ t) = d.volume3 S t := by
  rw [d.rationalVolume_of_clear_denominator hS one_ne_zero (t' := t) (by simp)]
  simp
theorem rationalVolume_smul (hS : A.Generated S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.rationalVolume S (q • t) = d.rationalVolume S t + FiniteRankModel.size2 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨r, u, hr, hu⟩ := MatrixAndDegreeTheory.exists_int_matrix_multiple t
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have h1 : intMatrixCast ℚ (q.num • u) = ((r * q.den : ℤ) : ℚ) • (q • t) := by
    rw [MatrixAndDegreeTheory.intMatrixCast_smul, hu, smul_smul, smul_smul]
    congr 1
    rw [← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [d.rationalVolume_of_clear_denominator hS (mul_ne_zero hr (by exact_mod_cast q.den_nz)) h1, d.rationalVolume_of_clear_denominator hS hr hu, MatrixAndDegreeTheory.height_smul_origin_fixed d hS hn,
    MatrixAndDegreeTheory.int_image_eq_map_of_smul (by exact_mod_cast hr) hu, SubmoduleModel.Sub.map_smul_of_isUnit (Ne.isUnit hq)]
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hd' : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hq', abs_div, Real.log_div (abs_ne_zero.2 (by exact_mod_cast hn)) (abs_ne_zero.2 hd')]
  push_cast
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hr)) (abs_ne_zero.2 hd')]
  ring
theorem rationalVolume_one [DecidableEq ι] (hS : A.Generated S) : d.rationalVolume S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← MatrixAndDegreeTheory.intMatrixCast_one, d.rationalVolume_intMatrixCast hS, MatrixAndDegreeTheory.volume_eq_add_of_split d (s := 1) (Matrix.one_mul _)]
  simp only [ArithmeticModel.mapIntMatrix, MatrixAndDegreeTheory.intMatrixCast_one, SubmoduleModel.Sub.map_one2, sub_self]
theorem rationalVolume_eq_zero_of_map_bot (hS : A.Generated S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.rationalVolume S t = 0 := by
  unfold rationalVolume
  rw [h, FiniteRankModel.dim_bot, MatrixAndDegreeTheory.volume_zero_of_image_bot d (by rw [MatrixAndDegreeTheory.int_image_eq_map_of_smul (denominatorProduct_cast_ne_zero t) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t)]; exact h)]; simp
theorem rationalVolume_congr_on (hS : A.Generated S) {t t' : Matrix κ ι ℚ} (h : S ≤ SubmoduleModel.Sub.comap2 (t - t') ⊥) :
    d.rationalVolume S t = d.rationalVolume S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := MatrixAndDegreeTheory.exists_common_int_matrix_multiple t t'
  rw [d.rationalVolume_of_clear_denominator hS hq hu, d.rationalVolume_of_clear_denominator hS hq hu', MatrixAndDegreeTheory.map_eq_of_le_ker_sub h, MatrixAndDegreeTheory.volume_eval_scale d (t := u) (t' := u')]
  rwa [hu, hu', ← smul_sub, SubmoduleModel.Sub.comap_smul_of_isUnit (Ne.isUnit (by exact_mod_cast hq))]
theorem rationalVolume_blockDiagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.Generated S) (hS' : A.Generated S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.rationalVolume (blockSum2 S S') (Matrix.fromBlocks t 0 0 t') = d.rationalVolume S t + d.rationalVolume S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := MatrixAndDegreeTheory.exists_common_int_matrix_multiple t t'
  have hb : intMatrixCast ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [MatrixAndDegreeTheory.intMatrixCast_block_diag, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.rationalVolume_of_clear_denominator (ArithmeticModel.generated_direct_sum hS hS') hq hb, d.rationalVolume_of_clear_denominator hS hq hu, d.rationalVolume_of_clear_denominator hS' hq hu',
    MatrixAndDegreeTheory.volume_block_diagonal d hS hS', ArithmeticModel.blockSum2, SubmoduleModel.Sub.map_blockSum_fromBlocks, FiniteRankModel.dim_sum]
  ring
theorem rationalVolume_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.Generated S)
    (t : Matrix κ ι ℚ) : d.rationalVolume (perm_matrix e S) (t.submatrix f.symm e.symm) = d.rationalVolume S t := by
  obtain ⟨q, u, hq, hu⟩ := MatrixAndDegreeTheory.exists_int_matrix_multiple t
  have hp : intMatrixCast ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm := by
    ext i j
    simpa using congrFun (congrFun hu (f.symm i)) (e.symm j)
  rw [d.rationalVolume_of_clear_denominator (ArithmeticModel.generated_map _ hS) hq hp, d.rationalVolume_of_clear_denominator hS hq hu, MatrixAndDegreeTheory.volume_reindex d e f hS, MatrixAndDegreeTheory.map_reindex_submatrix,
    MatrixAndDegreeTheory.dim_perm_matrix]
theorem rationalVolume_renaming (g : finiteRenamingGroup CoordSlot) (hS : A.Generated S) (t : Matrix κ ι ℚ) :
    d.rationalVolume ((A.act.hom g).app ι S) t = d.rationalVolume S t := by
  have h2 := MatrixAndDegreeTheory.volume_renaming_invariant d g hS ((2 : ℤ) • clearDenominators t)
  rw [MatrixAndDegreeTheory.height_smul_origin_fixed d (ArithmeticModel.generated_action g hS) two_ne_zero, MatrixAndDegreeTheory.height_smul_origin_fixed d hS two_ne_zero, MatrixAndDegreeTheory.volume_renaming_invariant d g hS,
    MatrixAndDegreeTheory.int_image_eq_map_of_smul (denominatorProduct_cast_ne_zero t) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t), MatrixAndDegreeTheory.int_image_eq_map_of_smul (denominatorProduct_cast_ne_zero t) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t)] at h2
  have e := mul_right_cancel₀ (by norm_num : Real.log |((2 : ℤ) : ℝ)| ≠ 0) (add_left_cancel h2)
  unfold rationalVolume
  rw [MatrixAndDegreeTheory.volume_renaming_invariant d g hS, e]
theorem rationalVolume_mul_of_surjective [DecidableEq κ] (hS : A.Generated S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.rationalVolume S (p * t) = d.rationalVolume S t + Real.log |(p.det : ℝ)| := by
  have hc := cast_clearDenominators_mul p t
  have hDetEq : ((clearDenominators p).det : ℚ) = (denominatorProduct p : ℚ) ^ Fintype.card κ * p.det := by
    rw [Int.cast_det, ← Matrix.det_smul]
    exact congrArg Matrix.det (MatrixAndDegreeTheory.intMatrixCast_clearDenominators p)
  have hP : (clearDenominators p).det ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at hDetEq
    exact (mul_ne_zero (pow_ne_zero _ (denominatorProduct_cast_ne_zero p)) hp) hDetEq.symm
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← SubmoduleModel.Sub.map_map2, ht]
    exact SubmoduleModel.Sub.map_top_of_rightInverse (Matrix.mul_nonsing_inv p (Ne.isUnit hp))
  rw [d.rationalVolume_of_clear_denominator hS (mul_ne_zero (denominatorProduct_int_ne_zero p) (denominatorProduct_int_ne_zero t)) hc,
    MatrixAndDegreeTheory.volume_mul_of_image_top d hS (by rw [MatrixAndDegreeTheory.int_image_eq_map_of_smul (denominatorProduct_cast_ne_zero t) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t)]; exact ht) hP,
    d.rationalVolume_of_clear_denominator hS (denominatorProduct_int_ne_zero t) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t), htop, ht, FiniteRankModel.dim_top, A.mass, ← Rat.cast_intCast, hDetEq]
  have hDenomNeZero : (denominatorProduct p : ℝ) ≠ 0 := by exact_mod_cast denominatorProduct_cast_ne_zero p
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Int.cast_mul, Int.cast_natCast]
  rw [abs_mul, abs_mul, abs_pow]
  simp only [Nat.abs_cast]
  rw [Real.log_mul hDenomNeZero (by exact_mod_cast denominatorProduct_cast_ne_zero t),
    Real.log_mul (pow_ne_zero _ hDenomNeZero) (abs_ne_zero.2 (by exact_mod_cast hp)), Real.log_pow]
  ring
theorem rationalVolume_mul_add_kernel (hS : A.Generated S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.rationalVolume S (s * t) + d.rationalVolume (S ⊓ SubmoduleModel.Sub.comap2 (s * t) ⊥) t = d.rationalVolume S t + d.rationalVolume (S.map t : A.M.Sub κ) s := by
  have hc := cast_clearDenominators_mul s t
  have hProdNeZero := mul_ne_zero (denominatorProduct_int_ne_zero s) (denominatorProduct_int_ne_zero t)
  have v := MatrixAndDegreeTheory.volume_mul_add_volume_kernel d hS (clearDenominators s) (clearDenominators t)
  rw [MatrixAndDegreeTheory.int_kernel_eq_inf_ker_of_smul (by exact_mod_cast hProdNeZero) hc S, MatrixAndDegreeTheory.int_image_eq_map_of_smul (denominatorProduct_cast_ne_zero t) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t)] at v
  rw [d.rationalVolume_of_clear_denominator hS hProdNeZero hc, d.rationalVolume_of_clear_denominator (ArithmeticModel.generated_inf hS (ArithmeticModel.generated_comap _ ArithmeticModel.generated_bot)) (denominatorProduct_int_ne_zero t)
    (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t), d.rationalVolume_of_clear_denominator hS (denominatorProduct_int_ne_zero t) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t),
    d.rationalVolume_of_clear_denominator (ArithmeticModel.generated_map _ hS) (denominatorProduct_int_ne_zero s) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators s)]
  have hl := FiniteRankModel.dim_eq_map_add_ker s (S.map t : A.M.Sub κ)
  rw [SubmoduleModel.Sub.map_map2, ← SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_comap2] at hl
  rw [← SubmoduleModel.Sub.map_map2]
  rw [← SubmoduleModel.Sub.map_map2] at hl
  push_cast
  rw [abs_mul, Nat.abs_cast, Nat.abs_cast,
    Real.log_mul (by exact_mod_cast denominatorProduct_cast_ne_zero s) (by exact_mod_cast denominatorProduct_cast_ne_zero t)]
  linear_combination v + Real.log (denominatorProduct t) * hl
theorem rationalVolume_fromCols_of_map_le [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.rationalVolume (blockSum2 S S') (Matrix.fromCols t t') = d.rationalVolume S t -
      d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := MatrixAndDegreeTheory.exists_common_int_matrix_multiple t t'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hc : intMatrixCast ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [MatrixAndDegreeTheory.intMatrixCast_fromCols, hu, hu']
    ext i j
    cases j <;> simp
  have hCompat := ArithmeticModel.generated_direct_sum hS hS'
  have v := MatrixAndDegreeTheory.volume_fromCols_eq_sub_kernel d hS hS' (t := u) (t' := u')
    (by rw [MatrixAndDegreeTheory.int_image_eq_map_of_smul hq' hu, MatrixAndDegreeTheory.int_image_eq_map_of_smul hq' hu']; exact h)
  rw [MatrixAndDegreeTheory.int_kernel_eq_inf_ker_of_smul hq' hc] at v
  rw [show Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ) = intMatrixCast ℚ (Matrix.fromCols 0 1) by
      rw [MatrixAndDegreeTheory.intMatrixCast_fromCols, MatrixAndDegreeTheory.intMatrixCast_zero, MatrixAndDegreeTheory.intMatrixCast_one],
    d.rationalVolume_intMatrixCast (ArithmeticModel.generated_inf hCompat (ArithmeticModel.generated_comap _ ArithmeticModel.generated_bot)), d.rationalVolume_of_clear_denominator hCompat hq hc,
    d.rationalVolume_of_clear_denominator hS hq hu, v, ArithmeticModel.blockSum2, SubmoduleModel.Sub.map_blockSum_fromCols, sup_eq_left.2 h]
  ring

theorem rationalVolume_le_of_entriesBoundedBy (hS : A.Generated S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : entriesBoundedBy t N) :
    d.rationalVolume S t ≤ FiniteRankModel.size2 (M := A.M) (S.map t) * Real.log N + 2 * sizeLogCost (Fintype.card ι + Fintype.card κ) := by
  by_cases h0 : (S.map t : A.M.Sub κ) = ⊥
  · rw [d.rationalVolume_eq_zero_of_map_bot hS h0, h0, FiniteRankModel.dim_bot, zero_mul, zero_add]
    exact mul_nonneg zero_le_two (sizeLogCost_nonneg _)
  have hD : (0 : ℝ) < denominatorProduct t := by exact_mod_cast MatrixAndDegreeTheory.denominatorProduct_pos t
  have hEntryBound : ∀ k i, ((clearDenominators t k i).natAbs : ℝ) ≤ denominatorProduct t * N := fun k i => by
    have e : ((clearDenominators t k i : ℚ) : ℝ) = (denominatorProduct t : ℝ) * (t k i : ℝ) := by
      have := congrFun (congrFun (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t) k) i
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      push_cast
      ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, e, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (ht k i) hD.le
  have hq : ⌊(denominatorProduct t : ℝ) * N⌋₊ ≠ 0 := fun hFloorZero => h0 <| by
    have hz : clearDenominators t = 0 := by ext k i; simpa [hFloorZero] using Nat.le_floor (hEntryBound k i)
    have := MatrixAndDegreeTheory.intMatrixCast_clearDenominators t
    rw [hz, MatrixAndDegreeTheory.intMatrixCast_zero] at this
    rw [(smul_eq_zero.1 this.symm).resolve_left (denominatorProduct_cast_ne_zero t)]
    exact SubmoduleModel.Sub.map_zero2 S
  have hle := MatrixAndDegreeTheory.volume_le_image_dim_log_add_cost d hS hq (t := clearDenominators t) fun k i => Nat.le_floor (hEntryBound k i)
  rw [MatrixAndDegreeTheory.int_image_eq_map_of_smul (denominatorProduct_cast_ne_zero t) (MatrixAndDegreeTheory.intMatrixCast_clearDenominators t)] at hle
  have hLogFloorLe : Real.log ⌊(denominatorProduct t : ℝ) * N⌋₊ ≤ Real.log (denominatorProduct t) + Real.log N := by
    rw [← Real.log_mul hD.ne' hN.ne']
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq) (Nat.floor_le (by positivity))
  unfold rationalVolume
  nlinarith [mul_le_mul_of_nonneg_left hLogFloorLe (FiniteRankModel.dim_nonneg (M := A.M) (S.map t : A.M.Sub κ))]
theorem sup_left (hS : A.Generated S) (hS' : A.Generated S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  have e : A.tau2 (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 S S') =
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' := by simp only [ArithmeticModel.tau2, ArithmeticModel.joinDefect_eq_localDefect]
  linarith [MatrixAndDegreeTheory.sup_left d hS hS']

private theorem rationalVolume_lower_of_scaled_inverse [DecidableEq ι] (hS : A.Generated S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : entriesBoundedBy t (|(c : ℝ)| ^ e)) :
    FiniteRankModel.size2 S * Real.log |(c : ℝ)| - 2 * sizeLogCost (Fintype.card κ + Fintype.card ι) ≤ d.rationalVolume S l := by
  have hce : c ^ (e + 1) ≠ 0 := pow_ne_zero _ hc
  have hm := d.rationalVolume_mul_add_kernel hS t l
  rw [h, d.rationalVolume_smul hS _ hce, d.rationalVolume_one hS, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_smul_of_isUnit (Ne.isUnit hce),
    SubmoduleModel.Sub.comap_one, inf_bot_eq, d.rationalVolume_eq_zero_of_map_bot ArithmeticModel.generated_bot (SubmoduleModel.Sub.map_bot2 _), Rat.cast_pow, abs_pow,
    Real.log_pow] at hm
  have hle := d.rationalVolume_le_of_entriesBoundedBy (ArithmeticModel.generated_map l hS) (pow_pos (abs_pos.2 (by exact_mod_cast hc)) e) ht
  rw [SubmoduleModel.Sub.map_map2, h, SubmoduleModel.Sub.map_smul_of_isUnit (Ne.isUnit hce), SubmoduleModel.Sub.map_one2, Real.log_pow] at hle
  push_cast at hm hle
  nlinarith

private theorem abs_neg_pow_mul_pow_le {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h' a) (by positivity)

private theorem height_eq_log_abs {p : ℤ × ℤ} {a b : ℤ} (hab : |a| ≤ |b|) (h : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) :
    ht p = Real.log |(b : ℝ)| := by
  have : a.natAbs ≤ b.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ht, max_eq_right this, Nat.cast_natAbs, Int.cast_abs]
  · rw [ht, max_eq_left this, Nat.cast_natAbs, Int.cast_abs]

theorem eventually_div_le_add {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Generated S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    FiniteRankModel.size2 S * ht p - 2 * sizeLogCost (2 * e + 1) ≤ d.rationalVolume S (LocalModels.shiftMatrix (p.2 : ℚ) (-p.1) e) := by
  have hcard : Fintype.card (Fin (e + 1)) + Fintype.card (Fin e) = 2 * e + 1 := by simp; ring
  rcases le_total |p.1| |p.2| with h | h
  ·
    have hc : p.2 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.1)).1 (by simpa [h0] using h), h0] at hp
    have key := d.rationalVolume_lower_of_scaled_inverse hS (l := LocalModels.shiftMatrix (p.2 : ℚ) (-p.1) e)
      (t := (p.2 : ℚ) • LocalModels.alphaScaledLeftInverse (p.2 : ℚ) (-p.1) e) (c := p.2) (by exact_mod_cast hc) (e := e)
      (by rw [Matrix.smul_mul, LocalModels.alphaScaledLeftInverse_mul_shiftMatrix, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, LocalModels.alphaScaledLeftInverse, smul_eq_mul]
        split_ifs with hjm
        · rw [show (p.2 : ℚ) * ((-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j))) =
              (-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j) + 1) by ring]
          exact abs_neg_pow_mul_pow_le (α := (p.2 : ℚ)) (β := -(p.1 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_intCast, ← height_eq_log_abs h (Or.inl ⟨rfl, rfl⟩)] at key
  ·
    have hc : p.1 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.2)).1 (by simpa [h0] using h), h0] at hp
    have key := d.rationalVolume_lower_of_scaled_inverse hS (l := LocalModels.shiftMatrix (p.2 : ℚ) (-p.1) e)
      (t := (-(p.1 : ℚ)) • LocalModels.betaScaledLeftInverse (p.2 : ℚ) (-p.1) e) (c := -(p.1 : ℚ)) (by simpa using hc) (e := e)
      (by rw [Matrix.smul_mul, LocalModels.betaScaledLeftInverse_mul_shiftMatrix, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, LocalModels.betaScaledLeftInverse, smul_eq_mul]
        split_ifs with hjm
        · rw [show (-(p.1 : ℚ)) * ((-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m))) =
              (-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m) + 1) by ring]
          exact abs_neg_pow_mul_pow_le (α := -(p.1 : ℚ)) (β := (p.2 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_neg, Rat.cast_intCast, abs_neg, ← height_eq_log_abs h (Or.inr ⟨rfl, rfl⟩)] at key

end DegreeTheory
end AuxiliaryTheory
