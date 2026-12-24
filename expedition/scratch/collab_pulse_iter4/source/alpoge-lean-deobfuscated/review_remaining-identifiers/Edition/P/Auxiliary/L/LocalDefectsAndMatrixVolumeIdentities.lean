/- Reading edition
Combines logarithmically weighted local defects to derive scaling, composition, block sum
and change of coordinates formulas for integer matrix volumes.
-/

module
public import P.Auxiliary.I.IntegerMatrixCastsAndSubspaceDegrees
import P.Auxiliary.P.PrimeLogValuationSum

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace AuxiliaryTheory
namespace MatrixAndDegreeTheory
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : ArithmeticModel} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem localTau_eq_of_agree_on (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ comap2 (intMatrixCast ℚ t - intMatrixCast ℚ t') ⊥) :
    A.localMapDefect ℓ t S = A.localMapDefect ℓ t' S := by
  have e := A.lift_kernel ℓ (t - t') S
  rw [show infKer (t - t') S = S from inf_eq_left.2 (by rwa [intMatrixCast_sub])] at e
  simp only [ArithmeticModel.localMapDefect]
  rw [map_eq_of_le_ker_sub h, map_eq_of_le_ker_sub (inf_eq_left.1 e.symm)]

private theorem map_fromCols_eq_left_of_map_le {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : mapIntMatrix t' S' ≤ mapIntMatrix t S) :
    mapIntMatrix (fromCols t t') (blockSum2 S S') = mapIntMatrix t S := by
  simp only [ArithmeticModel.mapIntMatrix, intMatrixCast_fromCols, SubmoduleModel.Sub.map_blockSum_fromCols]
  exact sup_eq_left.2 h

private theorem map_snd_kernel_fromCols_eq_of_map_le [DecidableEq ι'] {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : mapIntMatrix t' S' ≤ mapIntMatrix t S) :
    mapIntMatrix (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (infKer (fromCols t t') (blockSum2 S S')) = S' := by
  simp only [ArithmeticModel.mapIntMatrix, ArithmeticModel.infKer, intMatrixCast_fromCols, intMatrixCast_zero, intMatrixCast_one, map_snd_inf_ker_fromCols]
  exact inf_eq_left.2 (SubmoduleModel.Sub.map_le_iff_le_comap3.1 h)

theorem localTau_eq_fromCols_add_kernel [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : mapIntMatrix t' S' ≤ mapIntMatrix t S) :
    A.localMapDefect ℓ t S = A.localMapDefect ℓ (fromCols t t') (blockSum2 S S') +
      A.localMapDefect ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (infKer (fromCols t t') (blockSum2 S S')) := by
  simp only [ArithmeticModel.localMapDefect, map_fromCols_eq_left_of_map_le h, map_snd_kernel_fromCols_eq_of_map_le h]
  rw [A.lift_kernel, A.blockSum3, map_snd_inf_ker_fromCols, SubmoduleModel.Sub.map_blockSum_fromCols, (A.pl ℓ).T.rel_refl]
  have hle : SubmoduleModel.Sub.map t (A.placeImage ℓ S) ⊔ SubmoduleModel.Sub.map t' (A.placeImage ℓ S') ≤ A.placeImage ℓ (mapIntMatrix t S) :=
    sup_le (A.map_frobenius_lift2 ℓ t S) ((A.map_frobenius_lift2 ℓ t' S').trans ((A.placeImage ℓ).monotone h))
  rw [(A.pl ℓ).T.rel_add le_sup_left hle, sup_comm, (A.pl ℓ).T.rel_map]

theorem tau_eq_of_localTau_eq {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.localMapDefect ℓ t S = A.localMapDefect ℓ t' S') :
    A.tau2 t S = A.tau2 t' S' := by simp only [ArithmeticModel.tau2, localDefect_eq_toReal, h]

theorem tau_zero_of_localTau_zero {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.localMapDefect ℓ t S = 0) : A.tau2 t S = 0 := by
  simp [ArithmeticModel.tau2, localDefect_eq_toReal, h]

theorem tau_zero_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.tau2 t S = 0 :=
  tau_zero_of_localTau_zero fun ℓ => extendedLocalDefect_of_left_inverse ℓ h S

def logSum2 (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem primeLogSum_add (f g : Nat.Primes → ℝ≥0∞) : logSum2 (fun ℓ => f ℓ + g ℓ) = logSum2 f + logSum2 g := by
  simp only [logSum2, mul_add, ENNReal.tsum_add]

theorem tauENNReal_eq_primeLogSum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.globalMapDefect t S = logSum2 fun ℓ => A.localMapDefect ℓ t S := rfl

theorem primeLogSum_padicValInt (q : ℤ) : logSum2 (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hs := hasSum_log_mul_padicValInt q
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    hs.summable]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem log_abs_intCast_nonneg (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| :=
  Real.log_abs (q : ℝ) ▸ Real.log_intCast_nonneg q

variable (d : DegreeTheory A)
include d

theorem tau_add_eq_primeLogSum_toReal (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.tau2 t S + A.tau2 t' S' = (logSum2 fun ℓ => A.localMapDefect ℓ t S + A.localMapDefect ℓ t' S').toReal := by
  have e : (logSum2 fun ℓ => A.localMapDefect ℓ t S + A.localMapDefect ℓ t' S') = A.globalMapDefect t S + A.globalMapDefect t' S' :=
    primeLogSum_add _ _
  rw [e, ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), tau_eq_toReal_extendedTau (d.summable t S hS),
    tau_eq_toReal_extendedTau (d.summable t' S' hS')]

theorem tau_eq_add_of_localTau_eq_add {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.Generated X) (hS : A.Generated S) (hS' : A.Generated S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.localMapDefect ℓ u X = A.localMapDefect ℓ t S + A.localMapDefect ℓ t' S') : A.tau2 u X = A.tau2 t S + A.tau2 t' S' := by
  rw [tau_add_eq_primeLogSum_toReal d hS hS', tau_eq_toReal_extendedTau (d.summable u X hX), tauENNReal_eq_primeLogSum]
  simp only [h]

theorem tau_smul (hS : A.Generated S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.tau2 (q • t) S = A.tau2 t S + FiniteRankModel.size2 (mapIntMatrix t S) * Real.log |(q : ℝ)| := by
  have hlg : 0 ≤ FiniteRankModel.size2 (mapIntMatrix t S) * Real.log |(q : ℝ)| := mul_nonneg ENNReal.toReal_nonneg (log_abs_intCast_nonneg q)
  rw [tau_eq_toReal_extendedTau (d.summable (q • t) S hS), extendedTau_smul hq, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlg, tau_eq_toReal_extendedTau (d.summable t S hS)]

theorem tau_mul_of_image_top [DecidableEq κ] (hS : A.Generated S) {t : Matrix κ ι ℤ} (ht : mapIntMatrix t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.tau2 (p * t) S = A.tau2 t S + Real.log |(p.det : ℝ)| := by
  have e : (logSum2 fun ℓ => A.localMapDefect ℓ (p * t) S) = A.globalMapDefect t S + ENNReal.ofReal (Real.log |(p.det : ℝ)|) := by
    rw [tauENNReal_eq_primeLogSum, ← primeLogSum_padicValInt, ← primeLogSum_add]
    exact congrArg logSum2 (funext fun ℓ => extendedLocalDefect_mul_of_surjective ℓ hp ht)
  rw [tau_eq_toReal_extendedTau (d.summable (p * t) S hS), tauENNReal_eq_primeLogSum, e, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_abs_intCast_nonneg _), tau_eq_toReal_extendedTau (d.summable t S hS)]

theorem tau_mul_add_tau_kernel (hS : A.Generated S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.tau2 (s * t) S + A.tau2 t (infKer (s * t) S) = A.tau2 s (mapIntMatrix t S) + A.tau2 t S := by
  have loc : ∀ ℓ, A.localMapDefect ℓ (s * t) S + A.localMapDefect ℓ t (infKer (s * t) S) =
      A.localMapDefect ℓ s (mapIntMatrix t S) + A.localMapDefect ℓ t S := fun ℓ => by
    rw [← extendedLocalDefect_mul_add_rel ℓ s t S, ← image_kernel_mul]
    rfl
  rw [tau_add_eq_primeLogSum_toReal d hS (generated_inf_ker _ hS), tau_add_eq_primeLogSum_toReal d (generated_map _ hS) hS]
  simp only [loc]

theorem height_smul_origin_fixed (hS : A.Generated S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.volume3 S (q • t) = d.volume3 S t + FiniteRankModel.size2 (mapIntMatrix t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  unfold DegreeTheory.volume3
  rw [int_image_eq_map_of_smul hq' (intMatrixCast_smul q t) S, int_kernel_eq_inf_ker_of_smul hq' (intMatrixCast_smul q t) S, tau_smul d hS hq t]
  ring

theorem volume_eval_scale {t t' : Matrix κ ι ℤ} (h : S ≤ comap2 (intMatrixCast ℚ t - intMatrixCast ℚ t') ⊥) : d.volume3 S t = d.volume3 S t' := by
  unfold DegreeTheory.volume3
  rw [show infKer t S = infKer t' S from inf_ker_eq_of_le_ker_sub h, show mapIntMatrix t S = mapIntMatrix t' S from map_eq_of_le_ker_sub h,
    tau_eq_of_localTau_eq fun ℓ => localTau_eq_of_agree_on ℓ h]

theorem volume_zero_of_image_bot {t : Matrix κ ι ℤ} (h : mapIntMatrix t S = ⊥) : d.volume3 S t = 0 := by
  have hk : infKer t S = S := inf_eq_left.2 (SubmoduleModel.Sub.map_le_iff_le_comap3.1 h.le)
  have ht : A.tau2 t S = 0 := tau_zero_of_localTau_zero fun ℓ =>
    (A.pl ℓ).T.rel_eq_zero_of_le (((congrArg (A.placeImage ℓ) h).trans (lift_bot ℓ)).le.trans bot_le)
  unfold DegreeTheory.volume3
  rw [hk, h, ht, deg_bot d]
  ring

theorem volume_eq_add_of_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.volume3 S t = d.deg S - d.deg (mapIntMatrix t S) := by
  have hk : infKer t S = ⊥ := by
    simp only [ArithmeticModel.infKer, SubmoduleModel.Sub.comap_bot_of_leftInverse (s := intMatrixCast ℚ s) (by rw [← intMatrixCast_mul, h, intMatrixCast_one]), inf_bot_eq]
  unfold DegreeTheory.volume3
  rw [hk, deg_bot d, tau_zero_of_left_inverse h]
  ring

theorem volume_block_diagonal (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.volume3 (blockSum2 S S') (fromBlocks t 0 0 t') = d.volume3 S t + d.volume3 S' t' := by
  unfold DegreeTheory.volume3
  simp only [ArithmeticModel.infKer, ArithmeticModel.mapIntMatrix, intMatrixCast_block_diag, blockSum_inf_ker_block_diag, SubmoduleModel.Sub.map_blockSum_fromBlocks]
  rw [d.blockSum _ _ hS hS', d.blockSum _ _ (generated_inf_ker _ hS) (generated_inf_ker _ hS'),
    d.blockSum _ _ (generated_map _ hS) (generated_map _ hS'),
    tau_eq_add_of_localTau_eq_add d (generated_direct_sum hS hS') hS hS' fun ℓ => extendedLocalDefect_blockDiagonal ℓ t t' S S']
  ring

theorem volume_reindex (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.Generated S) (t : Matrix κ ι ℤ) :
    d.volume3 (perm_matrix e S) (t.submatrix f.symm e.symm) = d.volume3 S t := by
  unfold DegreeTheory.volume3
  rw [show infKer (t.submatrix f.symm e.symm) (perm_matrix e S) = perm_matrix e (infKer t S) from inf_ker_reindex_submatrix e f (intMatrixCast ℚ t) S,
    show mapIntMatrix (t.submatrix f.symm e.symm) (perm_matrix e S) = perm_matrix f (mapIntMatrix t S) from map_reindex_submatrix e f (intMatrixCast ℚ t) S,
    d.reindex e S hS, d.reindex e _ (generated_inf_ker t hS), d.reindex f _ (generated_map _ hS),
    tau_eq_of_localTau_eq fun ℓ => extendedLocalDefect_reindex ℓ e f t S]

theorem volume_renaming_invariant (g : finiteRenamingGroup CoordSlot) (hS : A.Generated S) (t : Matrix κ ι ℤ) :
    d.volume3 ((A.act.hom g).app ι S) t = d.volume3 S t := by
  have hk : infKer t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (infKer t S) := by
    simp only [ArithmeticModel.infKer, SubmoduleModel.Hom.app_inf, SubmoduleModel.Hom.comapComm, SubmoduleModel.Hom.app_bot]
  have hi : mapIntMatrix t ((A.act.hom g).app ι S) = (A.act.hom g).app κ (mapIntMatrix t S) :=
    ((A.act.hom g).mapComm _ S).symm
  unfold DegreeTheory.volume3
  rw [hk, hi, d.act g S hS, d.act g _ (generated_inf_ker t hS), d.act g _ (generated_map _ hS),
    tau_eq_of_localTau_eq fun ℓ => extendedLocalDefect_renaming ℓ g t S]

theorem volume_mul_of_image_top [DecidableEq κ] (hS : A.Generated S) {t : Matrix κ ι ℤ} (ht : mapIntMatrix t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.volume3 S (p * t) = d.volume3 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (intMatrixCast ℚ p).det := by
    rw [show (intMatrixCast ℚ p).det = (p.det : ℚ) from ((Int.castRingHom ℚ).map_det p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have hk : infKer (p * t) S = infKer t S := by
    simp only [ArithmeticModel.infKer, intMatrixCast_mul, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.comap_bot_of_leftInverse (Matrix.nonsing_inv_mul _ hu)]
  have hi : mapIntMatrix (p * t) S = mapIntMatrix t S := by
    rw [int_image_mul, ht]
    exact SubmoduleModel.Sub.map_top_of_rightInverse (Matrix.mul_nonsing_inv _ hu)
  unfold DegreeTheory.volume3
  rw [hk, hi, tau_mul_of_image_top d hS ht hp]
  ring

theorem volume_mul_add_volume_kernel (hS : A.Generated S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.volume3 S (s * t) + d.volume3 (infKer (s * t) S) t = d.volume3 S t + d.volume3 (mapIntMatrix t S) s := by
  unfold DegreeTheory.volume3
  rw [kernel_kernel_mul, image_kernel_mul, int_image_mul]
  linarith [tau_mul_add_tau_kernel d hS s t]

theorem volume_fromCols_eq_sub_kernel [DecidableEq ι'] (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : mapIntMatrix t' S' ≤ mapIntMatrix t S) :
    d.volume3 (blockSum2 S S') (fromCols t t') = d.volume3 S t -
      d.volume3 (infKer (fromCols t t') (blockSum2 S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hProjectionEq : infKer (fromCols (0 : Matrix ι' ι ℤ) 1) (infKer (fromCols t t') (blockSum2 S S')) = blockSum2 (infKer t S) ⊥ := by
    simp only [ArithmeticModel.infKer, intMatrixCast_fromCols, intMatrixCast_zero, intMatrixCast_one, inf_ker_fromCols_inf_ker_snd]
  have e := tau_eq_add_of_localTau_eq_add d hS (generated_direct_sum hS hS') (generated_inf_ker _ (generated_direct_sum hS hS')) fun ℓ => localTau_eq_fromCols_add_kernel ℓ h
  unfold DegreeTheory.volume3
  rw [hProjectionEq, map_fromCols_eq_left_of_map_le h, map_snd_kernel_fromCols_eq_of_map_le h, d.blockSum _ _ hS hS', d.blockSum _ _ (generated_inf_ker t hS) (generated_bot), deg_bot d]
  linarith

end MatrixAndDegreeTheory
end AuxiliaryTheory
