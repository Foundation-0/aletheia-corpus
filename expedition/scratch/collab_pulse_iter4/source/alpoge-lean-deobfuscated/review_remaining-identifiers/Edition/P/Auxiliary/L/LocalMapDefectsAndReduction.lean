/- Reading edition
Studies local defects of integer matrices at primes for place embeddings, proving
multiplicativity bounds, determinant and scalar shifts, block additivity, invariance,
summability of global defects, and reduction compatibility with lattice operations.
-/

module
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
import P.Auxiliary.D.DeterminantPadicValuationOfMatrixMaps
import P.Auxiliary.P.PrimeLogValuationSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open SubmoduleModel SubmoduleModel.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem int_matrix_cast_one [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem int_matrix_cast_mul2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] [Fintype μ] in
private theorem int_matrix_cast_from_cols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    intMatrixCast R (Matrix.fromCols s t) = Matrix.fromCols (intMatrixCast R s) (intMatrixCast R t) := by
  ext i (j | j) <;> rfl
omit [Fintype ι] [Fintype κ] in
private theorem int_matrix_cast_block_diag {ι' κ' : Type} (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    intMatrixCast R (Matrix.fromBlocks s 0 0 t) = Matrix.fromBlocks (intMatrixCast R s) 0 0 (intMatrixCast R t) := by
  ext (i | i) (j | j) <;> simp [intMatrixCast]
end Cast

private theorem map_matrix_mul2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    mapIntMatrix (s * t) S = mapIntMatrix s (mapIntMatrix t S) := by
  simp only [mapIntMatrix, int_matrix_cast_mul2, SubmoduleModel.Sub.map_map2]
private theorem sigma_tensor_eq_inf_comap2 {K : Type} [Field K] {M : FiniteRankModel.{0} K} (U : ι → M.Sub Unit) :
    LocalModels.productSub U = Finset.univ.inf fun j => (U j).comap2 (intMatrixCast K (coordinateMatrix ℤ fun _ : Unit => j)) := by
  simp only [intMatrixCast, ← Int.coe_castRingHom, coordinateMatrix_map, Finset.inf_univ_eq_iInf]
  rfl
private theorem stack_eq_inf_comap2 {K : Type} [Field K] {M : FiniteRankModel.{0} K} {J : Type} [Fintype J] (X : J → M.Sub ι) :
    SubmoduleModel.Sub.stack X = Finset.univ.inf fun j => (X j).comap2 (intMatrixCast K (coordinateMatrix ℤ fun i : ι => (i, j))) := by
  rw [stack_eq_inf_comap X]
  simp only [intMatrixCast, ← Int.coe_castRingHom, coordinateMatrix_map]
private theorem map_coord_transpose_le_inf_comap {K : Type} [Field K] {M : FiniteRankModel.{0} K} [DecidableEq ι] (U : ι → M.Sub Unit)
    (j : ι) :
    (U j).map (coordinateMatrix K fun _ : Unit => j).transpose ≤
      Finset.univ.inf fun k => (U k).comap2 (coordinateMatrix K fun _ : Unit => k) := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_finset_inf.2 fun k _ => mem_comap_coordinateMatrix.2 ?_
  by_cases h : k = j
  · subst h
    simpa [arithmeticAction_apply, coordinateMatrix] using hx
  · simp only [arithmeticAction_apply, coordinateMatrix, Matrix.transpose_apply, h, ite_false, _root_.zero_smul,
      Finset.sum_const_zero]
    exact (U k).1.zero_mem
private theorem lift_finset_inf_comap {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.placeImage ℓ (s.inf fun j => (S j).comap2 (intMatrixCast ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.placeImage ℓ (S j)).comap2 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty, inf_top_eq]
    exact (A.placeEmbedding ℓ).lift_top2 A.mass
  | insert j s hj ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.frobeniusLift_comap, ih]
    ac_rfl
theorem lift_top2 : A.placeImage ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.placeEmbedding ℓ).lift_top2 A.mass
theorem lift_bot : A.placeImage ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.placeEmbedding ℓ).lift_bot
theorem lift_inf2 (S S' : A.M.Sub ι) : A.placeImage ℓ (S ⊓ S') = A.placeImage ℓ S ⊓ A.placeImage ℓ S' :=
  (A.placeEmbedding ℓ).lift_inf2 S S'
theorem lift_kernel (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.placeImage ℓ (infKer t S) = A.placeImage ℓ S ⊓ SubmoduleModel.Sub.comap2 t ⊥ := by
  change A.placeImage ℓ (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t) ⊥) = _
  rw [A.frobeniusLift_comap, lift_bot]
theorem lift_stack {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.placeImage ℓ (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = SubmoduleModel.Sub.stack fun j => A.placeImage ℓ (S j) := by
  classical
  rw [stack_eq_inf_comap2, lift_finset_inf_comap, stack_eq_inf_comap]
  refine inf_eq_right.2 fun x hx => mem_step_iff_fixed.2 fun p => ?_
  have hj := mem_comap_coordinateMatrix.mp ((mem_finset_inf.mp hx) p.2 (Finset.mem_univ _))
  exact mem_step_iff_fixed.1 ((A.pure2 ℓ (S p.2)).1.2.1 hj) p.1
open Classical in
theorem lift_sigmaTensor (U : ι → A.M.Sub Unit) : A.placeImage ℓ (LocalModels.productSub U) =
    Finset.univ.inf fun j => (A.placeImage ℓ (U j)).comap2 fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [sigma_tensor_eq_inf_comap2, lift_finset_inf_comap]
  refine inf_eq_right.2 fun x hx => mem_step_iff_fixed.2 fun j => ?_
  have hj := mem_comap_coordinateMatrix.mp ((mem_finset_inf.mp hx) j (Finset.mem_univ j))
  exact mem_step_iff_fixed.1 ((A.pure2 ℓ (U j)).1.2.1 hj) ()
theorem lift_map_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.placeImage ℓ (mapIntMatrix t S) = (A.placeImage ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.map_frobenius_lift2 ℓ t S)
  have hq : intMatrixCast ℚ s * intMatrixCast ℚ t = 1 := by
    rw [← int_matrix_cast_mul2, h, int_matrix_cast_one]
  have hsub : (1 : Matrix κ κ ℚ) - intMatrixCast ℚ t * intMatrixCast ℚ s = intMatrixCast ℚ (1 - t * s) := by
    rw [show intMatrixCast ℚ (1 - t * s) = intMatrixCast ℚ 1 - intMatrixCast ℚ (t * s) from
      Matrix.map_sub _ (fun a b => Int.cast_sub a b) _ _, int_matrix_cast_mul2,
      int_matrix_cast_one]
  have e : mapIntMatrix t S = ((⊤ : A.M.Sub κ) ⊓ comap2 (intMatrixCast ℚ s) S) ⊓ comap2 (intMatrixCast ℚ (1 - t * s)) ⊥ := by
    change map (intMatrixCast ℚ t) S = _
    rw [map_eq_inf_comap_of_leftInverse hq, hsub, top_inf_eq, inf_comm]
  rw [e, A.frobeniusLift_comap, A.frobeniusLift_comap, lift_bot, map_eq_inf_comap_of_leftInverse h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
theorem rel_map_lift_shift (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.placeImage ℓ S).map t) ((A.pl ℓ).T.scale2 ϑ ((A.placeImage ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteRankModel.size2 (mapIntMatrix t S)) := by
  have hX := A.pure2 ℓ S
  have hK := A.pure2 ℓ (infKer t S)
  rw [lift_kernel] at hK
  have e := SubmoduleGrowthTheory.rel_map_shift_add_kernel_growth t hX.1 hK.1 h
  rw [hK.2, hX.2, FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteRankModel.dim_nonneg _)) (mul_nonneg h (FiniteRankModel.dim_nonneg _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem extendedLocalDefect_mul_of_surjective [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : mapIntMatrix t S = ⊤) :
    A.localMapDefect ℓ (p * t) S = A.localMapDefect ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hY : (A.placeImage ℓ S).map t ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.mapMem t _ (A.pure2 ℓ S).1.1
  have hS' : SubmoduleModel.Sub.map (intMatrixCast ℚ t) S = ⊤ := hS
  have hle : (A.placeImage ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι :=
    (A.map_frobenius_lift2 ℓ t S).trans (by rw [hS', lift_top2])
  have hu : IsUnit (intMatrixCast ℚ p).det := by
    rw [show (intMatrixCast ℚ p).det = ((p.det : ℤ) : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have hMapTop : SubmoduleModel.Sub.map (intMatrixCast ℚ (p * t)) S = ⊤ := by
    rw [int_matrix_cast_mul2, ← SubmoduleModel.Sub.map_map2, hS']
    exact map_top_of_rightInverse (Matrix.mul_nonsing_inv _ hu)
  unfold localMapDefect
  rw [hMapTop, hS', lift_top2, ← SubmoduleModel.Sub.map_map2, SubmoduleGrowthTheory.rel_base_map_eq_add_of_det_ne_zero A ℓ hp hY hle, SubmoduleGrowthTheory.rel_base_map_eq_padicValInt_det A ℓ hp,
      add_comm]

theorem extendedLocalDefect_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localMapDefect ℓ t S = 0 := by
  change (A.pl ℓ).T.rel (A.placeImage ℓ (mapIntMatrix t S)) ((A.placeImage ℓ S).map t) = 0
  rw [lift_map_of_left_inverse ℓ h, MeasuredSystem.rel_self]
theorem extendedLocalDefect_mul_add_rel (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefect ℓ (s * t) S + (A.pl ℓ).T.rel (A.placeImage ℓ (infKer s (mapIntMatrix t S))) ((A.placeImage ℓ (infKer (s * t) S)).map t) =
      A.localMapDefect ℓ s (mapIntMatrix t S) + A.localMapDefect ℓ t S := by
  have hK : (A.placeImage ℓ (infKer (s * t) S)).map t = (A.placeImage ℓ S).map t ⊓ SubmoduleModel.Sub.comap2 s ⊥ := by
    rw [lift_kernel, ← SubmoduleModel.Sub.comap_comap2, map_inf_comap]
  have htX : (A.placeImage ℓ S).map t ≤ A.placeImage ℓ (mapIntMatrix t S) := A.map_frobenius_lift2 ℓ t S
  have hsY : (A.placeImage ℓ (mapIntMatrix t S)).map s ≤ A.placeImage ℓ (mapIntMatrix s (mapIntMatrix t S)) := A.map_frobenius_lift2 ℓ s _
  unfold localMapDefect
  rw [show SubmoduleModel.Sub.map (intMatrixCast ℚ (s * t)) S = mapIntMatrix s (mapIntMatrix t S) from map_matrix_mul2 s t S, hK, ←
      SubmoduleModel.Sub.map_map2, lift_kernel,
    (A.pl ℓ).T.rel_add (map_mono2 s htX) hsY, MeasuredSystem.rel_eq_rel_map_add_rel_kernel _ s htX, add_assoc]
  congr 2
  exact MeasuredSystem.rel_eq_of_inf_eq _ (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))))
theorem extendedLocalDefect_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefect ℓ (s * t) S ≤ A.localMapDefect ℓ s (mapIntMatrix t S) + A.localMapDefect ℓ t S :=
  le_self_add.trans_eq (extendedLocalDefect_mul_add_rel ℓ s t S)
theorem extendedLocalDefect_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefect ℓ (q • t) S = A.localMapDefect ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteRankModel.size2 (mapIntMatrix t S)) := by
  classical
  have hc : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by
    ext i j
    simp [intMatrixCast]
  have hI : SubmoduleModel.Sub.map (intMatrixCast ℚ (q • t)) S = SubmoduleModel.Sub.map (intMatrixCast ℚ t) S := by
    refine le_antisymm (hc ▸ map_smul_matrix_le _ _ _) ?_
    conv_lhs => rw [← inv_smul_smul₀ (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0) (intMatrixCast ℚ t), ← hc]
    exact map_smul_matrix_le _ _ _
  have hX : (A.placeImage ℓ S).map t ∈ (A.pl ℓ).T.C κ := (A.pl ℓ).T.mapMem t _ (A.pure2 ℓ S).1.1
  have hm : (A.placeImage ℓ S).map (q • t) = (A.pl ℓ).T.scale2 (padicValInt ℓ q) ((A.placeImage ℓ S).map t) := by
    rw [← A.shiftOverlap ℓ _ hX q hq, SubmoduleModel.Sub.map_map2, Matrix.smul_mul, Matrix.one_mul]
  unfold localMapDefect
  rw [hI, hm, (A.pl ℓ).T.rel_add ((A.pl ℓ).T.pow_le_pow_of_le _ (Nat.cast_nonneg _) _ hX) (A.map_frobenius_lift2 ℓ t S),
    rel_map_lift_shift ℓ t S (Nat.cast_nonneg _)]
theorem extendedLocalDefect_blockDiagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.localMapDefect ℓ (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = A.localMapDefect ℓ t S + A.localMapDefect ℓ t' S' := by
  unfold localMapDefect
  rw [int_matrix_cast_block_diag, map_blockSum_fromBlocks, A.blockSum3, A.blockSum3, map_blockSum_fromBlocks, MeasuredSystem.rel_blockSum]
theorem extendedLocalDefect_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.localMapDefect ℓ (t.submatrix f.symm e.symm) (perm_matrix e S) = A.localMapDefect ℓ t S := by
  classical
  have hP : ∀ {α β : Type} [Fintype α] [Fintype β] (g : α ≃ β), equivMatrix ℤ g.symm * equivMatrix ℤ g = 1 := by
    intro α β _ _ g
    ext a b
    simp [equivMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hc : ∀ {α β : Type} (g : α ≃ β), intMatrixCast ℚ (equivMatrix ℤ g) = equivMatrix ℚ g := by
    intro α β g
    ext a b
    simp [intMatrixCast, equivMatrix, apply_ite]
  have key : t.submatrix f.symm e.symm * equivMatrix ℤ e = equivMatrix ℤ f * t := by
    ext k i
    simp only [equivMatrix, Matrix.mul_apply, Matrix.submatrix_apply, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    simp
    simp [← Equiv.eq_symm_apply]
  have hS : perm_matrix e S = mapIntMatrix (equivMatrix ℤ e) S := by
    change SubmoduleModel.Sub.map (equivMatrix ℚ e) S = SubmoduleModel.Sub.map (intMatrixCast ℚ (equivMatrix ℤ e)) S
    rw [hc]
  unfold localMapDefect
  rw [show SubmoduleModel.Sub.map (intMatrixCast ℚ (t.submatrix f.symm e.symm)) (perm_matrix e S) = mapIntMatrix (equivMatrix ℤ f) (mapIntMatrix t S)
      by
      rw [hS]
      change mapIntMatrix _ (mapIntMatrix (equivMatrix ℤ e) S) = _
      rw [← map_matrix_mul2, ← map_matrix_mul2, key],
    hS, lift_map_of_left_inverse ℓ (hP e) S, lift_map_of_left_inverse ℓ (hP f) (mapIntMatrix t
        S), SubmoduleModel.Sub.map_map2, key, ← SubmoduleModel.Sub.map_map2,
    MeasuredSystem.rel_map_eq _ (hP f)]
theorem extendedLocalDefect_renaming (g : finiteRenamingGroup CoordSlot) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefect ℓ t ((A.act.hom g).app ι S) = A.localMapDefect ℓ t S := by
  unfold localMapDefect
  have hC : ∀ {α : Type} [Fintype α] (X : A.M.Sub α), A.placeImage ℓ X ∈ (A.pl ℓ).T.C α :=
    fun X => (A.pure2 ℓ X).1.1
  rw [← (A.act.hom g).mapComm, ← A.actionCompat, ← A.actionCompat, ← (A.localAction ℓ).map g t _ (hC S),
    (A.localAction ℓ).rel g _ (hC _) _ ((A.pl ℓ).T.mapMem t _ (hC S))]
theorem joinDefect_eq_localDefect [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localJoinDefect ℓ S S' = A.localDefect ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 S S') := by
  simp only [localJoinDefect, localDefect, blockSum2, int_matrix_cast_from_cols, int_matrix_cast_one, map_blockSum_fromCols,
    Sub.map_one2, A.blockSum3]
theorem localDefect_eq_toReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localDefect ℓ t S = (A.localMapDefect ℓ t S).toReal :=
  rfl
theorem extendedLocalDefect_ne_top {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalMapDefect t S ≠ ∞) : A.localMapDefect ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem tau_eq_toReal_extendedTau {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalMapDefect t S ≠ ∞) : A.tau2 t S = (A.globalMapDefect t S).toReal := by
  unfold ArithmeticModel.tau2 ArithmeticModel.globalMapDefect
  rw [ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (extendedLocalDefect_ne_top ℓ h)]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localDefect_eq_toReal]
theorem summable_log_mul_localDefect {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalMapDefect t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localDefect ℓ t S :=
  (ENNReal.summable_toReal h).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localDefect_eq_toReal]
theorem extendedTau_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalMapDefect (q • t) S = A.globalMapDefect t S + ENNReal.ofReal (FiniteRankModel.size2 (mapIntMatrix t S) * Real.log |(q : ℝ)|) := by
  have hs : HasSum (fun ℓ : Nat.Primes => Real.log ℓ * (padicValInt ℓ q * FiniteRankModel.size2 (mapIntMatrix t S)))
      (FiniteRankModel.size2 (mapIntMatrix t S) * Real.log |(q : ℝ)|) := by
    convert (hasSum_log_mul_padicValInt q).mul_right (FiniteRankModel.size2 (mapIntMatrix t S)) using 1
    · funext ℓ
      ring
    · ring
  have e : ∀ ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.localMapDefect ℓ (q • t) S =
      ENNReal.ofReal (Real.log ℓ) * A.localMapDefect ℓ t S +
        ENNReal.ofReal (Real.log ℓ * (padicValInt ℓ q * FiniteRankModel.size2 (mapIntMatrix t S))) := fun ℓ => by
    rw [extendedLocalDefect_smul ℓ hq, mul_add, ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  unfold ArithmeticModel.globalMapDefect
  rw [tsum_congr e, ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg
    (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg
        _))) hs.summable, hs.tsum_eq]

variable (P : Nat.Primes)
private theorem map_red_le_of_map_le {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (intMatrixCast ℚ t) ≤ S') : (A.red P S).map (intMatrixCast _ t) ≤ A.red P S' :=
  (A.red_shift_bounds P t S).1.trans ((A.red P).monotone h)
private theorem red_inf_comap_of_splitting {J α : Type} [Fintype J] [Fintype α] [DecidableEq ι] (p : J → Matrix α ι ℤ)
    (i : J → Matrix ι α ℤ) (hs : ∑ j, i j * p j = 1) (U : J → A.M.Sub α)
    (hU : ∀ j, (U j).map (intMatrixCast ℚ (i j)) ≤ Finset.univ.inf fun k => (U k).comap2 (intMatrixCast ℚ (p k))) :
    A.red P (Finset.univ.inf fun j => (U j).comap2 (intMatrixCast ℚ (p j))) =
      Finset.univ.inf fun j => (A.red P (U j)).comap2 (intMatrixCast _ (p j)) := by
  refine le_antisymm (Finset.le_inf fun j _ => map_le_iff_le_comap3.1 (map_red_le_of_map_le P
      (map_le_iff_le_comap3.2
    (Finset.inf_le (f := fun k => (U k).comap2 (intMatrixCast ℚ (p k))) (Finset.mem_univ j))))) ?_
  refine inf_comap_le_of_sum_eq_one _ (fun j => intMatrixCast _ (i j)) ?_ fun j => map_red_le_of_map_le P (hU j)
  have e := congrArg (Int.castRingHom (algClosureZMod P)).mapMatrix hs
  simp only [map_sum, _root_.map_one] at e
  rw [← e]
  exact Finset.sum_congr rfl fun j _ => (int_matrix_cast_mul2 _ (i j) (p j)).symm
theorem red_top : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  FiniteRankModel.eq_of_le_of_dim_le le_top <| by
    rw [A.dim_red, FiniteRankModel.dim_top, FiniteRankModel.dim_top, A.toEquivariantModel.mass, (A.res P).mass]
theorem red_bot : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (FiniteRankModel.eq_of_le_of_dim_le bot_le <| by rw [A.dim_red, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot]).symm
theorem red_sigmaTensor (U : ι → A.M.Sub Unit) : A.red P (LocalModels.productSub U) = LocalModels.productSub fun j => A.red P (U j) := by
  classical
  rw [sigma_tensor_eq_inf_comap2, sigma_tensor_eq_inf_comap2,
    red_inf_comap_of_splitting P _ (fun j => (coordinateMatrix ℤ fun _ : Unit => j).transpose) (sum_coordinate_projection_eq_one _ ι)]
  intro j
  simpa only [intMatrixCast, ← Int.coe_castRingHom, Matrix.transpose_map, coordinateMatrix_map] using map_coord_transpose_le_inf_comap U j
theorem red_stack {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = SubmoduleModel.Sub.stack fun j => A.red P (S j) := by
  classical
  rw [stack_eq_inf_comap2, stack_eq_inf_comap2,
    red_inf_comap_of_splitting P _ (fun j => (coordinateMatrix ℤ fun i : ι => (i, j)).transpose) (sum_block_projection_eq_one _ ι J)]
  intro j
  rw [← stack_eq_inf_comap2]
  simpa only [intMatrixCast, ← Int.coe_castRingHom, Matrix.transpose_map, coordinateMatrix_map] using map_coordinate_le_stack S j
theorem red_inf_comap_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.comap2 (intMatrixCast ℚ t)) ≤ A.red P S ⊓ (A.red P S').comap2 (intMatrixCast _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (map_le_iff_le_comap3.1 (map_red_le_of_map_le P (map_le_iff_le_comap3.2 inf_le_right)))
theorem red_image_kernel_dist_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.localMapDefect P t S ≠ ∞) :
    ValuedLattice.dist2 (A.red P (mapIntMatrix t S)) (X.map (intMatrixCast _ t) : (A.res P).M.Sub κ) +
      ValuedLattice.dist2 (A.red P (infKer t S)) (X ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast _ t) ⊥) ≤
    ValuedLattice.dist2 (A.red P S) X + 2 * A.localDefect P t S := by
  set c := intMatrixCast (algClosureZMod P) t
  set T := A.red P S
  obtain ⟨hI, hrel⟩ := A.red_shift_bounds P t S
  have hDistLeDefect : ValuedLattice.dist2 (A.red P (mapIntMatrix t S)) (T.map c) ≤ A.localDefect P t S := by
    rw [FiniteRankModel.valDist_of_le hI, ← FiniteRankModel.rel_toReal_eq_dim_sub hI, localDefect_eq_toReal]
    exact ENNReal.toReal_mono h hrel
  have hK : A.red P (infKer t S) ≤ T ⊓ SubmoduleModel.Sub.comap2 c ⊥ := by
    refine le_inf ((A.red P).monotone inf_le_left) (map_le_iff_le_comap3.1 ?_)
    rw [← red_bot (A := A) P]
    exact map_red_le_of_map_le P (map_le_iff_le_comap3.2 inf_le_right)
  have hDistInfLe : ValuedLattice.dist2 (A.red P (infKer t S)) (T ⊓ SubmoduleModel.Sub.comap2 c ⊥) ≤ A.localDefect P t S := by
    have := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S
    have := FiniteRankModel.dim_eq_map_add_ker c T
    have := A.dim_red P (mapIntMatrix t S)
    have := A.dim_red P (infKer t S)
    have := A.dim_red P S
    rw [FiniteRankModel.valDist_of_le hI] at hDistLeDefect
    rw [ValuedLattice.valDist_comm, FiniteRankModel.valDist_of_le hK]
    simp only [mapIntMatrix, infKer] at *
    linarith
  linarith [FiniteRankModel.dist_map_add_dist_kernel_le c T X,
    ValuedLattice.valDist_triangle (A.red P (mapIntMatrix t S)) (T.map c) (X.map c),
    ValuedLattice.valDist_triangle (A.red P (infKer t S)) (T ⊓ SubmoduleModel.Sub.comap2 c ⊥) (X ⊓ SubmoduleModel.Sub.comap2 c ⊥)]

end ArithmeticModel
end AuxiliaryTheory
