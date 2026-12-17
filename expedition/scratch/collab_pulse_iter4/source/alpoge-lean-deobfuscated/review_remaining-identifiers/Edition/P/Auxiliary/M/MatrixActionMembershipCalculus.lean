/- Reading edition
Characterizes membership in images, preimages, block sums, projections and tensor sums
under integer matrix actions, and records how the tau weight behaves under permutations,
block sums, products and integer scalings.
-/

module
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.C.ConeBoundsViaEliminationChains

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section GroupAction2
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem arithmeticAction_apply (t : Matrix κ ι R) (x : ι → W) (k : κ) : act2 W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem arithmeticAction_mul_apply (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : act2 W (s * t) x = act2 W s (act2 W t x) :=
  AuxiliaryTheory.arithmeticAction_mul_apply s t x

omit [Fintype κ] in
theorem arithmeticAction_permMatrix (e : ι ≃ κ) (x : ι → W) : act2 W (equivMatrix R e) x = x ∘ e.symm := by
  funext k
  rw [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_eq_single (e.symm k) (fun i _ hi => ?_) (by simp)]
  · simp [equivMatrix]
  · simp [equivMatrix, show e i ≠ k from fun h => hi (by rw [← h, e.symm_apply_apply])]

omit [Fintype κ] [Fintype κ'] in
theorem arithmeticAction_fromBlocks (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    act2 W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (act2 W t (x ∘ .inl)) (act2 W t' (x ∘ .inr)) := by
  rw [AuxiliaryTheory.arithmeticAction_fromBlocks]; simp; rfl

theorem arithmeticAction_fstProjection (x : ι ⊕ κ → W) : act2 W (intMatrixCast R (projLeft ι κ)) x = x ∘ .inl := by
  funext i; simp [AuxiliaryTheory.arithmeticAction_apply, intMatrixCast, projLeft]

omit [Fintype ι] in
theorem arithmeticAction_sndInclusion (x : κ → W) : act2 W (intMatrixCast R (inclRight ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  rcases j with i | k
  · simp [AuxiliaryTheory.arithmeticAction_apply, intMatrixCast, inclRight]
  · rw [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_eq_single k (fun k' _ h => by simp [intMatrixCast, inclRight, Ne.symm h]) (by simp)]
    simp [intMatrixCast, inclRight]
end GroupAction2

omit [Fintype ι] in
theorem sub_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (SetLike.ext h)

theorem mem_map2 {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, act2 A.M.W t x = y := Submodule.mem_map

private theorem mem_matrix_comap_iff {t : Matrix κ ι ℚ} {S : A.M.Sub κ} {y} :
    y ∈ (S.comap2 t).1 ↔ act2 A.M.W t y ∈ S.1 := Submodule.mem_comap

private theorem mem_inf_iff {S S' : A.M.Sub ι} {y} : y ∈ (S ⊓ S').1 ↔ y ∈ S.1 ∧ y ∈ S'.1 := Iff.rfl

theorem mem_reindex {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (perm_matrix e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [mem_map2]
  simp only [arithmeticAction_permMatrix]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun h => ⟨y ∘ e, h, by funext k; simp⟩⟩
  convert hx using 1; subst hxy; funext i; simp

theorem mem_blockSum {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (blockSum2 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_flat {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [flat, mem_matrix_comap_iff, arithmeticAction_sndInclusion]

theorem mem_fstProjection {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (sharp_inequalities_and_all_degrees S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [sharp_inequalities_and_all_degrees, mem_map2]
  simp only [arithmeticAction_fstProjection]
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x ∘ .inr, by rwa [← hxy, Sum.elim_comp_inl_inr]⟩,
    fun ⟨z, hz⟩ => ⟨_, hz, Sum.elim_comp_inl y z⟩⟩

omit [Fintype κ] in
theorem mem_iInf_iff [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => trivial
  | insert j T _ ih => rw [Finset.inf_insert]; exact ⟨h j, ih⟩

theorem mem_sigmaTensor_iff {U : ι → A.M.Sub Unit} {y} : y ∈ (LocalModels.productSub U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  classical
  rw [LocalModels.productSub, mem_iInf_iff]
  refine forall_congr' fun j => ?_
  change act2 A.M.W _ y ∈ (U j).1 ↔ _
  convert Iff.rfl using 3
  change y j = ∑ i, (if i = j then (1 : ℚ) else 0) • y i
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]; simp

theorem perm_matrix_refl (S : A.M.Sub ι) : perm_matrix (.refl ι) S = S :=
  sub_ext fun y => by rw [mem_reindex]; rfl

theorem perm_matrix_trans (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : perm_matrix f (perm_matrix e S) = perm_matrix (e.trans f) S :=
  sub_ext fun y => by rw [mem_reindex, mem_reindex, mem_reindex]; rfl

theorem perm_matrix_sumCongr_directSum (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    perm_matrix (e.sumCongr f) (blockSum2 S S') = blockSum2 (perm_matrix e S) (perm_matrix f S') :=
  sub_ext fun y => by rw [mem_reindex, mem_blockSum, mem_blockSum, mem_reindex, mem_reindex]; rfl

theorem reindex_blockSum_comm (S : A.M.Sub ι) (S' : A.M.Sub κ) : perm_matrix (.sumComm ι κ) (blockSum2 S S') = blockSum2 S' S :=
  sub_ext fun y => by rw [mem_reindex, mem_blockSum, mem_blockSum]; exact and_comm

theorem reindex_blockSum_assoc (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    perm_matrix (.sumAssoc ι κ μ) (blockSum2 (blockSum2 S S') S'') = blockSum2 S (blockSum2 S' S'') :=
  sub_ext fun y => by rw [mem_reindex, mem_blockSum, mem_blockSum, mem_blockSum, mem_blockSum]; exact and_assoc

theorem reindex_empty_blockSum [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : perm_matrix (.emptySum ι κ) (blockSum2 S S') = S' := by
  refine sub_ext fun y => ?_
  rw [mem_reindex, mem_blockSum, show (y ∘ Equiv.emptySum ι κ) ∘ Sum.inl = 0 from funext fun i => isEmptyElim i]
  exact (and_iff_right S.1.zero_mem).trans (iff_of_eq (congrArg (· ∈ S'.1) (funext fun k => by simp)))

theorem constPow_unit_eq (U : A.M.Sub Unit) : LocalModels.productSub (fun _ : Unit => U) = U :=
  sub_ext fun y => by rw [mem_sigmaTensor_iff]; exact ⟨fun h => h (), fun h _ => h⟩

theorem sigmaTensor_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    LocalModels.productSub (Sum.elim U U') = blockSum2 (LocalModels.productSub U) (LocalModels.productSub U') :=
  sub_ext fun y => by rw [mem_sigmaTensor_iff, mem_blockSum, mem_sigmaTensor_iff, mem_sigmaTensor_iff, Sum.forall]; rfl

theorem int_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapIntMatrix (s * t) S = mapIntMatrix s (mapIntMatrix t S) :=
  sub_ext fun y => by
    have hc : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t := by ext m i; simp [intMatrixCast, Matrix.mul_apply]
    simp only [mapIntMatrix, mem_map2, hc, AuxiliaryTheory.arithmeticAction_mul_apply]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, hz⟩, h⟩ => ⟨x, hx, hz ▸ h⟩⟩

theorem int_image_one [DecidableEq ι] (S : A.M.Sub ι) : mapIntMatrix (1 : Matrix ι ι ℤ) S = S := by
  have hc : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 := by ext i j; simp [intMatrixCast, Matrix.one_apply]
  refine sub_ext fun y => ?_
  rw [mapIntMatrix, hc, mem_map2]
  simp only [AuxiliaryTheory.arithmeticAction_one_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun h => ⟨y, h, rfl⟩⟩

omit [Fintype ι] [Fintype κ] in
private theorem intMatrixCast_smul3 (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by
  ext k i; simp [intMatrixCast]

theorem int_image_smul_of_ne_zero {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapIntMatrix (q • t) S = mapIntMatrix t S := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine sub_ext fun y => ?_
  simp only [mapIntMatrix, mem_map2, intMatrixCast_smul3, AuxiliaryTheory.arithmeticAction_smul_apply]
  refine ⟨fun ⟨x, hx, h⟩ => ⟨(q : ℚ) • x, S.1.smul_mem _ hx, by rw [← h, LinearMap.map_smul]⟩,
    fun ⟨x, hx, h⟩ => ⟨(q : ℚ)⁻¹ • x, S.1.smul_mem _ hx, ?_⟩⟩
  rw [← h, LinearMap.map_smul, smul_smul, mul_inv_cancel₀ hq', one_smul]

theorem int_image_reindex_rows (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    mapIntMatrix (t.submatrix f.symm id) S = perm_matrix f (mapIntMatrix t S) := by
  refine sub_ext fun y => ?_
  rw [mem_reindex, mapIntMatrix, mapIntMatrix, mem_map2, mem_map2]
  have hact (x : ι → A.M.W) : act2 A.M.W (intMatrixCast ℚ (t.submatrix f.symm id)) x = act2 A.M.W (intMatrixCast ℚ t) x ∘ f.symm :=
    funext fun k => by simp [AuxiliaryTheory.arithmeticAction_apply, intMatrixCast]
  simp only [hact]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [← h]; funext k; simp⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [h]; funext k; simp⟩⟩

theorem map_blockDiagonal_directSum (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    mapIntMatrix (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = blockSum2 (mapIntMatrix t S) (mapIntMatrix t' S') := by
  refine sub_ext fun y => ?_
  have hc : intMatrixCast ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
    simp [intMatrixCast, Matrix.fromBlocks_map]
  simp only [mapIntMatrix, hc, mem_map2, mem_blockSum, arithmeticAction_fromBlocks]
  refine ⟨fun ⟨x, ⟨hx, hx'⟩, h⟩ => ⟨⟨_, hx, by rw [← h]; rfl⟩, _, hx', by rw [← h]; rfl⟩, ?_⟩
  rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  refine ⟨Sum.elim a b, ⟨ha, hb⟩, funext fun k => ?_⟩
  rcases k with k | k
  exacts [congrFun hay k, congrFun hby k]

theorem fst_projection_shuffle_blockSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    sharp_inequalities_and_all_degrees (perm_matrix (.sumSumSumComm ι κ ι' κ') (blockSum2 X Y)) = blockSum2 (sharp_inequalities_and_all_degrees X) (sharp_inequalities_and_all_degrees Y) := by
  refine sub_ext fun y => ?_
  simp only [mem_fstProjection, mem_reindex, mem_blockSum]
  constructor
  · rintro ⟨z, hX, hY⟩
    refine ⟨⟨z ∘ .inl, ?_⟩, z ∘ .inr, ?_⟩
    exacts [by convert hX using 1; funext a; rcases a with a | a <;> rfl,
      by convert hY using 1; funext a; rcases a with a | a <;> rfl]
  · rintro ⟨⟨z, hz⟩, z', hz'⟩
    refine ⟨Sum.elim z z', ?_, ?_⟩
    exacts [by convert hz using 1; funext a; rcases a with a | a <;> rfl,
      by convert hz' using 1; funext a; rcases a with a | a <;> rfl]

theorem flat_shuffle_blockSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (perm_matrix (.sumSumSumComm ι κ ι' κ') (blockSum2 X Y)) = blockSum2 (flat X) (flat Y) := by
  refine sub_ext fun y => ?_
  simp only [mem_flat, mem_reindex, mem_blockSum]
  refine and_congr (iff_of_eq (congrArg (· ∈ X.1) ?_)) (iff_of_eq (congrArg (· ∈ Y.1) ?_)) <;>
    funext a <;> rcases a with a | a <;> rfl

theorem blockSum_eq_inf_comap (S : A.M.Sub ι) (S' : A.M.Sub κ) : blockSum2 S S' =
    S.comap2 (intMatrixCast ℚ (projLeft ι κ)) ⊓ S'.comap2 (intMatrixCast ℚ (projLeft κ ι) * equivMatrix ℚ (.sumComm ι κ)) := by
  refine sub_ext fun y => ?_
  rw [mem_blockSum, mem_inf_iff, mem_matrix_comap_iff, mem_matrix_comap_iff, arithmeticAction_mul_apply, arithmeticAction_permMatrix, arithmeticAction_fstProjection, arithmeticAction_fstProjection]
  rfl

theorem app_blockSum (φ : A.M.toSubmoduleModel.Hom A.M.toSubmoduleModel) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (blockSum2 S S') = blockSum2 (φ.app ι S) (φ.app κ S') := by
  rw [blockSum_eq_inf_comap, blockSum_eq_inf_comap, map_inf, φ.comapComm, φ.comapComm]

theorem tau_nonneg (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) : 0 ≤ A.tau2 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem tau_act (g : finiteRenamingGroup CoordSlot) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.tau2 t ((A.act.hom g).app ι S) = A.tau2 t S := by
  simp only [ArithmeticModel.tau2, ArithmeticModel.localDefect_eq_toReal, ArithmeticModel.extendedLocalDefect_renaming]

theorem tau_reindex (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tau2 (t.submatrix f.symm e.symm) (perm_matrix e S) = A.tau2 t S := by
  simp only [ArithmeticModel.tau2, ArithmeticModel.localDefect_eq_toReal, ArithmeticModel.extendedLocalDefect_reindex]

theorem tau_fromBlocks (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.Generated S)
    (h' : A.Generated S') : A.tau2 (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = A.tau2 t S + A.tau2 t' S' := by
  have h₁ := ArithmeticModel.matrix_cost_ne_top_of_generated t h; have h₂ := ArithmeticModel.matrix_cost_ne_top_of_generated t' h'
  rw [ArithmeticModel.tau2, ArithmeticModel.tau2, ArithmeticModel.tau2, ← (ArithmeticModel.summable_log_mul_localDefect h₁).tsum_add (ArithmeticModel.summable_log_mul_localDefect h₂)]
  refine tsum_congr fun ℓ => ?_
  rw [ArithmeticModel.localDefect_eq_toReal, ArithmeticModel.localDefect_eq_toReal, ArithmeticModel.localDefect_eq_toReal, ArithmeticModel.extendedLocalDefect_blockDiagonal,
    ENNReal.toReal_add (ArithmeticModel.extendedLocalDefect_ne_top ℓ h₁) (ArithmeticModel.extendedLocalDefect_ne_top ℓ h₂), mul_add]

theorem tau_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) :
    A.tau2 (s * t) S ≤ A.tau2 s (mapIntMatrix t S) + A.tau2 t S := by
  have h₁ := ArithmeticModel.matrix_cost_ne_top_of_generated t h; have h₂ := ArithmeticModel.matrix_cost_ne_top_of_generated s (generated_map (intMatrixCast ℚ t) h)
  have h₃ := ArithmeticModel.matrix_cost_ne_top_of_generated (s * t) h
  have hle : A.globalMapDefect (s * t) S ≤ A.globalMapDefect s (mapIntMatrix t S) + A.globalMapDefect t S := by
    rw [ArithmeticModel.globalMapDefect, ArithmeticModel.globalMapDefect, ArithmeticModel.globalMapDefect, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun ℓ => by rw [← mul_add]; gcongr; exact ArithmeticModel.extendedLocalDefect_mul_le ℓ s t S
  rw [ArithmeticModel.tau_eq_toReal_extendedTau h₁, ArithmeticModel.tau_eq_toReal_extendedTau h₂, ArithmeticModel.tau_eq_toReal_extendedTau h₃, ← ENNReal.toReal_add h₂ h₁]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₂, h₁⟩) hle

private theorem exists_left_inverse_mul_det [DecidableEq ι] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ s : Matrix ι κ ℤ, s * t = (t.transpose * t).det • (1 : Matrix ι ι ℤ) ∧ (t.transpose * t).det ≠ 0 := by
  refine ⟨(t.transpose * t).adjugate * t.transpose, by rw [Matrix.mul_assoc, Matrix.adjugate_mul], fun h0 => ?_⟩
  obtain ⟨v, hVNeZero, hMulVec⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have htv : t.mulVec v = 0 := by
    have h := congrArg (dotProduct v) hMulVec
    rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    exact dotProduct_self_eq_zero.1 h
  exact hVNeZero (ht (by rw [htv, Matrix.mulVec_zero]))

theorem dim_commutant {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    FiniteRankModel.size2 (mapIntMatrix t S) = FiniteRankModel.size2 S := by
  classical
  obtain ⟨s, hst, hq⟩ := exists_left_inverse_mul_det ht
  set q := (t.transpose * t).det
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hinv : ((q : ℚ)⁻¹ • intMatrixCast ℚ s) * intMatrixCast ℚ t = 1 := by
    have h1 : intMatrixCast ℚ s * intMatrixCast ℚ t = (q : ℚ) • 1 := by
      ext i j; simpa [intMatrixCast, Matrix.mul_apply, Matrix.one_apply] using congrArg (fun m => (m i j : ℚ)) hst
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have hBotImageEqBot : (SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t) ⊥ : A.M.Sub ι) = ⊥ := sub_ext fun x => by
    rw [mem_matrix_comap_iff]
    refine ⟨fun h => (Submodule.mem_bot ℚ).2 ?_, fun h => by rw [(Submodule.mem_bot ℚ).1 h, map_zero]; exact zero_mem _⟩
    rw [← AuxiliaryTheory.arithmeticAction_one_apply (R := ℚ) x, ← hinv, AuxiliaryTheory.arithmeticAction_mul_apply, (Submodule.mem_bot ℚ).1 h, map_zero]
  conv_rhs => rw [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S]
  rw [hBotImageEqBot, inf_bot_eq, FiniteRankModel.dim_bot, add_zero]

theorem tau_smul {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.Generated S) : A.tau2 ((q : ℤ) • t) S = A.tau2 t S + FiniteRankModel.size2 S * Real.log q := by
  have hQCastNeZero : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
  have h₁ := ArithmeticModel.matrix_cost_ne_top_of_generated t h; have h₂ := ArithmeticModel.matrix_cost_ne_top_of_generated ((q : ℤ) • t) h
  have hpos : 0 ≤ FiniteRankModel.size2 (mapIntMatrix t S) * Real.log |((q : ℤ) : ℝ)| :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by simp; exact_mod_cast hq))
  rw [ArithmeticModel.tau_eq_toReal_extendedTau h₁, ArithmeticModel.tau_eq_toReal_extendedTau h₂, ArithmeticModel.extendedTau_smul hQCastNeZero, ENNReal.toReal_add h₁ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpos, dim_commutant ht]
  simp

end AuxiliaryTheory.GeneratedSubmoduleCone
