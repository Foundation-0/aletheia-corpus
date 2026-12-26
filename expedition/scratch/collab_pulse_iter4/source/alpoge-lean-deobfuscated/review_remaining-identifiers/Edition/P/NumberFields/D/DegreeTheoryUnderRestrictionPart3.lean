/- Reading edition
Proves block expansion and permutation compatibilities of the stacking embedding, entry
and height bounds for integral matrices, and a degree lower bound, then builds the
restricted degree theory.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart3
import P.Auxiliary.I.IntegerMatrixCastsAndSubspaceDegrees
import P.Auxiliary.M.MatrixActionMembershipCalculus

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace FieldBounds2

section ModuleBasics
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem arithmeticAction_tensor_identity [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    act2 W (intMatrixCast R (matrixTensorIdentity n t)) y = fun p => act2 W (intMatrixCast R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [arithmeticAction_apply, arithmeticAction_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [intMatrixCast, matrixTensorIdentity, Ne.symm hc]) (by simp)]
  simp [intMatrixCast, matrixTensorIdentity]

theorem matrix_tensor_identity_selection_matrix (f : κ → ι) : matrixTensorIdentity n (selectionMatrix ℤ f) = selectionMatrix ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixTensorIdentity, selectionMatrix, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem tensor_identity_equivMatrix (e : ι ≃ κ) : matrixTensorIdentity n (equivMatrix ℤ e) = equivMatrix ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixTensorIdentity, equivMatrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end ModuleBasics

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem restrict_scalars_int_matrix_cast2 (t : Matrix κ ι ℤ) : restrictScalarsMatrix b (intMatrixCast 𝔽 t) = intMatrixCast ℚ (matrixTensorIdentity n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [restrictScalarsMatrix, intMatrixCast, Matrix.of_apply, Matrix.map_apply, matrixTensorIdentity]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem castMatrix_selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : intMatrixCast R (selectionMatrix ℤ f) = selectionMatrix R f := selection_map (Int.castRingHom R) f

theorem intMatrixCast_permMatrix (R : Type) [CommRing R] (e : ι ≃ κ) : intMatrixCast R (equivMatrix ℤ e) = equivMatrix R e := by
  funext k i; simp [intMatrixCast, equivMatrix, apply_ite (Int.cast : ℤ → R)]

theorem restrict_scalars_selection_matrix2 (f : κ → ι) : restrictScalarsMatrix b (selectionMatrix 𝔽 f) = selectionMatrix ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← castMatrix_selectionMatrix, restrict_scalars_int_matrix_cast2, matrix_tensor_identity_selection_matrix, castMatrix_selectionMatrix]

theorem expand_permMatrix (e : ι ≃ κ) : restrictScalarsMatrix b (equivMatrix 𝔽 e) = equivMatrix ℚ (e.prodCongr (Equiv.refl n)) := by
  rw [← intMatrixCast_permMatrix, restrict_scalars_int_matrix_cast2, tensor_identity_equivMatrix, intMatrixCast_permMatrix]
end Regular

section Stable
variable {A : ArithmeticModel} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FiniteRankModel.{0} 𝔽} (st : RestrictionOfScalars b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem e_map_int_matrix_cast (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (intMatrixCast 𝔽 t)) = ArithmeticModel.mapIntMatrix (matrixTensorIdentity n t) (st.e ι S) := by
  rw [st.map, restrict_scalars_int_matrix_cast2]

theorem embed_map_permMatrix (e : ι ≃ κ) (S : N.Sub ι) :
    st.e κ (S.map (equivMatrix 𝔽 e)) = ArithmeticModel.perm_matrix (e.prodCongr (Equiv.refl n)) (st.e ι S) := by
  rw [st.map, expand_permMatrix]

theorem e_block_sum (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.blockSum S') =
      ArithmeticModel.perm_matrix (Equiv.sumProdDistrib ι κ n).symm (ArithmeticModel.blockSum2 (st.e ι S) (st.e κ S')) := by
  have h : (S.blockSum S' : N.Sub (ι ⊕ κ)) = S.comap2 (selectionMatrix 𝔽 Sum.inl) ⊓ S'.comap2 (selectionMatrix 𝔽 Sum.inr) :=
    SubmoduleModel.Sub.ext2 fun x => by
      simp only [SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comap2, arithmeticAction_selection_apply]; rfl
  rw [h, map_inf, st.comap, st.comap, restrict_scalars_selection_matrix2, restrict_scalars_selection_matrix2]
  refine SubmoduleModel.Sub.ext2 fun x => ?_
  simp only [SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comap2, arithmeticAction_selection_apply, MatrixAndDegreeTheory.mem_reindex, SubmoduleModel.Sub.mem_prod2]
  rfl

theorem embed_comap_inclusion (S : N.Sub (ι ⊕ κ)) :
    st.e κ (S.comap2 (intMatrixCast 𝔽 (inclRight ι κ))) = ArithmeticModel.flat (ArithmeticModel.perm_matrix (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.comap, restrict_scalars_int_matrix_cast2]
  refine SubmoduleModel.Sub.ext2 fun y => ?_
  simp only [SubmoduleModel.Sub.mem_comap2, arithmeticAction_tensor_identity, MatrixAndDegreeTheory.arithmeticAction_sndInclusion, MatrixAndDegreeTheory.mem_reindex]
  refine Iff.of_eq (congrArg (fun z => z ∈ (st.e (ι ⊕ κ) S).1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

theorem embed_map_projLeft (S : N.Sub (ι ⊕ κ)) :
    st.e ι (S.map (intMatrixCast 𝔽 (projLeft ι κ))) = ArithmeticModel.sharp_inequalities_and_all_degrees (ArithmeticModel.perm_matrix (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.map, restrict_scalars_int_matrix_cast2]
  refine SubmoduleModel.Sub.ext2 fun y => ?_
  rw [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), MatrixAndDegreeTheory.mem_reindex.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [arithmeticAction_tensor_identity, MatrixAndDegreeTheory.arithmeticAction_fstProjection]
  · rintro ⟨x, hx, rfl⟩
    rw [MatrixAndDegreeTheory.mem_reindex] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [arithmeticAction_tensor_identity, MatrixAndDegreeTheory.arithmeticAction_fstProjection]
end Stable

theorem tau_projLeft_sumProdDistrib {A : ArithmeticModel} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.tau2 (projLeft (ι × n) (κ × n)) (ArithmeticModel.perm_matrix (Equiv.sumProdDistrib ι κ n) X) = A.tau2 (matrixTensorIdentity n (projLeft ι κ)) X := by
  have h : (matrixTensorIdentity n (projLeft ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      projLeft (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrixTensorIdentity, projLeft, eq_comm]
    · simp [matrixTensorIdentity, projLeft]
  rw [← h]
  exact GeneratedSubmoduleCone.tau_reindex _ _ _ _

section FintypeIndices
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem matrixHeight_tensor_identity [Nonempty n] (g : Matrix κ ι ℤ) : matrixHeight (matrixTensorIdentity n g) = matrixHeight g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrixTensorIdentity, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrixTensorIdentity n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrixTensorIdentity]

omit [Fintype κ] in
theorem tensor_identity_mulVec (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixTensorIdentity n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixTensorIdentity, ite_mul]

omit [Fintype κ] in
theorem tensor_identity_mulVec_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixTensorIdentity n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← tensor_identity_mulVec, ← tensor_identity_mulVec, h]
  exact congrFun (hg h') i

theorem logRowSupport_tensor_identity (g : Matrix κ ι ℤ) : logRowSupport (matrixTensorIdentity n g) = Fintype.card n * logRowSupport g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrixTensorIdentity n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixTensorIdentity]
    · intro i h
      simp_all [matrixTensorIdentity]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixTensorIdentity]
    · intro i _
      rfl
  unfold logRowSupport
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end FintypeIndices

section NumberFieldBasis
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : ArithmeticModel2 A 𝔽} (hBAdmissible2 : ArithmeticRestrictionOfScalars (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include hBAdmissible2

theorem tau_blockExpand_embed (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.tau2 (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (hBAdmissible2.st.e ι S) = finrank ℚ 𝔽 * B.tau2 t S := by
  simp only [ArithmeticModel.tau2, ArithmeticModel.localDefect_eq_toReal, ← hBAdmissible2.tau, ENNReal.toReal_mul, ENNReal.toReal_natCast, ArithmeticModel2.tau2,
    ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

theorem matrix_cost_ne_top_of_generated (d : DegreeTheory A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.Generated S) : B.globalMapDefect t S ≠ ∞ := by
  have h := d.summable (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (hBAdmissible2.st.e ι S) (hBAdmissible2.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.globalMapDefect (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (hBAdmissible2.st.e ι S) = finrank ℚ 𝔽 * B.globalMapDefect t S := by
    simp only [ArithmeticModel.globalMapDefect, ← hBAdmissible2.tau, ArithmeticModel2.globalMapDefect, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end NumberFieldBasis

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def expandIntegralMatrix (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem repr_coe_eq_integral_repr {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem restrict_scalars_integral_matrix {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    restrictScalarsMatrix b (toFieldMatrix g) = intMatrixCast ℚ (expandIntegralMatrix ω g) := by
  funext k i
  simp only [restrictScalarsMatrix, toFieldMatrix, intMatrixCast, expandIntegralMatrix, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    repr_coe_eq_integral_repr ω hb]

omit [NumberField 𝔽] in
theorem expandIntegralMatrix_mulVec (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (expandIntegralMatrix ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have hReprSum : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [hReprSum] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, expandIntegralMatrix]

omit [NumberField 𝔽] in
theorem expandIntegralMatrix_injective {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (expandIntegralMatrix ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← expandIntegralMatrix_mulVec, ← expandIntegralMatrix_mulVec, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem rowLogCost_le_sizeLogCost {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    logRowSupport g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold logRowSupport
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem logHouse_nonneg5 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ logHouse x :=
  Real.log_nonneg (le_max_left _ _)

theorem log_root_discriminant_nonneg4 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ logRootDiscriminant 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : IntegralBasisBounds 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

omit [Fintype ι] [Fintype κ] in
theorem abs_integralMatrix_entry_le (g : Matrix κ ι (𝓞 𝔽)) (k : κ × Fin (finrank ℚ 𝔽)) (i : ι × Fin (finrank ℚ 𝔽)) :
    |(expandIntegralMatrix ω g k i : ℝ)| ≤ integralBasisConstant 𝔽 ^ 2 * Real.exp (logRootDiscriminant 𝔽) * Real.exp (logHouse (g k.1 i.1)) := by
  simp only [expandIntegralMatrix, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  refine (good.repr_le_house _ _).trans ?_
  have h1 : house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) ≤ house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽) := by
    push_cast
    exact house_mul_le _ _
  have h2 := good.house_le_of_places i.2
  have h3 : house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) ≤ Real.exp (logHouse (g k.1 i.1)) := by
    rw [logHouse, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have hB : 0 ≤ integralBasisConstant 𝔽 := (Real.exp_pos _).le
  calc integralBasisConstant 𝔽 * house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽)
      ≤ integralBasisConstant 𝔽 * (house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽)) :=
        mul_le_mul_of_nonneg_left h1 hB
    _ ≤ integralBasisConstant 𝔽 * (Real.exp (logHouse (g k.1 i.1)) * (integralBasisConstant 𝔽 * Real.exp (logRootDiscriminant 𝔽))) := by
        gcongr
        exact house_nonneg _
    _ = _ := by ring

theorem log_entry_size_le_log_bound [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 𝔽)) (c : ℝ) (hc : ∀ k i, logHouse (g k i) ≤ c) :
    Real.log (matrixHeight (expandIntegralMatrix ω g)) ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + logRootDiscriminant 𝔽 := by
  have hD : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (logHouse_nonneg5 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + logRootDiscriminant 𝔽 := by
    have := log_root_discriminant_nonneg4 𝔽
    positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Fin (finrank ℚ 𝔽)) × (ι × Fin (finrank ℚ 𝔽)) => (expandIntegralMatrix ω g p.1 p.2).natAbs)
  rw [matrixHeight, hp]
  rcases Nat.eq_zero_or_pos (expandIntegralMatrix ω g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (abs_integralMatrix_entry_le good g p.1 p.2).trans ?_
  rw [integralBasisConstant, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hc p.1.1 p.2.1])
end Bounds

section Main
variable {A : ArithmeticModel} (d : DegreeTheory A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : ArithmeticModel2 A 𝔽} (good : IntegralBasisBounds 𝔽 ω) (hBAdmissible2 : ArithmeticRestrictionOfScalars (ω := ω) B)

theorem finrank_rat_cast_pos9 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

include hBAdmissible2 in
theorem embed_map_integral {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) :
    hBAdmissible2.st.e ι (S.map (toFieldMatrix g)) = ArithmeticModel.mapIntMatrix (expandIntegralMatrix ω g) (hBAdmissible2.st.e ι S) := by
  rw [hBAdmissible2.st.map, restrict_scalars_integral_matrix ω hBAdmissible2.b_eq]

include d good hBAdmissible2 in
theorem deg_map_lower_bound {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) (c : ℝ) (hS : B.Generated S)
    (hg : Function.Injective g.mulVec) (hc : ∀ k i, logHouse (g k i) ≤ c) :
    d.deg (hBAdmissible2.st.e ι S) / finrank ℚ 𝔽 - Fintype.card ι * (c + degreeErrorConstant 𝔽 + Real.log (1 + Fintype.card ι)) ≤
      d.deg (hBAdmissible2.st.e ι (S.map (toFieldMatrix g))) / finrank ℚ 𝔽 := by
  have hD := finrank_rat_cast_pos9 (𝔽 := 𝔽)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (toFieldMatrix g) : B.M.Sub ι) = S := SubmoduleModel.Sub.ext2 fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set X := hBAdmissible2.st.e ι S
  set D : ℝ := (finrank ℚ 𝔽 : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ 𝔽)) ^ 2
  have hX := hBAdmissible2.word ι S hS
  have h := d.commutant_bound_of_pow_sub (expandIntegralMatrix ω g) X hX (expandIntegralMatrix_injective ω hg)
  rw [← embed_map_integral hBAdmissible2] at h
  have hCoordBound := GeneratedSubmoduleCone.tau_nonneg (expandIntegralMatrix ω g) hX
  have hlg : FiniteRankModel.size2 X ≤ m * D := by
    refine (FiniteRankModel.dim_strictMono.monotone le_top).trans_eq ?_
    rw [FiniteRankModel.dim_top, A.mass, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hLogNonneg : 0 ≤ Real.log (matrixHeight (expandIntegralMatrix ω g)) := Real.log_natCast_nonneg _
  have hGoodCoeff := log_entry_size_le_log_bound good g c hc
  have hCardBound := rowLogCost_le_sizeLogCost (expandIntegralMatrix ω g)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hCardBound
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := 𝔽))
  have hsplit : Real.log (1 + m * D) ≤ Real.log (1 + m) + Real.log D := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs : Real.log D ≤ s := by nlinarith [sq_nonneg (Real.log D + 1 / 2)]
  have hLogProdLe : FiniteRankModel.size2 X * Real.log (matrixHeight (expandIntegralMatrix ω g)) ≤
      m * D * (c + 8 * s + logRootDiscriminant 𝔽) :=
    mul_le_mul hlg hGoodCoeff hLogNonneg (by positivity)
  have hMDNonneg : 0 ≤ m * D := by positivity
  have hSizeLe : logRowSupport (expandIntegralMatrix ω g) ≤ m * D * (Real.log (1 + m) + s) := by
    have h2 : Real.log (1 + m) + Real.log D ≤ Real.log (1 + m) + s := by linarith
    exact hCardBound.trans (mul_le_mul_of_nonneg_left (hsplit.trans h2) hMDNonneg)
  rw [div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
  unfold degreeErrorConstant
  nlinarith

include d good hBAdmissible2 in
def restrictedDegreeTheory : ArithmeticDegreeTheory d B where
  deg S := d.deg (hBAdmissible2.st.e _ S) / finrank ℚ 𝔽
  summable t S hS := matrix_cost_ne_top_of_generated hBAdmissible2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (hBAdmissible2.word _ S hS)) (Nat.cast_nonneg _)
  blockSum S S' hS hS' := by
    rw [e_block_sum hBAdmissible2.st, d.reindex _ _ (ArithmeticModel.generated_direct_sum (hBAdmissible2.word _ S hS) (hBAdmissible2.word _ S' hS')),
      d.blockSum _ _ (hBAdmissible2.word _ S hS) (hBAdmissible2.word _ S' hS'), add_div]
  reindex e S hS := by
    rw [embed_map_permMatrix hBAdmissible2.st, d.reindex _ _ (hBAdmissible2.word _ S hS)]
  act g := fun S hS => by
    rw [hBAdmissible2.act, d.act _ _ (hBAdmissible2.word _ S hS)]
  commutant_bound_of_pow_sub g S hS hg := by
    have hD := finrank_rat_cast_pos9 (𝔽 := 𝔽)
    have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have h := d.commutant_bound_of_pow_sub (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) g) (hBAdmissible2.st.e _ S) (hBAdmissible2.word _ S hS) (tensor_identity_mulVec_injective hg)
    rw [← e_map_int_matrix_cast hBAdmissible2.st, matrixHeight_tensor_identity, logRowSupport_tensor_identity, tau_blockExpand_embed hBAdmissible2, hBAdmissible2.st.size2, Fintype.card_fin] at h
    rw [div_add' _ _ _ hD.ne', div_sub' hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  cut S hS := by
    have hD := finrank_rat_cast_pos9 (𝔽 := 𝔽)
    have hX := hBAdmissible2.word _ S hS
    have h := d.cut _ (ArithmeticModel.generated_map (equivMatrix ℚ (Equiv.sumProdDistrib _ _ (Fin (finrank ℚ 𝔽)))) hX)
    rw [d.reindex _ _ hX, tau_projLeft_sumProdDistrib, tau_blockExpand_embed hBAdmissible2, ← embed_comap_inclusion hBAdmissible2.st, ← embed_map_projLeft hBAdmissible2.st] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  injBound g S c hS hg hc := deg_map_lower_bound d good hBAdmissible2 g S c hS hg hc
  deg_ext U hU := by
    rw [hBAdmissible2.st_ext, MatrixAndDegreeTheory.deg_stack d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(finrank_rat_cast_pos9 (𝔽 := 𝔽)).ne']
end Main

end FieldBounds2

theorem degree_theory_exists : DegreeTheoryFromScalarRestriction := fun _A d hD5 _ _ _ω _B good hBAdmissible2 =>
  ⟨FieldBounds2.restrictedDegreeTheory d good hBAdmissible2⟩

end ArithmeticCore.NumberFields
