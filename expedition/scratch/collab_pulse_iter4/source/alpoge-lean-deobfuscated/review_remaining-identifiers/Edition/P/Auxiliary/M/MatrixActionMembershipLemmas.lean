/- Reading edition
Collects membership and composition lemmas for matrix actions on submodule systems,
invariance of dimension under injective integer matrices, and subadditivity of the global
map defect over primes.
-/

module
public import P.Auxiliary.E.EliminationInductiveEntropyBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Foundations
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section GroupAction2
variable {R : Type} [CommRing R]

theorem arithmeticAction_apply {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    act2 W t x k = ∑ i, t k i • x i := rfl

theorem arithmeticAction_mul_apply {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : act2 W (s * t) x = act2 W s (act2 W t x) := AuxiliaryTheory.arithmeticAction_mul_apply s t x

theorem arithmeticAction_one_apply {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    act2 W (1 : Matrix ι ι R) x = x := AuxiliaryTheory.arithmeticAction_one_apply x

variable {M : SubmoduleModel.{u} R}

theorem mem_map2 {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, act2 M.W t x = y := Iff.rfl

theorem mem_comap2 {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.comap2 t).1 ↔ act2 M.W t x ∈ S.1 := Iff.rfl

theorem mem_inf2 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

theorem mem_bot2 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_prod2 {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.blockSum S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem sub_ext {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := SubmoduleModel.Sub.ext h

theorem map_map2 (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := SubmoduleModel.Sub.map_map2 s t S

theorem map_one2 [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := SubmoduleModel.Sub.map_one2 S

theorem inf_comap_bot_eq_bot_of_left_inv [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ SubmoduleModel.Sub.comap2 t ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 ?_
  have h0 : act2 M.W t x = 0 := (Submodule.mem_bot R).1 hx.2
  calc x = act2 M.W (s * t) x := by rw [h, AuxiliaryTheory.arithmeticAction_one_apply]
    _ = 0 := by rw [AuxiliaryTheory.arithmeticAction_mul_apply, h0, map_zero]

theorem eq_bot_of_isEmpty [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  SubmoduleModel.Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)

theorem rel_le_rel_map_of_left_inv (N : MeasuredSystem.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toSubmoduleModel.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  classical
  have hk : (⊥ : N.toSubmoduleModel.Sub κ).comap2 t = ⊥ := by
    simpa using inf_comap_bot_eq_bot_of_left_inv (M := N.toSubmoduleModel) h (⊤ : N.toSubmoduleModel.Sub ι)
  have hY : (Y.map t).comap2 t = Y := by rw [SubmoduleModel.Sub.comap_map_eq2, hk, sup_bot_eq]
  have h1 := N.rel_map t X (Y.map t)
  have h2 := N.rel_map (1 : Matrix κ κ R) (X.map t) (Y.map t)
  rw [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one] at h2
  rw [← h2, h1, hY]

theorem dim_nonneg {N : FiniteRankModel.{u} R} (S : N.Sub ι) : 0 ≤ FiniteRankModel.size2 S := ENNReal.toReal_nonneg

theorem dim_map_le {N : FiniteRankModel.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : FiniteRankModel.size2 (M := N) (S.map t) ≤ FiniteRankModel.size2 S := FiniteRankModel.dim_map_le t S

theorem dim_map_eq_of_left_inv {N : FiniteRankModel.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : FiniteRankModel.size2 (M := N) (S.map t) = FiniteRankModel.size2 S := by
  have e := FiniteRankModel.dim_eq_map_add_ker t S
  rw [inf_comap_bot_eq_bot_of_left_inv (M := N.toSubmoduleModel) h S, FiniteRankModel.dim_bot, add_zero] at e
  exact e.symm

end GroupAction2

omit [Fintype ι] [Fintype μ] in
theorem castMatrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem castMatrix_one [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem exists_left_inv_of_injective [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * intMatrixCast ℚ g = 1 := by
  classical
  have hColsIndependent : LinearIndependent ℤ (intMatrixCast ℚ g).col := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : g.mulVec c = g.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, intMatrixCast, zsmul_eq_mul, Pi.zero_apply] at hk
      exact_mod_cast
        (by simpa [Matrix.mulVec, dotProduct, mul_comm] using hk : ((g.mulVec c k : ℤ) : ℚ) = 0)
    exact fun i => congrFun (hg h0) i
  have hQ : Function.Injective (intMatrixCast ℚ g).mulVec :=
    Matrix.mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 hColsIndependent)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (intMatrixCast ℚ g))
    (LinearMap.ker_eq_bot.2 fun x y hxy => hQ (by simpa [Matrix.toLin'_apply] using hxy))
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' (intMatrixCast ℚ g), ← LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_id]

variable {A : ArithmeticModel}
open ArithmeticModel

theorem intMap_intMap (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapIntMatrix s (mapIntMatrix t S) = mapIntMatrix (s * t) S := by
  simp only [ArithmeticModel.mapIntMatrix, SubmoduleModel.Sub.map_map2, castMatrix_mul]

theorem dim_intMap_of_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteRankModel.size2 (mapIntMatrix g S) = FiniteRankModel.size2 S := by
  classical exact (exists_left_inv_of_injective hg).elim fun _ hs => dim_map_eq_of_left_inv hs S

theorem defect_eq_zero_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.globalMapDefect t S = 0 := by simp [ArithmeticModel.globalMapDefect, ArithmeticModel.extendedLocalDefect_of_left_inverse _ h S]

theorem tsum_log_weighted_add_le {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h ℓ) zero_le

theorem defect_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalMapDefect (s * t) S ≤ A.globalMapDefect s (mapIntMatrix t S) + A.globalMapDefect t S := by
  unfold ArithmeticModel.globalMapDefect
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (ArithmeticModel.extendedLocalDefect_mul_le ℓ s t S) zero_le

private theorem equiv_matrix_mul_symm (R : Type) [CommRing R] {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : κ ≃ ι) :
    equivMatrix R e * equivMatrix R e.symm = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i')]
  · simp [equivMatrix, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [equivMatrix, Ne.symm hk]
  · simp

theorem defect_zero_of_reindex (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = equivMatrix ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.Elimination2 κ (mapIntMatrix t S) a c X y) :
    A.globalMapDefect t S = 0 ∧ A.Elimination2 ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  subst ht
  refine ⟨defect_eq_zero_of_left_inv (equiv_matrix_mul_symm ℤ e) S, ?_⟩
  have hc : intMatrixCast ℚ (equivMatrix ℤ e.symm) = equivMatrix ℚ e.symm := by
    ext k i; simp only [intMatrixCast, equivMatrix, Matrix.map_apply]; split_ifs <;> simp
  have hS : ArithmeticModel.perm_matrix e (mapIntMatrix (equivMatrix ℤ e.symm) S) = S := by
    show SubmoduleModel.Sub.map (equivMatrix ℚ e) (SubmoduleModel.Sub.map (intMatrixCast ℚ (equivMatrix ℤ e.symm)) S) = S
    rw [SubmoduleModel.Sub.map_map2, hc, equiv_matrix_mul_symm, SubmoduleModel.Sub.map_one2]
  exact hS ▸ h.perm_matrix e

end Foundations
end AuxiliaryTheory
