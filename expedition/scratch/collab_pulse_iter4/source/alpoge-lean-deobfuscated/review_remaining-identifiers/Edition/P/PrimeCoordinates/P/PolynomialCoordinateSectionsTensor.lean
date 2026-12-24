/- Reading edition
Encodes coordinate vectors as polynomial sections in RatFunc K ⊗ W, proves saturation and
clearing properties for graded families, and relates them to unit submodules.
-/

module
public import P.PrimeCoordinates.L.LocalLatticesAndSpecializationRelation
public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
public import P.Auxiliary.P.PolynomialCoefficientMatrixFamilies

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberBounds
open LocalModels
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]

private theorem scalar_smul_algebraMap_poly (c : K) (p : K[X]) : c • polyToRatFunc p = polyToRatFunc (c • p) :=
  (map_smul (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c p).symm
private theorem sum_coeff_smul_monomial_eq2 {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ r : Fin e, f.coeff r • polyToRatFunc (X ^ (r : ℕ)) = polyToRatFunc f := by
  rw [sum_fin (fun i a => a • polyToRatFunc (X ^ i)) (by simp) hf, Polynomial.sum]
  simp only [scalar_smul_algebraMap_poly, smul_X_eq_monomial, ← map_sum]
  exact congrArg polyToRatFunc (sum_monomial_eq f)
variable (K) in
def copyIndex (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (polyToRatFunc (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem polyTensor_apply (e : ℕ) (x : Fin e → W) : copyIndex K e x = ∑ i : Fin e, polyToRatFunc (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp [copyIndex]

theorem polyTensor_arithmeticAction {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    copyIndex K e (act2 W t x) = ∑ j, polyToRatFunc (f j) ⊗ₜ x j := by
  simp only [polyTensor_apply, arithmeticAction_apply, tmul_sum, tmul_smul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hd | h0
  · simp only [smul_tmul', ← sum_tmul, sum_coeff_smul_monomial_eq2 hd]
  · simp [h0]

theorem polyTensor_multMatrix {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    copyIndex K e' (act2 W (multMatrix q e e') x) = polyToRatFunc q • copyIndex K e x := by
  rw [polyTensor_arithmeticAction (fun j : Fin e => q * X ^ (j : ℕ)) (multMatrix q e e') (fun _ _ => rfl) x
    fun j => Or.inl (PolynomialAction.degree_mul_lt_of_natDegree_le le_rfl (PolynomialAction.degree_X_pow_lt j.2) h), polyTensor_apply, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem polyTensor_chartMatrix_symPow (c : K) (e : ℕ) (u : Fin e → W) :
    copyIndex K e (act2 W (symPowMatrix (chartMatrix (c : OnePoint K)) e) u) = ∑ j : Fin e, polyToRatFunc ((X - C c) ^ (j : ℕ)) ⊗ₜ u j :=
  polyTensor_arithmeticAction _ _ (fun r j => by simp [symPowMatrix, chartMatrix, linearForm, sub_eq_add_neg]) u
    fun j => Or.inl (PolynomialAction.degree_lt_of_natDegree_lt (by simp))

theorem specializesTo_polyTensor_evalRow (c : K) (e : ℕ) (x : Fin e → W) : SpecializesTo c (copyIndex K e x) (act2 W (evalRow (c, 1) e) x ()) := by
  rw [polyTensor_apply, arithmeticAction_apply]
  exact specializesTo_sum _ fun i _ => by simpa [evalRow] using specializesTo_poly_tmul c (X ^ (i : ℕ)) (x i)

theorem exists_polyTensor_degree_bound {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (polyToRatFunc q)⁻¹) • copyIndex K e' y ∈ regularTensorSubmodule OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, copyIndex K e x = copyIndex K e' y := by
  have hy : ∀ i : Fin e', e ≤ (i : ℕ) → y i = 0 := fun i hi => by
    refine (Module.forall_dual_apply_eq_zero_iff K (y i)).1 fun φ => ?_
    have hc : (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)).coeff i = φ (y i) := by
      simp [finsetSum_coeff, coeff_X_pow, Fin.val_inj]
    rcases eq_or_ne (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)) 0 with h0 | h0
    · rw [← hc, h0, coeff_zero]
    have hm := co_mem φ h
    rw [LinearMap.map_smul, polyTensor_apply, co_sum_tmul, smul_eq_mul, mul_assoc, ← div_eq_inv_mul,
      X_zpow_mul_div_mem_infty_iff c h0 hq] at hm
    exact hc ▸ coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨act2 W (LocalModels.trunc K e e') y, ?_⟩
  rw [polyTensor_arithmeticAction (fun j : Fin e' => X ^ (j : ℕ)) (LocalModels.trunc K e e') (fun r j => (coeff_X_pow _ _).symm) y
    fun j => (lt_or_ge (j : ℕ) e).imp PolynomialAction.degree_X_pow_lt (hy j), polyTensor_apply]
end Module

variable {M : FiniteRankModel.{0} K} {a : StructuralData M}

def InGradedFamily (a : StructuralData M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = copyIndex K e y

theorem InGradedFamily.poly_smul_add (h : a.IsShiftStable) {w w'} (hw : InGradedFamily a w) (hw' : InGradedFamily a w') (q q' : K[X]) :
    InGradedFamily a (polyToRatFunc q • w + polyToRatFunc q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have h1 : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have h2 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  refine ⟨_, _, add_mem (PolynomialAction.map_mul_polynomial_le h h1 (Submodule.mem_map_of_mem hy))
    (PolynomialAction.map_mul_polynomial_le h h2 (Submodule.mem_map_of_mem hy')), ?_⟩
  rw [map_add, polyTensor_multMatrix h1, polyTensor_multMatrix h2]

theorem InGradedFamily.of_xSubC_smul (h : a.IsSaturated2) {c : K} {w} (hw : w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : InGradedFamily a (wittVariables c • w)) : InGradedFamily a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have h0 : act2 M.W (evalRow (c, 1) e) y = 0 := by
    funext u; cases u
    exact ((he ▸ specializesTo_xSubC_smul_zero hw).unique2 (specializesTo_polyTensor_evalRow c e y)).symm
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (xSubC_ne_zero c) ?_⟩
    simp [he, polyTensor_apply]
  | succ e =>
    have hk : y ∈ (SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (evalRow (c, 1) (e + 1)) ⊥).1 :=
      Submodule.mem_comap.2 ((Submodule.mem_bot K).2 h0)
    rw [comap_evalRow_bot_eq_map_shiftMatrix (by simp) e] at hk
    obtain ⟨z, -, hz⟩ := hk
    dsimp only at hz
    have hl : (C 1 * X + C (-c) : K[X]) = X - C c := by simp [sub_eq_add_neg]
    refine ⟨e, z, ?_, ?_⟩
    · rw [← h 1 (-c) e (by simp)]
      exact Submodule.mem_comap.2 (hz ▸ hy)
    · refine smul_right_injective _ (xSubC_ne_zero c) ?_
      show wittVariables c • w = wittVariables c • copyIndex K e z
      rw [he, ← hz, shiftMatrix_eq_multMatrix, polyTensor_multMatrix (by have := natDegree_linear_le (a := (1 : K)) (b := -c); omega), hl,
        algebraMap_X_sub_C]

theorem InGradedFamily.of_scalar [IsAlgClosed K] (h : a.IsSaturated2) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : InGradedFamily a (polyToRatFunc q • w)) :
    InGradedFamily a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨d, rfl⟩ := natDegree_eq_zero.1 hn
    have hd : d ≠ 0 := by rintro rfl; exact hq C_0
    obtain ⟨e, y, hy, he⟩ := h'
    refine ⟨e, d⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, ← he, ← mul_one (C d), ← smul_eq_C_mul, ← scalar_smul_algebraMap_poly, map_one, smul_assoc, one_smul, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    refine ih hq' (fun c' hc' => hw c' (by simp [hc']))
      (InGradedFamily.of_xSubC_smul h (smul_mem_regularTensor (algebraMap_mem_regularSubalgebra c q') (hw c (by simp))) ?_) ?_
    · rwa [smul_smul, ← algebraMap_X_sub_C, ← map_mul]
    · rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn; omega

private theorem InGradedFamily.inGraded_of_xSubC_pow_mul (h : a.IsSaturated2) {c : K} {w} (hw : w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K M.W))
    (q : K[X]) (k : ℕ) (h' : InGradedFamily a (polyToRatFunc ((X - C c) ^ k * q) • w)) : InGradedFamily a (polyToRatFunc q • w) := by
  induction k with
  | zero => simpa using h'
  | succ k ih =>
    refine ih (InGradedFamily.of_xSubC_smul h (smul_mem_regularTensor (algebraMap_mem_regularSubalgebra c _) hw) ?_)
    rwa [smul_smul, ← algebraMap_X_sub_C, ← map_mul, ← mul_assoc, ← pow_succ']

def clear (h : a.IsShiftStable) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ InGradedFamily a (polyToRatFunc q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by simp [polyTensor_apply]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.poly_smul_add h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.poly_smul_add h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denom_mul_eq_num r]
    congr 1; ring

theorem exists_polynomial_of_regular_at_finite [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ regularTensorSubmodule (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = copyIndex K e y := by
  have hc : ∀ u, u ∈ clear (SaturatedFamily.const (⊤ : M.Sub Unit)).sat.mul := fun u => by
    induction u with
    | tmul r x =>
      have h1 : (1 : RatFunc K) ⊗ₜ x ∈ clear (SaturatedFamily.const (⊤ : M.Sub Unit)).sat.mul :=
        ⟨1, one_ne_zero, 1, fun _ => x, by rw [SaturatedFamily.const_top_apply]; exact Submodule.mem_top, by simp [polyTensor_apply]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r h1
    | add u v hu hWitness => exact add_mem hu hWitness
  obtain ⟨q, hq, hI⟩ := hc w
  exact (InGradedFamily.of_scalar (SaturatedFamily.const (⊤ : M.Sub Unit)).sat hq (fun c _ => hw c) hI).imp fun e ⟨y, _, he⟩ => ⟨y, he⟩

def toSubmodule2 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_to_submodule_iff_const_mem {A : M.Sub Unit} {x : M.W} : x ∈ toSubmodule2 A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem toSubmodule_mono {A B : M.Sub Unit} (h : A ≤ B) : toSubmodule2 A ≤ toSubmodule2 B := fun _ hx => (show A.1 ≤ B.1 from h) hx
theorem le_of_to_submodule_le {A B : M.Sub Unit} (h : ∀ x ∈ toSubmodule2 A, x ∈ toSubmodule2 B) : A ≤ B :=
  show A.1 ≤ B.1 from fun y hy => mem_to_submodule_iff_const_mem.1 (h (y ()) (mem_to_submodule_iff_const_mem.2 hy))

theorem eval_mem_generic_fiber [IsAlgClosed K] (𝔟 : SaturatedFamily M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : SpecializesTo s w x) :
    x ∈ toSubmodule2 (𝔟.eval2 (s, 1)) := by
  obtain ⟨q, hq, hI⟩ := hw
  obtain ⟨q₀, hq₀, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  have hs : q₀.eval s ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  obtain ⟨e, y, hy, he⟩ := InGradedFamily.inGraded_of_xSubC_pow_mul 𝔟.sat (mem_regularTensor_of_specializesTo hx) q₀ _ (hq₀ ▸ hI)
  have hWitness := (he ▸ specializesTo_poly_smul q₀ hx).unique2 (specializesTo_polyTensor_evalRow s e y)
  refine toSubmodule_mono (le_iSup (fun e => (𝔟.b e).map (evalRow (s, 1) e)) e)
    (mem_to_submodule_iff_const_mem.2 ⟨(q₀.eval s)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩)
  funext u; cases u
  rw [map_smul, Pi.smul_apply, ← hWitness, smul_smul, inv_mul_cancel₀ hs, one_smul]

end AuxiliaryTheory.PrimeCoordinates.FiberBounds
