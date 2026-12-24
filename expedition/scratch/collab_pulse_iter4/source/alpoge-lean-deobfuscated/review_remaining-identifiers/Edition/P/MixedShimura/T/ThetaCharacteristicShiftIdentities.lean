/- Reading edition
Proves additivity and congruence invariance of rational characteristic shifts, Galois
compatibility of phase factors, and that roots of unity have trivial valuation, giving
height comparisons.
-/

import P.MixedShimura.T.ThetaArithmeticStatementInterfaces
import P.AdditionalResults.T.TranslationOperatorRules
import P.AdditionalResults.G.GaloisCompatibilityLevelDescent
import P.AdditionalResults.G.GaloisEnclosuresWithComplexExtensions
import P.AdditionalResults.T.ThetaPeriodicityAndLevelReduction
import P.AdditionalResults.C.CosetCoveringAndTwoTorsion
import P.AdditionalResults.T.ThetaTorsionValueReduction

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField MixedShimura2.Special2
open ThetaMatrixArithmetic (logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar ArithmeticCompatibleForms Std riemannQuarticRelation cellsFromWires IsRat queryKey realMatrix IntLatticeEnd Small2 reduce2)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem norm_expTwoPiI2 (t : ℝ) : ‖ThetaMatrixArithmetic.hIdem4 t‖ = 1 := by simp [ThetaMatrixArithmetic.hIdem4, norm_exp]
theorem expTwoPiI_ne_zero (t : ℝ) : ThetaMatrixArithmetic.hIdem4 t ≠ 0 := exp_ne_zero _
theorem expTwoPiI_zero : ThetaMatrixArithmetic.hIdem4 0 = 1 := by simp [ThetaMatrixArithmetic.hIdem4]
theorem shift_shift (y z : ι → ℝ) (f : (ι → ℝ) → ℂ) : twistedTranslate E y (twistedTranslate E z f) = ThetaMatrixArithmetic.hIdem4 (logDeriv2 E z y / 2) • twistedTranslate E (y + z) f :=
  (ThetaMatrixArithmetic.translation_rules_hold ι E 0).1 y z f
omit [Fintype ι] [DecidableEq ι] in
theorem scaledChar_add (N : ℕ) (x y : ι → ℤ) : survives N (x + y) = survives N x + survives N y := funext fun i => by simp [survives, add_div]
omit [Fintype ι] [DecidableEq ι] in
theorem survives_mul_nsmul {N : ℕ} (h : 0 < N) (M : ℕ) (x : ι → ℤ) : survives (N * M) (N • x) = survives M x := funext fun i => by
  simp [survives, mul_div_mul_left _ _ (show (N : ℝ) ≠ 0 by positivity)]
omit [Fintype ι] [DecidableEq ι] in
theorem survives_one2 (x : ι → ℤ) : survives 1 x = augmentedCoords x := funext fun i => by simp [survives, augmentedCoords]
omit [Fintype ι] [DecidableEq ι] in
theorem scaledChar_smul_self {N : ℕ} (h : 0 < N) (x : ι → ℤ) : survives N (N • x) = augmentedCoords x := by rw [← survives_one2, ← survives_mul_nsmul h 1, mul_one]
omit [DecidableEq ι] in
theorem galois_expPhase_compat {N : ℕ} {σ : ℂ → ℂ} {u w c} (H : ThetaLineGaloisCompatibility E θ N σ u w c) (a b : ι → ℤ) :
    σ (ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N a) (survives N b) / 2)) = ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N (u *ᵥ a)) (survives N (u *ᵥ b)) / 2) := by
  simpa only [MixedShimura2.hIdem4, ThetaMatrixArithmetic.hIdem4, ofReal_div, ofReal_ofNat] using H.2 a b
omit [DecidableEq ι] in
theorem shift_smul2 (y : ι → ℝ) (s : ℂ) : twistedTranslate E y (s • θ) = s • twistedTranslate E y θ := funext fun p => mul_left_comm _ _ _
omit [DecidableEq ι] in
theorem pairing_ex_pow (E : Matrix ι ι ℤ) (N : ℕ) (a b : ι → ℤ) :
    ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N a) (survives N b) / 2) = exp (2 * Real.pi * I / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : logDeriv2 E (survives N a) (survives N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [logDeriv2, survives, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← exp_int_mul, this, ThetaMatrixArithmetic.hIdem4]
  congr 1
  push_cast
  ring

omit [DecidableEq ι] in
theorem expPhase_congr_mod {N : ℕ} (h : 0 < N) {a a' b b' : ι → ℤ} (ha : reduce2 N a = reduce2 N a') (hb : reduce2 N b = reduce2 N b') :
    ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N a) (survives N b) / 2) = ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N a') (survives N b') / 2) := by
  have z := isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
  rw [pairing_ex_pow, pairing_ex_pow, ← div_eq_one_iff_eq (zpow_ne_zero _ (exp_ne_zero _)), ← zpow_sub₀ (exp_ne_zero _),
    z.zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have e : ∀ a : ι → ℤ, ∀ i, (a i : ZMod (2 * N ^ 2)) = reduce2 N a i := fun _ _ => rfl
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, e, ha, hb]

theorem shift_periodic_up_to_root_of_unity (T : thetaChar E J θ) {N : ℕ} (h : 0 < N) (a l : ι → ℤ) :
    ∃ z : ℂ, z ^ (2 * N) = 1 ∧ twistedTranslate E (survives N a) θ = z • twistedTranslate E (survives N (a + N • l)) θ := by
  have p := ThetaMatrixArithmetic.D.expTwoPiI_pairing_pow_eq_one E one_pos h l a
  have e := shift_shift (E := E) (survives N a) (augmentedCoords l) θ
  rw [scaledChar_add, scaledChar_smul_self h]
  rw [one_mul, survives_one2] at p
  obtain t | t := T.remaining_condition l <;> rw [t] at e
  · exact ⟨_, p, e⟩
  · exact ⟨_, ((even_two_mul N).neg_pow _).trans p, by rw [neg_smul, ← e, ← neg_one_smul ℂ θ, shift_smul2]; simp⟩

theorem exists_root_unity_theta_rep (T : thetaChar E J θ) {N : ℕ} (h : 0 < N) (a : ι → ℤ) :
    ∃ (z : ℂ) (c : ι → Fin N), z ^ (2 * N) = 1 ∧ ∀ p, twistedTranslate E (survives N a) θ p = z * valClosure E θ N p c := by
  have : ∀ i, ∃ (c : Fin N) (m : ℤ), a i + N * m = (c : ℕ) := fun i => by
    have := Int.emod_nonneg (a i) (show (N : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (a i) (show (0 : ℤ) < N by omega)
    exact ⟨⟨(a i % N).toNat, by omega⟩, -(a i / N), by rw [Int.toNat_of_nonneg (by omega), Int.emod_def]; ring⟩
  choose c m hc using this
  obtain ⟨z, hOneLeZ2, e⟩ := shift_periodic_up_to_root_of_unity T h a m
  exact ⟨z, c, hOneLeZ2, fun p => by rw [e, valClosure, ← funext hc]; rfl⟩

theorem shift_congr_mod (T : thetaChar E J θ) {N : ℕ} (h : 0 < N) {a a' : ι → ℤ} (ha : reduce2 N a = reduce2 N a') :
    twistedTranslate E (survives N a) θ = twistedTranslate E (survives N a') θ := by
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun ha i)
  have e0 : twistedTranslate E (augmentedCoords (N • m)) (twistedTranslate E (augmentedCoords (N • m)) θ) = θ := by
    obtain t | t := T.remaining_condition (N • m) <;> rw [t]
    exacts [t, by rw [← neg_one_smul ℂ θ, shift_smul2, t]; simp]
  have e1 : augmentedCoords (N • m) = survives N (N • N • m) := by rw [← survives_one2, ← survives_mul_nsmul h, mul_one]
  have r : ∀ b, ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N (N • N • m + N • N • m)) (survives N b) / 2) = 1 := fun b => by
    rw [expPhase_congr_mod h (a' := 0) (funext fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨-m i, by simp; ring⟩) rfl,
      pairing_ex_pow, zero_dotProduct, zpow_zero]
  have s : logDeriv2 E (augmentedCoords (N • m)) (augmentedCoords (N • m)) = 0 := by
    have : (E.map (Int.cast : ℤ → ℝ))ᵀ = -E.map Int.cast := by rw [← transpose_map, T.right_base_of_compatible_forms.fiberPerm, Matrix.map_neg _ Int.cast_neg]
    rw [← add_self_eq_zero]
    nth_rw 1 [logDeriv2, dotProduct_mulVec, ← mulVec_transpose, this, neg_mulVec, dotProduct_comm, dotProduct_neg]
    exact neg_add_cancel _
  rw [shift_shift, s, zero_div, expTwoPiI_zero, one_smul, e1, ← scaledChar_add] at e0
  conv_lhs => rw [← e0, shift_shift, r, one_smul, ← scaledChar_add]
  congr 2
  ext i
  have := hm i
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  push_cast at this
  linear_combination -this

theorem valuation_root_of_unity_eq_one2 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {z : ℂ} {n : ℕ} (h : n ≠ 0)
    (hz : z ^ n = 1) : ν z = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le h).1 ((map_pow _ _ _).symm.trans ((congrArg _ hz).trans (map_one _)))

theorem le_zero_of_root_unity_multiples {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {y : κ' → ℂ}
    (h : ∀ i, ∃ (z : ℂ) (n : ℕ) (j : κ'), n ≠ 0 ∧ z ^ n = 1 ∧ x i = z * y j) : Le 0 x y := fun Γ _ ν t _ => by
  rw [pow_zero, one_mul]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨z, n, j, n0, hOneLeZ2, e⟩ := h i
  rw [e, map_mul, valuation_root_of_unity_eq_one2 ν n0 hOneLeZ2, one_mul]
  exact Finset.le_sup (f := fun i => ν (y i)) (Finset.mem_univ j)

theorem ne_zero_and_algebraic_multiple {κ : Type} [Fintype κ] {x : κ → ℂ} (h : HasBoundedAnnihilatingPolynomial x) : x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ flagWeightsSatisfy (s • x) := by
  obtain ⟨t, K, _, y, s, s0, hYNeZero, e, -⟩ := h
  refine ⟨fun h => hYNeZero (funext fun i => Subtype.ext ((mul_eq_zero.1 ((e i).symm.trans (congrFun h i))).resolve_left s0)),
    s⁻¹, inv_ne_zero s0, fun i => ?_⟩
  rw [Pi.smul_apply, e, smul_eq_mul, inv_mul_cancel_left₀ s0]
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (y i))

theorem exists_galois_subgroup_index (k K : ComplexSubfield) [NumberField k] [NumberField K] [IsGalois ℚ K] (le : k ≤ K) {A : Type} [Group A] [Finite A]
    (S : Submonoid ((K ≃ₐ[ℚ] K) × A)) (h : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, x.1 ∈ k → σ x = x) → ∃ a, (σ, a) ∈ S) :
    ∃ G : Subgroup ((K ≃ₐ[ℚ] K) × A), (∀ γ ∈ G, γ ∈ S) ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp G.subtype).range := by
  refine ⟨⟨S, fun {x} hx => Submonoid.powers_le.2 hx
    ((isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x)))⟩, fun _ h => h, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ (IntermediateField.restrict le) K,
    ← (IntermediateField.restrictAlgEquiv le).toLinearEquiv.finrank_eq, ← IsGalois.card_fixingSubgroup_eq_finrank]
  refine Nat.mul_le_mul_left _ (Subgroup.card_le_of_le fun σ hσ => ?_)
  obtain ⟨a, ha⟩ := h σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict le x).2 hx⟩
  exact ⟨⟨_, ha⟩, rfl⟩

end MixedShimura2.MixedArithmeticBounds
