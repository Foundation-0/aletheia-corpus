/- Reading edition
Relates higher-level theta values to roots of unity times level theta constants, deduces
algebraicity and valuation integrality, and combines orbit and Galois inputs into the
final theta statement.
-/

import P.Siegel.R.RamificationHeightStatements
import P.Siegel.V.ValuationBoundsForThetaSchemes
import P.Siegel.T.ThetaCharacteristicCongruences
import P.Siegel.L.LieAlgebraTransportUnderCongruences

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusInputs
open Matrix Complex Siegel2.CongruenceAndGaloisLifting
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Siegel2.uniformHeightOrSubspace Siegel2.ValuationGaloisDescent

theorem orbit_transitivity_of_common_extension (l1 : coefficientNorm2) (localUniformization3 : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (hBlock5 : BlockLieProducts) (c0 : ArithmeticComputability) (g2 : ThetaAndLieBounds.HodgeDecomposition) (hComp10 : ThetaAndLieBounds.ValuationFieldModels)
    (hDoubleG : ThetaAndLieBounds.PeriodMatrixStructure) : orbitTransitivityUpToScale :=
  fun _ _ _ _ _ _ _ mk h4 a p _ hLocal _ _ h => isNearInteger_map_of_isNearInteger l1 localUniformization3 overflow_le_bucket_capacity energyBounds hBlock5 c0 g2 hComp10 hDoubleG mk h4 a p hLocal h

theorem act_mul6 (y z : TensorMatrix g ℤ) (A : MatrixFamily g ℤ) : map_mem2 (y * z) A = map_mem2 y (map_mem2 z A) := by
  ext i j
  exact congrFun (mulVec_mulVec (fun q : SymplecticIndex g × SymplecticIndex g => A q.1 q.2) y z).symm (i, j)
theorem conjAction_apply2 (γ : SubFamily g) (A : MatrixFamily g ℤ) : map_mem2 (adjointKron γ) A = γ.1 * A * (γ⁻¹).1 := by
  ext i j
  simp only [map_mem2, adjointKron, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem act_single_apply (y : TensorMatrix g ℤ) (a b : SymplecticIndex g × SymplecticIndex g) : map_mem2 y (single b.1 b.2 1) a.1 a.2 = y a b := by
  simp only [map_mem2, of_apply]
  rw [Finset.sum_eq_single b (fun q _ h => ?_) (by simp)]
  · simp
  · rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]
theorem dvd_sub_of_tensor_map_congr {l : ℕ} {y z : TensorMatrix g ℤ} (h : ∀ A, CongruentMod l (map_mem2 y A) (map_mem2 z A)) : placeDividesInt l (y - z) := fun a b => by
  have := h (single b.1 b.2 1) a.1 a.2
  rwa [Matrix.sub_apply, act_single_apply, act_single_apply] at this

theorem valuation_natCast_eq_one_of_dvd (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) :
    O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact le_antisymm (valuation_natCast_le_one18 _ a) (h.ge.trans (mul_le_of_le_one_right' (valuation_natCast_le_one18 _ c)))
theorem theta_scheme_and_arithmetic (sys : AdaptedProfileScheme) {M l : ℕ} (relativeMass : 0 < l) {c₀ : LayeredIndex g M} {τ : CoordinateFamily g} (h : τ ∈ siegelProof g)
    (n0 : thetaConstantAtLevel M τ c₀ ≠ 0) : Scheme2 (2 * l) (intToComplex (2 * l)) (modular_uniform_below_budget l c₀ τ) ∧ arithmeticSubgroup (2 * l) (modular_uniform_below_budget l c₀ τ) := by
  obtain ⟨S, H⟩ := sys g (2 * l) (by omega) τ h
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at S H
  refine ⟨?_, fun a => (H a).imp fun m hm => div_ne_zero hm n0⟩
  convert scheme_const_mul S (thetaConstantAtLevel M τ c₀)⁻¹ using 2
  rw [modular_uniform_below_budget, div_eq_inv_mul]
theorem isRootFamily_two_mul {l : ℕ} (relativeMass : 0 < l) : HasExactLevel l (intToComplex (2 * l)) := fun n h => by
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast relativeMass.ne'
  refine ((isPrimitiveRoot_ex_inv relativeMass).zpow_eq_one_iff_dvd n).1 (Eq.trans ?_ h)
  rw [intToComplex, ex, ex, ← exp_int_mul]
  congr 1; push_cast; field_simp; ring
theorem scaled_eq_of_four_mul_eq {M l : ℕ} (M0 : 0 < M) (relativeMass : 0 < l) (c₀ c : LayeredIndex g M) (τ : CoordinateFamily g) {e : AuxVar2 g}
    (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * e i) : modular_uniform_below_budget l c₀ τ ((l : ℤ) • e) = valueRatio M c₀ τ c := by
  rw [modular_uniform_below_budget, valueRatio, shifted_eq_eval_div, theta_slot_eq_eval_div M τ c]
  congr 2
  funext i
  have : (4 : ℚ) * ((c i : ℕ) : ℤ) = M * e i := by exact_mod_cast h i
  rw [div_eq_div_iff (by positivity) (by positivity), Pi.smul_apply, smul_eq_mul]
  push_cast at this ⊢
  linear_combination -l * this
theorem theta_level_scaled_eq_root_mul {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (relativeMass : 0 < l) {c₀ : LayeredIndex g M} {τ : CoordinateFamily g}
    (S : Scheme2 (2 * l) (intToComplex (2 * l)) (modular_uniform_below_budget l c₀ τ)) (e : AuxVar2 g) :
    ∃ n c, modular_uniform_below_budget l c₀ τ ((l : ℤ) • e) = intToComplex (2 * l) n * valueRatio M c₀ τ c := by
  obtain ⟨q, rfl⟩ := d
  have lt : ∀ i, (e i % 4).toNat * q < 4 * q := fun i => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := S.remaining_condition ((l : ℤ) • fun i => e i % 4) fun i => e i / 4
  rw [scaled_eq_of_four_mul_eq M0 relativeMass c₀ (fun i => ⟨_, lt i⟩) τ fun i => by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring] at this
  refine ⟨_, _, Eq.trans (congrArg _ (funext fun i => ?_)) this⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(l : ℤ) * Int.emod_add_mul_ediv (e i) 4
theorem theta_values_integral_at_valuation {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (relativeMass : 0 < l) {c₀ : LayeredIndex g M} {τ : CoordinateFamily g}
    (S : Scheme2 (2 * l) (intToComplex (2 * l)) (modular_uniform_below_budget l c₀ τ)) (O : ValuationSubring ℂ) (h : ∀ c, valueRatio M c₀ τ c ∈ O)
    {T : Finset (LayeredIndex g M)} (q : IsCharacteristicCover T) {χ : ℂ} (hχ : χ ∈ O) (e : χ * ∏ c ∈ T, valueRatio M c₀ τ c = 1) :
    Good O.valuation l (modular_uniform_below_budget l c₀ τ) := fun a => by
  classical
  constructor
  · obtain ⟨n, c, e⟩ := theta_level_scaled_eq_root_mul M0 d relativeMass S a
    rw [e, map_mul, valuation_char_eq_one _ S (by omega), one_mul]
    exact (O.valuation_le_one_iff _).2 (h c)
  · obtain ⟨c, hc, k⟩ := q.2 a
    choose m hm using k
    refine ⟨m, ?_⟩
    rw [show (l : ℤ) • a + (2 * l : ℤ) • m = (l : ℤ) • (a + (2 : ℤ) • m) by module,
      scaled_eq_of_four_mul_eq M0 relativeMass c₀ c τ fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hm i]
    rw [← Finset.mul_prod_erase T _ hc, mul_left_comm] at e
    have := congrArg O.valuation e
    rw [map_mul, map_one] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (h c)) (this.ge.trans (mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (mul_mem hχ (prod_mem fun c _ => h c)))))
theorem algebraic_theta_values {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (relativeMass : 0 < l) {c₀ : LayeredIndex g M} {τ : CoordinateFamily g}
    (S : Scheme2 (2 * l) (intToComplex (2 * l)) (modular_uniform_below_budget l c₀ τ)) (h : ∀ c, IsAlgebraic ℚ (valueRatio M c₀ τ c)) (a : AuxVar2 g) :
    IsAlgebraic ℚ (modular_uniform_below_budget l c₀ τ a) := by
  have one_le_I_two : IsIntegral (integralClosure ℚ ℂ) (2 ^ g * modular_uniform_below_budget l c₀ τ a) :=
    isIntegral_two_pow_mul S (by omega) (integralClosure ℚ ℂ).toSubring (fun m => by
      obtain ⟨n, c, e⟩ := theta_level_scaled_eq_root_mul M0 d relativeMass S ((2 : ℤ) • m)
      rw [show (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m by module, e]
      refine IsIntegral.mul (IsIntegral.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (h c).isIntegral
      · have := Int.natAbs_pos.2 (show (2 * l : ℤ) ≠ 0 by omega); positivity
      · rw [char_pow_eq_one S]; exact isIntegral_one) a
  have := (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 ^ g)⁻¹)).mul (isIntegral_trans (R := ℚ) _ one_le_I_two)
  rw [map_inv₀, map_pow, map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at this
  exact this.isAlgebraic
theorem aut_fixes_root_of_unity_of_unit {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1)
    {z : ℂ} (e : z ^ n = 1) : σ z = z := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have pairSupportIndicator := valuation_eq_one_of_root_of_unity O.valuation n0 e
  have z0 : z ≠ 0 := by rintro rfl; simp at pairSupportIndicator
  have := h z (IsIntegral.of_pow (R := ℚ) (Nat.pos_of_ne_zero n0) (e ▸ isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 pairSupportIndicator.le)
  refine (div_eq_one_iff_eq z0).1 (root_of_unity_eq_one_of_valuation_sub_lt O.valuation hn (by rw [div_pow, ← map_pow, e, map_one, div_one]) ?_)
  rwa [div_sub_one z0, map_div₀, pairSupportIndicator, div_one]

theorem theta_galois_conclusion (theta_values_galois_transform : GaloisConjugationStatement) (isActiveSlot : orbitTransitivityUpToScale) (c0 : ArithmeticComputability) (h4 : GaloisCompositionAndLevelFourAction) (sys : AdaptedProfileScheme) : InertiaRelationAtAlgebraicPoint := by
  rintro g M m lv I c₀ ⟨T, c₁⟩ τ τ' S X 𝔥 N₀ v l ⟨hτ, hτ', n0, hOneLeN, hTauBound, hPartialSum⟩ ⟨q, e1, e2, -⟩ alg a p lp lo
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have relativeMass := lp.pos
  obtain ⟨S1, H1⟩ := theta_scheme_and_arithmetic sys relativeMass hτ n0
  obtain ⟨hFirstPart, H2⟩ := theta_scheme_and_arithmetic sys relativeMass hτ' hOneLeN
  simp only [fun c => (hPartialSum c).1] at e1
  simp only [fun c => (hPartialSum c).2] at e2
  have key : ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → IsInertiaOnAlgebraic O σ →
      (∀ c, σ (S (I.u c)) = S (I.u' c)) → ∀ γ : SubFamily g, BoundedEntries 32 γ.1 → IsTranslationBound (S I.ζ) (modular_uniform_below_budget l c₀ τ) (modular_uniform_below_budget l c₀ τ') O γ.1 →
      ∃ u, GaloisCompatibleData σ τ τ' u ∧ CongruentMod 4 (u 4) 1 ∧ (gatherAt l (u l) = gatherAt l γ.1 ∨ gatherAt l (u l) = -gatherAt l γ.1) := by
    rintro O σ v1 hO uniform_period_consequence2 hσ γ pm ⟨k', rel⟩
    rw [← Nat.cast_mul] at v1
    have hValOne := valuation_natCast_eq_one_of_dvd O (Dvd.intro l rfl) v1
    have v2 : O.valuation 2 = 1 := valuation_natCast_eq_one_of_dvd O (a := 2) (Dvd.dvd.trans (by norm_num) d) hValOne
    have hPosEightM : 0 < 8 * M ^ 2 := by positivity
    have hExpPowEqOne : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (isPrimitiveRoot_ex_inv hPosEightM).pow_eq_one
    have pairSupportIndicator := valuation_eq_one_of_root_of_unity O.valuation hPosEightM.ne' hExpPowEqOne
    obtain ⟨u, mk, hUnitProp, k, hk⟩ := theta_values_galois_transform g M lv σ c₀ τ hτ τ' hτ' n0 (aut_fixes_root_of_unity_of_unit uniform_period_consequence2 (by
      rw [show ((8 * M ^ 2 : ℕ) : ℂ) = 2 ^ 3 * M ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, hValOne]
      simp) hExpPowEqOne) fun c => by rw [← (hPartialSum c).1, ← (hPartialSum c).2, hσ]
    have hUThirtyTwoCongrOne : CongruentMod 32 (u 32) 1 := by
      have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
      exact matrix_congr_trans (mk.action_entry_compatible _ _ (by omega) this) (CongruenceAndGaloisLifting.matrix_congr_of_dvd this hUnitProp)
    have hPosL : 0 < 32 * l ^ 2 := by positivity
    have hEstimate := theta_values_integral_at_valuation M0 d relativeMass S1 O (fun c => (hPartialSum c).1 ▸ hO _) q (hO _) e1
    have G2 := theta_values_integral_at_valuation M0 d relativeMass hFirstPart O (fun c => (hPartialSum c).2 ▸ hO _) q (hO _) e2
    have fr := linear_combination_not_torsion O.valuation l lo hFirstPart H2 v2 (valuation_natCast_eq_one_of_dvd O (Dvd.intro_left M rfl) v1) (isRootFamily_two_mul relativeMass) G2
      (.inl (matrix_congr_trans (matrix_congr_symm (mk.action_entry_compatible _ _ hPosL (Dvd.intro _ rfl))) hUThirtyTwoCongrOne)) pm
      (κ := ex (1 / (8 * M ^ 2)) ^ k' / ex (1 / (8 * M ^ 2)) ^ k) (by simp only [map_div₀, map_pow, pairSupportIndicator]; simp)
      fun x => by
        have h1 := uniform_period_consequence2 _ (algebraic_theta_values M0 d relativeMass S1 (fun c => (hPartialSum c).1 ▸ alg _) x)
          ((O.valuation_le_one_iff _).1 (valuation_le_one_and_exists_unit _ S1 H1 (by omega) v2 hEstimate x).1)
        have h2 := O.valuation.map_add_lt h1 (rel x)
        rw [hk l _ hPosL dvd_rfl, hTauBound, sub_add_sub_cancel] at h2
        have z0 := pow_ne_zero k (ex_ne_zero (1 / (8 * M ^ 2)))
        rwa [← mul_div_cancel₀ (ex (1 / (8 * M ^ 2)) ^ k') z0, mul_assoc, ← mul_sub, map_mul, map_pow, pairSupportIndicator,
          one_pow, one_mul] at h2
    have co := CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 (mk.action_entry_compatible l _ hPosL ⟨32 * l, by ring⟩)
    exact ⟨u, mk, matrix_congr_trans (mk.action_entry_compatible 4 32 (by norm_num) (by norm_num)) (CongruenceAndGaloisLifting.matrix_congr_of_dvd (by norm_num) hUThirtyTwoCongrOne),
      fr.imp (fun h => co.trans (CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 h)) fun h => co.trans ((CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 h).trans (map_neg _ _))⟩
  by_cases ex : ∃ σ₀ u₀, ∃ γ₀ : SubFamily g, GaloisCompatibleData σ₀ τ τ' u₀ ∧ CongruentMod 4 (u₀ 4) 1 ∧
      (gatherAt l (u₀ l) = gatherAt l γ₀.1 ∨ gatherAt l (u₀ l) = -gatherAt l γ₀.1)
  swap
  · exact ⟨0, fun O σ a b c d γ e f => let ⟨u, h⟩ := key O σ a b c d γ e f; (ex ⟨σ, u, γ, h⟩).elim⟩
  obtain ⟨σ₀, u₀, γ₀, mk₀, f₀, s₀⟩ := ex
  refine ⟨adjointKron γ₀ * v * adjointKron γ₀⁻¹, fun O σ v1 hO uniform_period_consequence2 hσ γ pm rel => dvd_sub_of_tensor_map_congr fun A => ?_⟩
  obtain ⟨u, mk, f, s⟩ := key O σ v1 hO uniform_period_consequence2 hσ γ pm rel
  obtain ⟨u', mk', hu'⟩ := (c0 g σ₀ τ τ' u₀ mk₀).1
  have i0 := CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 (hu' l relativeMass).1
  have one_le_I_two := congrArg (gatherAt l) (symplectic_val_mul_inv γ₀)
  have hGatherFirst := congrArg (gatherAt l) (symplectic_val_mul_inv γ)
  have hGatherSecond := congrArg (gatherAt l) (symplectic_inv_mul_val γ)
  rw [map_mul, map_one] at i0 one_le_I_two hGatherFirst hGatherSecond
  have s' : gatherAt l (u' l) = gatherAt l (γ₀⁻¹).1 ∨ gatherAt l (u' l) = -gatherAt l (γ₀⁻¹).1 :=
    s₀.imp (fun h => left_inv_eq_right_inv (h ▸ i0) one_le_I_two) fun h =>
      left_inv_eq_right_inv (h ▸ i0) (by rw [neg_mul_neg, one_le_I_two])
  have hRelIff : ∀ Y Z : MatrixFamily g ℤ, CongruentMod l (u' l * u l * Y) (Z * (u' l * u l)) ↔
      gatherAt l (γ₀⁻¹).1 * gatherAt l γ.1 * gatherAt l Y = gatherAt l Z * (gatherAt l (γ₀⁻¹).1 * gatherAt l γ.1) := fun Y Z => by
    rw [CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul]
    rcases s with s | s <;> rcases s' with s' | s' <;>
      simp only [map_mul, s, s', mul_neg, neg_mul, neg_neg, neg_inj]
  have := (hRelIff _ _).1 (isActiveSlot g _ τ _ 𝔥 N₀ v ((h4 g).1 _ _ _ _ _ _ _ mk mk')
    (.inl (matrix_congr_trans (congrMod_mul (matrix_congr_refl _ _) (matrix_congr_trans f (matrix_congr_symm f₀))) (hu' 4 (by norm_num)).1)) a p l relativeMass A
    ((γ₀⁻¹).1 * (γ.1 * A * (γ⁻¹).1) * γ₀.1) ((hRelIff _ _).2 (by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (gatherAt l γ₀.1), one_le_I_two, one_mul, hGatherSecond, mul_one])))
  simp only [act_mul6, conjAction_apply2, inv_inv]
  rw [CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul, map_mul, map_mul, map_mul, map_mul, ← one_mul (gatherAt l γ.1), ← one_le_I_two, mul_assoc (gatherAt l γ₀.1),
    mul_assoc (gatherAt l γ₀.1), this]
  simp only [mul_assoc, hGatherFirst, mul_one]

end Siegel2.FrobeniusInputs
