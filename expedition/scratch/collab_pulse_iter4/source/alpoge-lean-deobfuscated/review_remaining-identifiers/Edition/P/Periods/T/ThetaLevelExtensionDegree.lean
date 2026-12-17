/- Reading edition
Uses fourth-power relations among normalized theta values to construct number field
extensions of bounded degree supporting theta data at higher levels.
-/

import P.Periods.E.ExplicitThetaFrameHeightParameters
import P.Periods.A.AlgebraicityFromThetaFourthPowers
import P.Periods.Q.QuadraticThetaJetsAndFrameDeterminants

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 Module

variable {g M : ℕ}

open Submodule in
private theorem adjoin_degree_le_prod_of_pow_mem {K ι : Type} [Field K] [Algebra K ℂ] [Fintype ι] {y : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ i, 2 ≤ n i) (h : ∀ i, y i ^ n i ∈ span K (insert 1 (Set.range y))) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range y)) ∧
      finrank K (IntermediateField.adjoin K (Set.range y)) ≤ ∏ i, n i := by
  classical
  let W := span K (Set.range fun e : ∀ i, Fin (n i) => ∏ i, y i ^ (e i : ℕ))
  have mono : ∀ d (e : ι → ℕ), ∑ i, e i < d → ∏ i, y i ^ e i ∈ W := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro e he
      by_cases! k : ∀ i, e i < n i
      · exact subset_span ⟨fun i => ⟨e i, k i⟩, rfl⟩
      obtain ⟨i, hi⟩ := k
      obtain ⟨e, rfl⟩ := exists_add_of_le (show Pi.single i (n i) ≤ e from fun j => by
        by_cases c : j = i <;> simp [c, hi])
      have single : ∀ j m, ∏ l, y l ^ (Pi.single j m + e : ι → ℕ) l = y j ^ m * ∏ l, y l ^ e l := fun j m => by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        simp [Pi.single_apply]
      have := hn i
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] at he
      rw [single]
      refine (span_le (p := W.comap (LinearMap.mulRight K _))).2 ?_ (h i)
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa using ih e (by omega)
      · have := ih (Pi.single j 1 + e) (by simp [Finset.sum_add_distrib]; omega)
        rwa [single, pow_one] at this
  have le : (Algebra.adjoin K (Set.range y)).toSubmodule ≤ W := by
    rw [Algebra.adjoin_eq_span, span_le]
    intro x hx
    obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hx
    exact mono _ e (Nat.lt_succ_self _)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have fin := Submodule.finiteDimensional_of_le le
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => (IsIntegral.of_mem_of_fg _
    (Module.Finite.iff_fg.1 fin) x (Algebra.subset_adjoin hx)).isAlgebraic] at le fin
  exact ⟨fin, (finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))⟩

private theorem theta_torsion_eq_phase_mul_value {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (M₀ : M ≠ 0)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (n : ℤ) (r : LayeredIndex (Fin g) M), thetaChar Ω (scaledShiftPoint M l) = ex (1 / M ^ 2) ^ n * thetaNullValue M Ω r := by
  have e : point2 (0 : LayeredIndex (Fin g) 1) = 0 := by ext <;> simp [point2]
  simpa [theta_const_eq_translate h, translateWitt, e, sym, PiIExponential.ex_zero] using theta_division_eq_phase_mul_value h M₀ (one_dvd M) l 0

private theorem level_root_eq_higher_root_pow {k : ℕ} (N₀ : M * k ≠ 0) :
    ex (1 / M ^ 2) = ex (1 / (M * k : ℕ) ^ 2) ^ ((k : ℤ) ^ 2) := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul N₀)
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul N₀)
  rw [← ex_int_mul]
  congr 1
  push_cast
  field_simp

private theorem phase_eq_ex_pow (b : LayeredIndex (Fin g) M) :
    thetaCharacteristicPhase b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) := by
  rw [← zpow_natCast, ← ex_int_mul, thetaCharacteristicPhase]
  congr 1
  simp only [hcLe2, point2, dotProduct]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

open PiIExponential in
private theorem exists_theta_fourth_power_expansion2 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) : ∃ c : LayeredIndex (Fin g) 2 → ℂ,
    (∀ x, Fintype.card (LayeredIndex (Fin g) 2) * thetaChar Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * trivialAbelianVariety 2 Ω x b) ∧
      ∀ b x, c b * trivialAbelianVariety 2 Ω x b = ∑ d : LayeredIndex (Fin g) 2, ex (-2 * sym (point2 b) (localShiftPoint (up d))) *
        (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * (ex (sym (localShiftPoint (up d)) x) * thetaChar Ω ((1 / 2 : ℝ) • (x + localShiftPoint (up d))) ^ 4)) := by
  have hScaledFourth : IsHolomorphicAtIdentity Ω 1 fun x => thetaChar Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using four_theta_product_holomorphic h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using projection_eq_smul_translate_theta (m := 2) h even_two hScaledFourth fun l => funext fun x => by
    rw [translateWitt, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, theta_lattice_shift h, ← ex_intCast,
      ← ex_add, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← ex_int_mul, ← ex_add,
      ex_eq_of_sub_even (t := 0) (2 * (l.1 ⬝ᵥ l.2)), ex_zero, one_mul]
    rw [sym_smul_left, sym_smul_right]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b x => ?_⟩
  · exact (congrFun (sum_projections_eq_card_smul (m := 2) (F := fun x => thetaChar Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => theta_const_eq_translate h x b ▸ congrFun (hc b) x))
  · rw [theta_const_eq_translate h]
    refine (congrFun (hc b) x).symm.trans ?_
    simp only [P, S, translateWitt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul]

theorem normalized_theta_pow_four_mem_span {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) {κ : ℂ} (hKappaNe6 : κ ≠ 0) {K : Subfield ℂ}
    (four : ∀ d : LayeredIndex (Fin g) 4, thetaChar Ω (point2 d) / κ ∈ K) (M₀ : M ≠ 0) (hM : 4 ∣ M) (root : ex (1 / M ^ 2) ∈ K)
    (r : LayeredIndex (Fin g) M) : (thetaNullValue M Ω r / κ) ^ 4 ∈ Submodule.span K (Set.range fun r => thetaNullValue M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := exists_theta_fourth_power_expansion2 h
  have card : (Fintype.card (LayeredIndex (Fin g) 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have small : ex (1 / (4 : ℕ) ^ 2) ∈ K := by
    obtain ⟨j, rfl⟩ := hM
    exact level_root_eq_higher_root_pow M₀ ▸ zpow_mem root _
  have phase : ∀ (n : ℤ) l l', ex (n * sym (scaledShiftPoint 4 l) (scaledShiftPoint (ν := Fin g) 4 l')) ∈ K := fun n l l' => by
    convert zpow_mem small (n * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) using 1
    rw [← ex_int_mul, scaledShiftPoint, scaledShiftPoint, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, PiIExponential.sym_latticePoint]
    congr 1
    push_cast
    ring
  have hFourTorsion : ∀ l, localShiftPoint l = scaledShiftPoint (ν := Fin g) 4 ((4 : ℤ) • l) := fun l => by
    rw [scaledShiftPoint, PiIExponential.latticePoint_zsmul, smul_smul]
    norm_num
  have hTwoTorsion : ∀ l, scaledShiftPoint 2 l = scaledShiftPoint (ν := Fin g) 4 ((2 : ℤ) • l) := fun l => by
    rw [scaledShiftPoint, scaledShiftPoint, PiIExponential.latticePoint_zsmul, smul_smul]
    norm_num
  have coeff : ∀ b, c b / κ ^ 3 ∈ K := fun b => by
    obtain ⟨b', hb⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h even_two two_ne_zero 0)
    rw [theta_const_eq_translate h, translateWitt, zero_add] at hb
    have ne : trivialAbelianVariety 2 Ω (scaledShiftPoint 2 (PiIExponential.up b' - PiIExponential.up b)) b ≠ 0 := by
      have e : scaledShiftPoint 2 (PiIExponential.up b' - PiIExponential.up b) + point2 b = point2 b' := by
        rw [PiIExponential.torsionPoint_eq_inv_smul, PiIExponential.torsionPoint_eq_inv_smul, scaledShiftPoint, ← smul_add, ← PiIExponential.latticePoint_add, sub_add_cancel]
      rw [theta_const_eq_translate h, translateWitt, e]
      exact mul_ne_zero (PiIExponential.ex_ne_zero _) (right_ne_zero_of_mul hb)
    have e := hc' b (scaledShiftPoint 2 (PiIExponential.up b' - PiIExponential.up b))
    generalize PiIExponential.up b' - PiIExponential.up b = l at ne e
    have value : trivialAbelianVariety 2 Ω (scaledShiftPoint 2 l) b / κ ∈ K := by
      obtain ⟨n, r, e⟩ := theta_division_eq_phase_mul_value h four_ne_zero (by norm_num : 2 ∣ 4) ((2 : ℤ) • l) b
      rw [hTwoTorsion, e, mul_div_assoc]
      exact mul_mem (zpow_mem small n) (four r)
    have sum : c b * trivialAbelianVariety 2 Ω (scaledShiftPoint 2 l) b / κ ^ 4 ∈ K := by
      rw [e, Finset.sum_div]
      refine sum_mem fun d _ => ?_
      have e' : (1 / 2 : ℝ) • (scaledShiftPoint 2 l + localShiftPoint (PiIExponential.up d)) = scaledShiftPoint 4 (l + (2 : ℤ) • PiIExponential.up d) := by
        rw [scaledShiftPoint, scaledShiftPoint, PiIExponential.latticePoint_add, PiIExponential.latticePoint_zsmul]
        push_cast
        module
      obtain ⟨n, r, e''⟩ := theta_torsion_eq_phase_mul_value h four_ne_zero (l + (2 : ℤ) • PiIExponential.up d)
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← div_pow, e', e'', mul_div_assoc]
      refine mul_mem ?_ (mul_mem (PiIExponential.ex_intCast _ ▸ zpow_mem (neg_mem (one_mem _)) _) (mul_mem ?_
        (pow_mem (mul_mem (zpow_mem small n) (four r)) 4)))
      · have := phase (-2) ((2 : ℤ) • PiIExponential.up b) ((4 : ℤ) • PiIExponential.up d)
        rwa [← hFourTorsion, ← hTwoTorsion, scaledShiftPoint, ← PiIExponential.torsionPoint_eq_inv_smul, Int.cast_neg, Int.cast_ofNat] at this
      · simpa only [← hFourTorsion, ← hTwoTorsion, Int.cast_one, one_mul] using phase 1 ((4 : ℤ) • PiIExponential.up d) ((2 : ℤ) • l)
    convert div_mem sum value using 1
    field_simp
  have mem : ∀ b, trivialAbelianVariety 2 Ω (scaledShiftPoint M ((2 : ℤ) • PiIExponential.up r)) b / κ ∈
      Submodule.span K (Set.range fun r => thetaNullValue M Ω r / κ) := fun b => by
    obtain ⟨n, r, e⟩ := theta_division_eq_phase_mul_value h M₀ (dvd_trans (by norm_num : 2 ∣ 4) hM) ((2 : ℤ) • PiIExponential.up r) b
    rw [e, mul_div_assoc]
    exact Submodule.smul_mem _ (⟨_, zpow_mem root n⟩ : K) (Submodule.subset_span ⟨r, rfl⟩)
  rw [scaledShiftPoint, PiIExponential.latticePoint_zsmul, smul_comm, ← PiIExponential.torsionPoint_eq_inv_smul] at mem
  have e₁ := hc (((2 : ℤ) : ℝ) • point2 r)
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁
  have e : (thetaNullValue M Ω r / κ) ^ 4 = Fintype.card (LayeredIndex (Fin g) 2) * thetaChar Ω (point2 r) ^ 4 /
      (κ ^ 4 * Fintype.card (LayeredIndex (Fin g) 2)) := by
    rw [thetaNullValue]
    field_simp
  rw [e, e₁, Finset.sum_div]
  refine sum_mem fun b _ => ?_
  convert Submodule.smul_mem _ (⟨_, div_mem (coeff b) (natCast_mem K (Fintype.card (LayeredIndex (Fin g) 2)))⟩ : K)
    (mem b) using 1
  simp only [Subfield.smul_def, smul_eq_mul]
  field_simp

theorem exists_theta_level_extension (M₀ : M ≠ 0) (h₄ : 4 ∣ M) {k : ℕ} (hk : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (h : sourceSiegel Ω) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L)
    (hy : isScaledEmbedding i (thetaConstant M Ω) y) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : AlgebraicThetaPoint g (M * k) L'),
      z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ thetaLevelCountingBound g (M * k) := by
  obtain ⟨κ, hκ⟩ := hy
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have value : ∀ b : LayeredIndex (Fin g) M,
      ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * thetaNullValue M Ω b = κ * i (y b) := fun b =>
    phase_eq_ex_pow b ▸ (theta_constant_eq_phase_mul_char h.1 b).symm.trans (congrFun hκ b)
  have hKappaNe6 : κ ≠ 0 := by
    rintro rfl
    refine trivialAbelianVariety_ne_zero (Ω := Ω) h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
    have e : thetaChar Ω (point2 b) = 0 :=
      (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (pow_ne_zero _ (PiIExponential.ex_ne_zero _))
    rw [theta_const_eq_translate h, translateWitt, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Unit → ℂ := fun _ => ex (1 / (M * k : ℕ) ^ 2)
  obtain ⟨hAdjoinL, le₁⟩ := adjoin_degree_le_prod_of_pow_mem (K := L) (y := u) (n := fun _ => 2 * (M * k) ^ 2)
    (fun _ => Nat.le_mul_of_pos_right 2 (by positivity)) fun _ => by
      have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      rw [← zpow_natCast, ← ex_int_mul, PiIExponential.ex_eq_of_sub_even (t := 0) 1 (by
        rw [Int.cast_natCast, Nat.cast_mul 2, Nat.cast_pow]
        field_simp
        norm_num), PiIExponential.ex_zero]
      exact Submodule.subset_span (Set.mem_insert _ _)
  set E := IntermediateField.adjoin L (Set.range u)
  have root : ex (1 / (M * k : ℕ) ^ 2) ∈ E := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
  have hExpMem : ex (1 / M ^ 2) ∈ E := level_root_eq_higher_root_pow N₀ ▸ zpow_mem root _
  have four : ∀ d : LayeredIndex (Fin g) 4, thetaChar Ω (point2 d) / κ ∈ E := fun d => by
    obtain ⟨j, hj⟩ := h₄
    have e : point2 d = scaledShiftPoint M ((j : ℤ) • PiIExponential.up d) := by
      have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
      rw [PiIExponential.torsionPoint_eq_inv_smul, scaledShiftPoint, PiIExponential.latticePoint_zsmul, smul_smul, hj]
      congr 1
      push_cast
      field_simp
    obtain ⟨n, r, e'⟩ := theta_torsion_eq_phase_mul_value h M₀ ((j : ℤ) • PiIExponential.up d)
    rw [e, e', mul_div_assoc]
    refine mul_mem (zpow_mem hExpMem n) ?_
    convert div_mem (E.algebraMap_mem (y r)) (pow_mem hExpMem (∑ i, (r.1 i : ℕ) * (r.2 i : ℕ))) using 1
    rw [div_eq_div_iff hKappaNe6 (pow_ne_zero _ (PiIExponential.ex_ne_zero _)), mul_comm, value, mul_comm]
    rfl
  let x : LayeredIndex (Fin g) (M * k) → ℂ := fun r => thetaNullValue (M * k) Ω r / κ
  obtain ⟨hAdjoinE, le₂⟩ := adjoin_degree_le_prod_of_pow_mem (K := E) (y := x) (n := fun _ => 4) (fun _ => by norm_num) fun r =>
    Submodule.span_mono (Set.subset_insert _ _)
      (normalized_theta_pow_four_mem_span h hKappaNe6 (K := E.toSubfield) four N₀ (h₄.mul_right k) root r)
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, root⟩, rfl⟩, κ, hKappaNe6, funext fun r => (mul_div_cancel₀ _ hKappaNe6).symm⟩, rfl, rfl, ?_⟩
  have := Module.Free.of_divisionRing E F
  rw [← finrank_mul_finrank L E F]
  exact Nat.mul_le_mul (le₁.trans_eq (by simp)) (le₂.trans_eq (by simp [two_mul, pow_add]))

end PeriodLatticeRealization
