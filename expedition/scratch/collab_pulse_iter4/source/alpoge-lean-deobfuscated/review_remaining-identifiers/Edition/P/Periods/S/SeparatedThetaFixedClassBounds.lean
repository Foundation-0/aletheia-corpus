/- Reading edition
Combines weighted tangent height estimates and fiber separation to bound the number of
fixed classes using explicit dimension, divisibility and height parameters.
-/

import P.Periods.B.BoundedTraceDualFamilies
import P.Periods.T.TorsionFieldDegreeBounds
import P.Periods.L.LatticeSectionVanishingAndHeightCounts
import P.Periods.R.RationalTangentHeightGap
import P.Periods.R.RationalThetaTraceAndTangentHeights
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Height Module

def fixedClassDimensionBound (g k N d : ℕ) : ℕ := 2 * d * (N ^ (2 * g)) ^ d + relationDegree2 g (2 * k * (d * N ^ 2)) + g

def separationFactorialArgument (e : ℕ → ℕ) (N d n : ℕ) : ℕ := (iteratedDegreeCutoff e n (dimensionGrowthFactor n * d + 1) + n * n) * (d * N ^ 2)

def fixedClassHeightExponent (g d n c s : ℕ) : ℕ := d * ((dimensionGrowthFactor n * d + 1) * (c + (g + 1) * (3 * d * quadraticFactorialBound d)) +
  dimensionGrowthFactor n * ((4 ^ g + 1) * d + d * quadraticFactorialBound d + 1) + s) + ((4 ^ g + 1) * d + d * quadraticFactorialBound d)

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem ArithmeticThetaSystem.VanishingOnFixedImpliesZero.torsion_encard_le2 (auxiliaryValue2 : HeightFunctions.EliminationBound e C) (theta_height_bound : ThetaTangentHeightBound g N c) (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : ArithmeticThetaSystem g k ⊤} (sep : X.VanishingOnFixedImpliesZero r) (r₀ : r ≠ 0) (hd : d = fixedClassDegreeFactorial g k N)
    (hn : n = fixedClassDimensionBound g k N d) (hr : (separationFactorialArgument e N d n).factorial ∣ r) : X.fix_target_keys.encard ≤ ((2 * 3 ^ fixedClassHeightExponent g d n c
      (∑ m ∈ Finset.range (iteratedDegreeCutoff e n (dimensionGrowthFactor n * d + 1)), C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.exists_galois_field_sections N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := exists_bounded_trace_dual_family L
  have hF : quadraticFactorialBound (finrank ℚ L) ≤ quadraticFactorialBound d := by
    unfold quadraticFactorialBound
    gcongr
  choose a ha using fun m : X.fix_target_keys => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : LatticeDescription i (p b hb) (trivialAbelianVariety N X.Ω ((N : ℝ) • withTensor b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.formOne · (withTensor b))).symm.trans h.2⟩
  have ne (b : RatCharSpace (Fin g)) (hb : (b : RatCharSpace (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys) (s) : ∃ l, D.form s l (withTensor b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', hKappaNe6, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero X.siegelProof even N₀ ((N : ℝ) • withTensor b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero hKappaNe6 fun z => hl (by simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : RatCharSpace (Fin g)) : RatCharSpace (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys := fun σ => map_zero _
  have hy : LatticeDescription i (p 0 zero) (thetaNullValue N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [theta_const_eq_translate X.siegelProof, show withTensor (0 : RatCharSpace (Fin g)) = 0 by ext <;> simp [withTensor]]
    simp [translateWitt, thetaNullValue, sym, PiIExponential.ex_zero]
  choose J hIndexJ using ne 0 zero
  have hE := D.conjugate_prod_is_lattice_section 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => hIndexJ s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.trace_is_lattice_section δ
  have mem (m : X.fix_target_keys) : (a m : RatCharSpace (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) → LayeredIndex (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_layeredIndex, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, fixedClassDimensionBound, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) : logHeight (log_form_combination_descent δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * quadraticFactorialBound d : ℕ) := by
    have h₁ := frame.logHeight_trace_product_le (p b hb)
    have h₂ := logHeight_le_thetaNull_add X.siegelProof N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := RationalLattice.exists_int_matrix_multiple b
      obtain ⟨l, hl⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 hm
      exact_mod_cast PiIExponential.isRat_zsmul (a := withTensor b) ⟨m, l, m₀, .trans (by ext <;> simp [withTensor]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg) (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := height_gap_mul_le auxiliaryValue2 (n := n) (r := dimensionGrowthFactor n * d + 1) (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => firstJetMatrix (D.trace δ) x) (ArithmeticThetaSystem.theta_simultaneous_nonvanishing theta hE E₀ hS)
    (fun j Q hQ z x => homogeneous_relation_deriv_sum_zero (fun l => (theta l).1) hQ
      (ArithmeticThetaSystem.eval_eq_zero_of_eq_zero_on_support theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.trace_jet_minors_ne_zero frame N₀ even x.2)
    (fun f => (ArithmeticThetaSystem.exists_homogeneous_relation2 theta (by positivity) f).imp fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, fixedClassDimensionBound]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold relationDegree2
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : RatCharSpace (Fin g) // (b : RatCharSpace (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys} => ⟨withTensor b, ne b b.2⟩)
    (fun b => D.trace_matches_class_value δ (hp b b.2))
    (fun j hj Q hQ z x => sep.hEvalZero7 r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * quadraticFactorialBound d) : ℕ)) (by positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.trace_tangent_height_lower_bound frame N₀ even theta_height_bound hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (encard_le_of_height_and_torsion (X.torsion_encard_le (mul_ne_zero X.ne_zero N₀))
    (x := fun m => log_form_combination_descent δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz => ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.trace_matches_class_value δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.trace_jet_minors_ne_zero frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [fixedClassHeightExponent, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.trace_matches_class_value δ (hp _ (mem m))
    obtain ⟨κ', hKappaNe6, hκ'⟩ := D.trace_matches_class_value δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.theta_proportional_of_trace frame (ne _ (mem m)) (z := κ * z / κ') (a' := withTensor (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := eq_add_shift_of_proportional_theta X.siegelProof N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [withTensor, mul_sub]

private theorem exists_computable_uniform_bound2 (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum).sum,
    fun hf => Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (by fun_prop) (Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (by fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (le_sum_map_range (fun k => f (g, k)) (by omega)).trans (le_sum_map_range
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

attribute [local irreducible] Computable in
theorem separated_fixed_class_bound (theta_height_bound : ComputableHeightConstant) : SeparatedFixedClassBound := by
  intro e C auxiliaryValue2
  obtain ⟨c, hc, theta_height_bound⟩ := theta_height_bound
  obtain ⟨N, hN, hCancel3⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * reductionConstant x.1 :=
    ⟨_, by unfold reductionConstant; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, productNorm⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = fixedClassDegreeFactorial x.1 x.2 (N x) :=
    ⟨_, by unfold fixedClassDegreeFactorial; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = fixedClassDimensionBound x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold fixedClassDimensionBound relationDegree2; fun_prop, fun _ => rfl⟩
  obtain ⟨r, hr, le⟩ := exists_computable_uniform_bound2 fun x => separationFactorialArgument e (N x) (d x) (n x)
  obtain ⟨B, hB, le'⟩ := exists_computable_uniform_bound2 fun x => (2 * 3 ^ fixedClassHeightExponent x.1 (d x) (n x) (c x.1 (N x))
    (∑ m ∈ Finset.range (iteratedDegreeCutoff e (n x) (dimensionGrowthFactor (n x) * d x + 1)), C m 1) + 1) ^ n x * (x.2 * N x * x.2) ^ (2 * x.1)
  refine ⟨fun t => 2 * (r t).factorial, B, fun he hC => ?_, fun t => ⟨by positivity, even_two_mul _,
    fun g k X ht sep => ?_⟩⟩
  · obtain ⟨s, hs, hNegS⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = dimensionGrowthFactor (n x) :=
      ⟨_, by unfold dimensionGrowthFactor; fun_prop, fun _ => rfl⟩
    obtain ⟨b, hb, hIdentity5⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = iteratedDegreeCutoff e (n x) (s x * d x + 1) :=
      ⟨_, (Bound3.computable_bound6 he).comp (by fun_prop), fun _ => rfl⟩
    obtain ⟨u, hu, hDecomp7⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ Finset.range (b x), C m 1 :=
      ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
        Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (Computable2.tailComplementSum.computable_list_range4 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
    obtain ⟨w, hw, hEvalSingle⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = c x.1 (N x) := ⟨_, hc.comp .fst hN, fun _ => rfl⟩
    have := hr (by simp only [separationFactorialArgument, ← hNegS, ← hIdentity5]; fun_prop)
    exact ⟨by fun_prop, hB (by simp only [fixedClassHeightExponent, quadraticFactorialBound, ← hNegS, ← hIdentity5, ← hDecomp7, ← hEvalSingle]; fun_prop)⟩
  · have hAuxBound : 8 ∣ N (g, k) := hCancel3 _ ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _) 2
    exact (sep.torsion_encard_le2 auxiliaryValue2 (theta_height_bound g _ (hCancel3 (g, k)).ge ((by norm_num : 4 ∣ 8).trans hAuxBound))
      (by rw [hCancel3, reductionConstant]; positivity) hAuxBound (by positivity) (productNorm (g, k)) (en (g, k))
      ((Nat.factorial_dvd_factorial (le t g k ht)).mul_left 2)).trans (Nat.cast_le.2 (le' t g k ht))

end PeriodLatticeRealization
