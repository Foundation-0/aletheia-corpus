/- Reading edition
Proves the chain rule and residue invariance for leading-scaled Laurent automorphisms and
constructs a normalized basis of regular forms indexed by filtration gaps.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

namespace form_normalization_of_arithmetic

lemma smul_eq_single_zero_mul (c : ℂ) (x : ℂ⸨X⸩) : c • x = HahnSeries.single 0 c * x := by
  ext n; rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_zero_mul, smul_eq_mul]

lemma algebra_map_eq_single_zero (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply]

lemma smul_mul' (c : ℂ) (x y : ℂ⸨X⸩) : (c • x) * y = c • (x * y) := by
  rw [smul_eq_single_zero_mul, smul_eq_single_zero_mul, mul_assoc]

def VanishesBelow3 (n : ℤ) (y : ℂ⸨X⸩) : Prop := ∀ m < n, y.coeff m = 0

lemma vanishes_below_iff_le_order_top {n : ℤ} {y : ℂ⸨X⸩} : VanishesBelow3 n y ↔ (n : WithTop ℤ) ≤ y.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  exact ⟨fun h j hj => h j (WithTop.coe_lt_coe.1 hj), fun h m hm => h m (WithTop.coe_lt_coe.2 hm)⟩

lemma vanishes_below_mul {a b : ℤ} {x y : ℂ⸨X⸩} (hx : VanishesBelow3 a x) (hy : VanishesBelow3 b y) : VanishesBelow3 (a + b) (x * y) := by
  rw [vanishes_below_iff_le_order_top] at *
  calc ((a + b : ℤ) : WithTop ℤ) = (a : WithTop ℤ) + b := WithTop.coe_add a b
    _ ≤ x.orderTop + y.orderTop := add_le_add hx hy
    _ ≤ (x * y).orderTop := HahnSeries.orderTop_add_le_mul

lemma vanishes_below_sub {n : ℤ} {x y : ℂ⸨X⸩} (hx : VanishesBelow3 n x) (hy : VanishesBelow3 n y) : VanishesBelow3 n (x - y) := fun m hm => by
  rw [HahnSeries.coeff_sub, hx m hm, hy m hm, sub_zero]

lemma vanishes_below_single (k : ℤ) (c : ℂ) : VanishesBelow3 k (HahnSeries.single k c) := fun _ hm =>
  HahnSeries.coeff_single_of_ne hm.ne

lemma coeff_laurent_derivative (y : ℂ⸨X⸩) (n : ℤ) : (laurentDerivative y).coeff n = ((n : ℂ) + 1) * y.coeff (n + 1) := by
  simp only [laurentDerivative, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  push_cast; ring

lemma vanishes_below_derivative {n : ℤ} {y : ℂ⸨X⸩} (h : VanishesBelow3 n y) : VanishesBelow3 (n - 1) (laurentDerivative y) := fun m hm => by
  rw [coeff_laurent_derivative, h (m + 1) (by omega), mul_zero]

lemma derivative_preserves_nonneg_support {y : ℂ⸨X⸩} (h : VanishesBelow3 0 y) : VanishesBelow3 0 (laurentDerivative y) := fun m hm => by
  rw [coeff_laurent_derivative]
  rcases eq_or_lt_of_le (show m + 1 ≤ 0 by omega) with h1 | h1
  · rw [show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; ring, h1]; simp
  · rw [h (m + 1) h1, mul_zero]

lemma derivative_single2 (k : ℤ) (c : ℂ) :
    laurentDerivative (HahnSeries.single k c) = HahnSeries.single (k - 1) ((k : ℂ) * c) := by
  ext n
  rw [coeff_laurent_derivative, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

def eulerDerivative (y : ℂ⸨X⸩) : ℂ⸨X⸩ := HahnSeries.single 1 1 * laurentDerivative y

lemma coeff_euler_derivative (y : ℂ⸨X⸩) (n : ℤ) : (eulerDerivative y).coeff n = (n : ℂ) * y.coeff n := by
  rw [eulerDerivative, HahnSeries.coeff_single_mul, coeff_laurent_derivative, one_mul, sub_add_cancel]; push_cast; ring

lemma support_euler_derivative_subset (y : ℂ⸨X⸩) : (eulerDerivative y).support ⊆ y.support := fun n hn => by
  rw [HahnSeries.mem_support] at *; rw [coeff_euler_derivative] at hn; exact right_ne_zero_of_mul hn

lemma euler_derivative_mul (x y : ℂ⸨X⸩) : eulerDerivative (x * y) = eulerDerivative x * y + x * eulerDerivative y := by
  ext m
  rw [HahnSeries.coeff_add, coeff_euler_derivative, HahnSeries.coeff_mul (x := x) (y := y),
    HahnSeries.coeff_mul_left' x.isPWO_support (support_euler_derivative_subset x),
    HahnSeries.coeff_mul_right' y.isPWO_support (support_euler_derivative_subset y), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  rw [coeff_euler_derivative, coeff_euler_derivative, ← hij.2.2]; push_cast; ring

lemma derivative_eq_inv_var_mul_euler (y : ℂ⸨X⸩) : laurentDerivative y = HahnSeries.single (-1) 1 * eulerDerivative y := by
  rw [eulerDerivative, ← mul_assoc, HahnSeries.single_mul_single]; simp

lemma laurent_derivative_mul (x y : ℂ⸨X⸩) : laurentDerivative (x * y) = laurentDerivative x * y + x * laurentDerivative y := by
  rw [derivative_eq_inv_var_mul_euler (x * y), derivative_eq_inv_var_mul_euler x, derivative_eq_inv_var_mul_euler y, euler_derivative_mul]; ring

lemma single_eq_smul_single_one (k : ℤ) (c : ℂ) :
    HahnSeries.single k c = c • HahnSeries.single k (1 : ℂ) := by
  ext m
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma var_mul_inv_var : HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma inv_var_mul_var : HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.single 1 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma derivative_var : laurentDerivative (HahnSeries.single (1 : ℤ) (1 : ℂ)) = 1 := by
  rw [derivative_single2]; simp

lemma derivative_one2 : laurentDerivative (1 : ℂ⸨X⸩) = 0 := by
  rw [← HahnSeries.single_zero_one, derivative_single2]; simp

lemma exists_finite_truncation_with_remainder (z : ℂ⸨X⸩) (N : ℤ) : ∃ (s : Finset ℤ) (t : ℂ⸨X⸩),
    z = ∑ k ∈ s, HahnSeries.single k (z.coeff k) + t ∧ VanishesBelow3 N t := by
  refine ⟨Finset.Ico z.order N, z - ∑ k ∈ Finset.Ico z.order N, HahnSeries.single k (z.coeff k),
    by abel, fun m hm => ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  by_cases h : m ∈ Finset.Ico z.order N
  · rw [Finset.sum_eq_single_of_mem m h
      (fun k _ hk => HahnSeries.coeff_single_of_ne (Ne.symm hk)), HahnSeries.coeff_single_same,
      sub_self]
  · rw [Finset.sum_eq_zero (fun k hk => HahnSeries.coeff_single_of_ne
      (fun e => h (by rw [e]; exact hk)))]
    rw [Finset.mem_Ico] at h
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), sub_zero]

section change
variable {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}

lemma laurent_equiv_map_smul (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  have e := Φ.commutes c
  rw [algebra_map_eq_single_zero] at e
  rw [smul_eq_single_zero_mul, smul_eq_single_zero_mul, map_mul Φ, e]

def chainRuleDefect (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₗ[ℂ] ℂ⸨X⸩ where
  toFun y := laurentDerivative (Φ y) - Φ (laurentDerivative y) * laurentDerivative (Φ (HahnSeries.single 1 1))
  map_add' x y := by simp only [map_add, add_mul]; abel
  map_smul' c y := by simp only [laurent_equiv_map_smul, map_smul, smul_mul', smul_sub, RingHom.id_apply]

lemma chain_rule_defect_apply (y : ℂ⸨X⸩) :
    chainRuleDefect Φ y = laurentDerivative (Φ y) - Φ (laurentDerivative y) * laurentDerivative (Φ (HahnSeries.single 1 1)) := rfl

lemma chain_rule_defect_mul (y z : ℂ⸨X⸩) : chainRuleDefect Φ (y * z) = chainRuleDefect Φ y * Φ z + Φ y * chainRuleDefect Φ z := by
  simp only [chain_rule_defect_apply, map_mul, laurent_derivative_mul, map_add]; ring

lemma chain_rule_defect_one : chainRuleDefect Φ 1 = 0 := by
  rw [chain_rule_defect_apply, map_one Φ, derivative_one2, map_zero Φ, zero_mul, sub_zero]

lemma chain_rule_defect_var : chainRuleDefect Φ (HahnSeries.single 1 1) = 0 := by
  rw [chain_rule_defect_apply, derivative_var, map_one Φ, one_mul, sub_self]

lemma map_var_vanishes_below_one (h : IsLeadingScaledAuto μ Φ) : VanishesBelow3 1 (Φ (HahnSeries.single 1 1)) :=
  (h 1 _ (vanishes_below_single 1 1)).1

lemma derivative_map_var_nonneg_support (h : IsLeadingScaledAuto μ Φ) : VanishesBelow3 0 (laurentDerivative (Φ (HahnSeries.single 1 1))) := by
  have := vanishes_below_derivative (map_var_vanishes_below_one h); rwa [sub_self] at this

lemma map_var_ne_zero (h : IsLeadingScaledAuto μ Φ) : Φ (HahnSeries.single 1 1) ≠ 0 := by
  intro h0
  have h1 := (h 1 (HahnSeries.single 1 1) (vanishes_below_single 1 1)).2
  rw [h0, HahnSeries.coeff_single_same, mul_one, HahnSeries.coeff_zero] at h1
  exact (μ ^ (1 : ℤ)).ne_zero h1.symm

lemma chain_rule_defect_inv_var (h : IsLeadingScaledAuto μ Φ) : chainRuleDefect Φ (HahnSeries.single (-1) 1) = 0 := by
  have e := chain_rule_defect_one (Φ := Φ)
  rw [← inv_var_mul_var, chain_rule_defect_mul, chain_rule_defect_var, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (map_var_ne_zero h)

lemma chain_rule_defect_pow_eq_zero {y : ℂ⸨X⸩} (hy : chainRuleDefect Φ y = 0) (n : ℕ) : chainRuleDefect Φ (y ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact chain_rule_defect_one
  | succ n ih => rw [pow_succ, chain_rule_defect_mul, ih, hy]; simp

lemma chain_rule_defect_single (h : IsLeadingScaledAuto μ Φ) (k : ℤ) (c : ℂ) : chainRuleDefect Φ (HahnSeries.single k c) = 0 := by
  rw [single_eq_smul_single_one, map_smul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have e : HahnSeries.single (n : ℤ) (1 : ℂ) = HahnSeries.single 1 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, chain_rule_defect_pow_eq_zero chain_rule_defect_var, smul_zero]
  · have e : HahnSeries.single (-(n : ℤ)) (1 : ℂ) = HahnSeries.single (-1) 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, chain_rule_defect_pow_eq_zero (chain_rule_defect_inv_var h), smul_zero]

lemma chain_rule_defect_vanishes_below (h : IsLeadingScaledAuto μ Φ) {N : ℤ} {t : ℂ⸨X⸩} (ht : VanishesBelow3 N t) : VanishesBelow3 (N - 1) (chainRuleDefect Φ t) := by
  rw [chain_rule_defect_apply]
  have h1 : VanishesBelow3 (N - 1) (laurentDerivative (Φ t)) := vanishes_below_derivative (h N t ht).1
  have h2 : VanishesBelow3 (N - 1) (Φ (laurentDerivative t)) := (h (N - 1) _ (vanishes_below_derivative ht)).1
  have h3 := vanishes_below_mul h2 (derivative_map_var_nonneg_support h)
  rw [add_zero] at h3
  exact vanishes_below_sub h1 h3

lemma derivative_leading_scaled_auto2 (h : IsLeadingScaledAuto μ Φ) (y : ℂ⸨X⸩) :
    laurentDerivative (Φ y) = Φ (laurentDerivative y) * laurentDerivative (Φ (HahnSeries.single 1 1)) := by
  have e : chainRuleDefect Φ y = 0 := by
    refine HahnSeries.ext (funext fun m => ?_)
    obtain ⟨s, t, hz, ht⟩ := exists_finite_truncation_with_remainder y (m + 2)
    rw [hz, map_add, map_sum]
    simp only [chain_rule_defect_single h, Finset.sum_const_zero, zero_add]
    exact chain_rule_defect_vanishes_below h ht m (by omega)
  rw [chain_rule_defect_apply, sub_eq_zero] at e; exact e

lemma residue_log_derivative_eq_one (σ τ : ℂ⸨X⸩) (h1 : VanishesBelow3 1 σ) (h2 : VanishesBelow3 (-1) τ) (h3 : τ * σ = 1) :
    (τ * laurentDerivative σ).coeff (-1) = 1 := by
  have hσ : σ = HahnSeries.single 1 1 * (HahnSeries.single (-1) 1 * σ) := by
    rw [← mul_assoc, var_mul_inv_var, one_mul]
  have huv : (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ) = 1 := by
    calc (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ)
        = (HahnSeries.single 1 1 * HahnSeries.single (-1) 1) * (τ * σ) := by ring
      _ = 1 := by rw [var_mul_inv_var, h3, one_mul]
  have hd : laurentDerivative σ = HahnSeries.single (-1) 1 * σ +
      HahnSeries.single 1 1 * laurentDerivative (HahnSeries.single (-1) 1 * σ) := by
    conv_lhs => rw [hσ]
    rw [laurent_derivative_mul, derivative_var, one_mul]
  have hu : VanishesBelow3 0 (HahnSeries.single 1 1 * τ) := by
    have := vanishes_below_mul (vanishes_below_single 1 1) h2; rwa [add_neg_cancel] at this
  have hShift : VanishesBelow3 0 (HahnSeries.single (-1) 1 * σ) := by
    have := vanishes_below_mul (vanishes_below_single (-1) 1) h1; rwa [neg_add_cancel] at this
  have hw := vanishes_below_mul hu (derivative_preserves_nonneg_support hShift)
  rw [add_zero] at hw
  have key : τ * laurentDerivative σ = HahnSeries.single (-1) 1 +
      (HahnSeries.single 1 1 * τ) * laurentDerivative (HahnSeries.single (-1) 1 * σ) := by
    calc τ * laurentDerivative σ = (HahnSeries.single (-1) 1 * HahnSeries.single 1 1) *
          (τ * (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * (τ * HahnSeries.single 1 1 *
          laurentDerivative (HahnSeries.single (-1) 1 * σ)) := by rw [inv_var_mul_var, hd]; ring
      _ = HahnSeries.single (-1) 1 * ((HahnSeries.single 1 1 * τ) *
          (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * ((HahnSeries.single 1 1 * τ) *
          laurentDerivative (HahnSeries.single (-1) 1 * σ)) := by ring
      _ = _ := by rw [huv, inv_var_mul_var]; ring
  rw [key, HahnSeries.coeff_add, HahnSeries.coeff_single_same, hw (-1) (by norm_num), add_zero]

lemma residue_map_inv_var_eq_one (h : IsLeadingScaledAuto μ Φ) :
    (Φ (HahnSeries.single (-1) 1) * laurentDerivative (Φ (HahnSeries.single 1 1))).coeff (-1) = 1 :=
  residue_log_derivative_eq_one _ _ (map_var_vanishes_below_one h) (h (-1) _ (vanishes_below_single (-1) 1)).1
    (by rw [← map_mul Φ, inv_var_mul_var, map_one Φ])

lemma residue_map_single_eq_zero (h : IsLeadingScaledAuto μ Φ) {k : ℤ} (hk : k ≠ -1) :
    (Φ (HahnSeries.single k 1) * laurentDerivative (Φ (HahnSeries.single 1 1))).coeff (-1) = 0 := by
  have hk' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have e : HahnSeries.single k (1 : ℂ) =
      laurentDerivative (HahnSeries.single (k + 1) (((k : ℂ) + 1)⁻¹)) := by
    rw [derivative_single2, add_sub_cancel_right]; push_cast; rw [mul_inv_cancel₀ hk']
  rw [e, ← derivative_leading_scaled_auto2 h, coeff_laurent_derivative]; norm_num

lemma residue_invariant_under_substitution (h : IsLeadingScaledAuto μ Φ) (z : ℂ⸨X⸩) :
    (Φ z * laurentDerivative (Φ (HahnSeries.single 1 1))).coeff (-1) = z.coeff (-1) := by
  obtain ⟨s, t, hz, ht⟩ := exists_finite_truncation_with_remainder z 0
  have hst : ∀ k ∈ s, (Φ (HahnSeries.single k (z.coeff k)) *
      laurentDerivative (Φ (HahnSeries.single 1 1))).coeff (-1) =
      (HahnSeries.single k (z.coeff k)).coeff (-1) := by
    intro k _
    rw [single_eq_smul_single_one k (z.coeff k), laurent_equiv_map_smul, smul_mul', HahnSeries.coeff_smul,
      HahnSeries.coeff_smul]
    by_cases hk : k = -1
    · subst hk; rw [residue_map_inv_var_eq_one h, HahnSeries.coeff_single_same]
    · rw [residue_map_single_eq_zero h hk, HahnSeries.coeff_single_of_ne (Ne.symm hk)]
  have htv := vanishes_below_mul (h 0 t ht).1 (derivative_map_var_nonneg_support h)
  rw [add_zero] at htv
  rw [hz, map_add, map_sum, add_mul, Finset.sum_mul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_congr rfl hst, htv (-1) (by norm_num),
    ht (-1) (by norm_num)]

lemma pullback_mem_forms {g : ℕ} {C C' : SaturatedFiltration ℂ g} (hI : C.EquivariantBasisChanges C' μ Φ) {ω : ℂ⸨X⸩}
    (hω : ω ∈ forms2 C.ring) : Φ ω * laurentDerivative (Φ (HahnSeries.single 1 1)) ∈ forms2 C'.ring := by
  refine ⟨?_, fun y hy => ?_⟩
  · have := vanishes_below_mul (hI.1 0 ω hω.1).1 (derivative_map_var_nonneg_support hI.1)
    rw [add_zero] at this; exact this
  · rw [← hI.2] at hy
    obtain ⟨yPre, hy0, rfl⟩ := Subalgebra.mem_map.1 hy
    have e : ((Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) yPre) = Φ yPre := rfl
    rw [e, ← mul_assoc, ← map_mul Φ, residue_invariant_under_substitution hI.1]
    exact hω.2 yPre hy0

end change

section GapIndicesAndResidues
variable {g : ℕ} {C : SaturatedFiltration ℂ g}

lemma finite_gap_predicate (C : SaturatedFiltration ℂ g) : (Set.ofPred (· ∈ C.order_nonpos_and_gap_encard_eq)).Finite := C.order_nonpos_and_gap_encard_eq.finite_toSet

lemma card_gap_set_eq_genus (hV : C.IsStandard) : (finite_gap_predicate C).toFinset.card = g := by
  have e : (finite_gap_predicate C).toFinset = C.order_nonpos_and_gap_encard_eq := by ext; simp [Set.ofPred]
  rw [e, hV.card]

lemma gap_index_lt_card (hV : C.IsStandard) (a : Fin g) : a.1 < (finite_gap_predicate C).toFinset.card := by
  rw [card_gap_set_eq_genus hV]; exact a.2

lemma nth_gap_mem (hV : C.IsStandard) (a : Fin g) : nthGap C a ∈ C.order_nonpos_and_gap_encard_eq :=
  Nat.nth_mem_of_lt_card (finite_gap_predicate C) (gap_index_lt_card hV a)

lemma gap_indices_strict_mono (hV : C.IsStandard) : StrictMono (nthGap C) := fun _ b hab =>
  Nat.nth_lt_nth_of_lt_card (finite_gap_predicate C) hab (gap_index_lt_card hV b)

lemma gap_index_injective (hV : C.IsStandard) {a b : Fin g} (h : nthGap C a = nthGap C b) : a = b :=
  (gap_indices_strict_mono hV).injective h

lemma range_gap_indices (hV : C.IsStandard) : Set.range (nthGap C) = C.order_nonpos_and_gap_encard_eq := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩; exact nth_gap_mem hV a
  · intro i hi
    have : i ∈ Nat.nth (· ∈ C.order_nonpos_and_gap_encard_eq) '' Set.Iio (finite_gap_predicate C).toFinset.card := by
      rw [Nat.image_nth_Iio_card]; exact hi
    obtain ⟨n, hn, rfl⟩ := this
    exact ⟨⟨n, by rw [← card_gap_set_eq_genus hV]; exact hn⟩, rfl⟩

lemma one_le_gap_index (hV : C.IsStandard) (a : Fin g) : 1 ≤ nthGap C a := (hV.range _ (nth_gap_mem hV a)).1

lemma sum_gap_indices (hV : C.IsStandard) : ∑ a, nthGap C a = ∑ i ∈ C.order_nonpos_and_gap_encard_eq, i := by
  have hImageEq : Finset.univ.image (nthGap C) = C.order_nonpos_and_gap_encard_eq := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_gap_indices hV]
  rw [← hImageEq, Finset.sum_image (fun a _ b _ h => gap_index_injective hV h)]

lemma eta_coeff_nat (C : SaturatedFiltration ℂ g) (a : Fin g) (n : ℕ) : (gapDifferential C a).coeff (n : ℤ) =
    (if n + 1 = nthGap C a then 1 else 0) - (C.f (n + 1)).coeff (-(nthGap C a : ℤ)) := by
  rw [gapDifferential, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

lemma eta_vanishes_below_zero (C : SaturatedFiltration ℂ g) (a : Fin g) : VanishesBelow3 0 (gapDifferential C a) := fun m hm => by
  rw [gapDifferential, PowerSeries.coeff_coe, if_pos hm]

lemma eta_coeff_at_gap (hV : C.IsStandard) (a b : Fin g) :
    (gapDifferential C a).coeff ((nthGap C b : ℤ) - 1) = if a = b then 1 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, nthGap C b = n + 1 := ⟨nthGap C b - 1, by have := one_le_gap_index hV b; omega⟩
  have hz := hV.zero _ (nth_gap_mem hV b)
  rw [hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, eta_coeff_nat, ← hn, hz,
    HahnSeries.coeff_zero, sub_zero]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg (fun h => hab (gap_index_injective hV h.symm)), if_neg hab]

lemma residue_basis_mul_eq_gap_sum (hV : C.IsStandard) {ω : ℂ⸨X⸩} (hω : VanishesBelow3 0 ω) {j : ℕ} (hj : j ∉ C.order_nonpos_and_gap_encard_eq) :
    (C.f j * ω).coeff (-1) = ω.coeff ((j : ℤ) - 1) +
      ∑ a, ω.coeff ((nthGap C a : ℤ) - 1) * (C.f j).coeff (-(nthGap C a : ℤ)) := by
  have ht : VanishesBelow3 1 (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(nthGap C a : ℤ)) ((C.f j).coeff (-(nthGap C a : ℤ))))) := by
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    by_cases hi : i ∈ C.order_nonpos_and_gap_encard_eq
    · obtain ⟨b, rfl⟩ : ∃ b, nthGap C b = i := by
        rw [← Set.mem_range, range_gap_indices hV]; exact hi
      have h1 : (HahnSeries.single (-(j : ℤ)) (1 : ℂ)).coeff (-(nthGap C b : ℤ)) = 0 :=
        HahnSeries.coeff_single_of_ne (by
          intro e; apply hj; have : nthGap C b = j := by omega
          rw [← this]; exact hi)
      rw [h1, Finset.sum_eq_single b (fun a _ hab => HahnSeries.coeff_single_of_ne (by
          intro e; apply hab; apply gap_index_injective hV; omega)) (by simp),
        HahnSeries.coeff_single_same]
      ring
    · rw [hV.coeffSingle j hj i hi, Finset.sum_eq_zero (fun a _ => HahnSeries.coeff_single_of_ne (by
          intro e; apply hi; have : i = nthGap C a := by omega
          rw [this]; exact nth_gap_mem hV a))]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, HahnSeries.coeff_single_same]; ring
      · rw [if_neg hij, HahnSeries.coeff_single_of_ne (by omega)]; ring
  have hsplit : C.f j * ω = (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(nthGap C a : ℤ)) ((C.f j).coeff (-(nthGap C a : ℤ)))) * ω +
      (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(nthGap C a : ℤ)) ((C.f j).coeff (-(nthGap C a : ℤ))))) * ω := by ring
  have hCoeffVanish := vanishes_below_mul ht hω
  rw [hsplit, HahnSeries.coeff_add, hCoeffVanish (-1) (by norm_num), add_zero, add_mul, Finset.sum_mul,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - -(j : ℤ) = (j : ℤ) - 1 by ring]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HahnSeries.coeff_single_mul, mul_comm,
    show (-1 : ℤ) - -(nthGap C a : ℤ) = (nthGap C a : ℤ) - 1 by ring]

lemma mul_mem_filtration_span (hV : C.IsStandard) {x y : ℂ⸨X⸩} (hx : x ∈ Submodule.span ℂ (Set.range C.f))
    (hy : y ∈ Submodule.span ℂ (Set.range C.f)) : x * y ∈ Submodule.span ℂ (Set.range C.f) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hV.mul i j
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_comm, smul_mul', mul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul']; exact Submodule.smul_mem _ c hx

lemma mem_span_of_mem_filtration_ring2 (hV : C.IsStandard) {y : ℂ⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span ℂ (Set.range C.f) := by
  have hy' : y ∈ Algebra.adjoin ℂ (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have e : HahnSeries.single 0 r = r • C.f 0 := by rw [hV.one, smul_eq_single_zero_mul, mul_one]
    rw [algebra_map_eq_single_zero, e]
    exact Submodule.smul_mem (Submodule.span ℂ (Set.range C.f)) r
      (Submodule.subset_span (Set.mem_range_self (f := C.f) 0))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mul_mem_filtration_span hV hx hy

lemma residue_mul_eq_zero_of_gap_relations (hV : C.IsStandard) {ω : ℂ⸨X⸩} (hω : VanishesBelow3 0 ω) (hc : ∀ j ∉ C.order_nonpos_and_gap_encard_eq, ω.coeff ((j : ℤ) - 1) +
    ∑ a, ω.coeff ((nthGap C a : ℤ) - 1) * (C.f j).coeff (-(nthGap C a : ℤ)) = 0) {y : ℂ⸨X⸩}
    (hy : y ∈ C.ring) : (y * ω).coeff (-1) = 0 := by
  have hs := mem_span_of_mem_filtration_ring2 hV hy
  clear hy
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hV.zero j hj, zero_mul]; rfl
    · rw [residue_basis_mul_eq_gap_sum hV hω hj]; exact hc j hj
  | zero => rw [zero_mul]; rfl
  | add x y _ _ hx hy => rw [add_mul, HahnSeries.coeff_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_mul', HahnSeries.coeff_smul, hx, smul_zero]

lemma coeff_gap_form_expansion (hV : C.IsStandard) (ω : ℂ⸨X⸩) (m : ℕ) :
    (∑ a, ω.coeff ((nthGap C a : ℤ) - 1) • gapDifferential C a).coeff (m : ℤ) =
      if m + 1 ∈ C.order_nonpos_and_gap_encard_eq then ω.coeff (m : ℤ)
      else -∑ a, ω.coeff ((nthGap C a : ℤ) - 1) * (C.f (m + 1)).coeff (-(nthGap C a : ℤ)) := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, eta_coeff_nat]
  split_ifs with h
  · obtain ⟨b, hb⟩ : ∃ b, nthGap C b = m + 1 := by
      rw [← Set.mem_range, range_gap_indices hV]; exact h
    rw [hV.zero _ h, Finset.sum_eq_single b]
    · rw [if_pos hb.symm, hb]; simp
    · intro a _ hab
      rw [if_neg (fun h' => hab (gap_index_injective hV (h'.symm.trans hb.symm)))]; simp
    · simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_neg (fun h' => h (by rw [h']; exact nth_gap_mem hV a))]; ring

lemma mem_forms_iff_gap_expansion (hV : C.IsStandard) (ω : ℂ⸨X⸩) :
    ω ∈ forms2 C.ring ↔ ω = ∑ a, ω.coeff ((nthGap C a : ℤ) - 1) • gapDifferential C a := by
  have hvb : VanishesBelow3 0 (∑ a, ω.coeff ((nthGap C a : ℤ) - 1) • gapDifferential C a) := fun m hm => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [HahnSeries.coeff_smul, eta_vanishes_below_zero C a m hm, smul_zero]
  constructor
  · rintro ⟨h0, h1⟩
    refine HahnSeries.ext (funext fun n => ?_)
    rcases lt_or_ge n 0 with hn | hn
    · rw [h0 n hn, hvb n hn]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [coeff_gap_form_expansion hV]
      split_ifs with h
      · rfl
      · have e := residue_basis_mul_eq_gap_sum hV h0 h
        rw [h1 _ (Algebra.subset_adjoin ⟨m + 1, rfl⟩)] at e
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at e
        linear_combination -e
  · intro h
    have hc : ∀ n, ω.coeff n = (∑ a, ω.coeff ((nthGap C a : ℤ) - 1) • gapDifferential C a).coeff n :=
      fun n => congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h
    have h0 : VanishesBelow3 0 ω := fun m hm => (hc m).trans (hvb m hm)
    refine ⟨h0, fun y hy => residue_mul_eq_zero_of_gap_relations hV h0 ?_ hy⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjNonneg
    · have e1 : ∀ a, (C.f 0).coeff (-(nthGap C a : ℤ)) = 0 := fun a => by
        rw [hV.one, HahnSeries.coeff_one, if_neg]; have := one_le_gap_index hV a; omega
      simp only [e1, mul_zero, Finset.sum_const_zero, add_zero]
      exact h0 _ (by norm_num)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have e := hc m
      rw [coeff_gap_form_expansion hV, if_neg hj] at e
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [e, neg_add_cancel]

end GapIndicesAndResidues

end form_normalization_of_arithmetic


theorem form_normalization_of_arithmetic : FormNormalizationOfArithmetic := by
  intro _ g C hV
  refine ⟨fun a b => form_normalization_of_arithmetic.eta_coeff_at_gap hV a b, fun ω => form_normalization_of_arithmetic.mem_forms_iff_gap_expansion hV ω,
    ⟨form_normalization_of_arithmetic.sum_gap_indices hV, form_normalization_of_arithmetic.gap_indices_strict_mono hV, form_normalization_of_arithmetic.range_gap_indices hV⟩,
    fun C' μ Φ hI => ⟨form_normalization_of_arithmetic.derivative_leading_scaled_auto2 hI.1, fun ω hω => form_normalization_of_arithmetic.pullback_mem_forms hI hω⟩⟩

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
