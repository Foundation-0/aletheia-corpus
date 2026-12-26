/- Reading edition
Uses effective integer linear solutions to show rational kernels and infinitesimal
symplectic stabilizers are spanned by small vectors, then deduces effective lift, level,
admissibility and normal form statements.
-/

import P.SpecialSubvarieties.H.HeightBoundStatementCatalog
import P.MixedShimura.C.CombinedLinearFormsWithDenominators
import P.MixedShimura.B.BoundedIntegerMatrixSpans
set_option autoImplicit false
noncomputable section
section
namespace MixedShimura2.EffectiveSiegelBounds
open Matrix
theorem effective_lift_proof (hC : MixedShimura2.PointedDifferentialAlgebra.EffectiveIntegerLinearSolutions) : MixedShimura2.MixedArithmeticBounds.LinearRelationApproximation := by
  intro m n _ _ R₀ hB₀ β β'
  obtain ⟨e, heBound7, he⟩ := hC (m × n) _ (hB₀.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  rw [GrowthBounds.E_comp] at heBound7
  have hCardProdLe : Fintype.card m * Fintype.card n ≤ GrowthBounds.E 1 R₀ := (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  set s := Fintype.card m * Fintype.card n with hs
  refine ⟨(s + 4) * e, (GrowthBounds.le_E_succ_of_Le (k := 2) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), ?_⟩
  clear β β' heBound7 hCardProdLe hB₀
  intro X 𝒮 x hx hS
  choose hab E Z hEPos4 hELeX hSumEq33 using hS
  set N : ℕ := (s + 1) * (X + 1) ^ 3 with hN
  let A : 𝒮 → m × n → ℤ := fun i k => (E i.1 i.2 : ℤ) * i.1 k.1 k.2
  let B : 𝒮 → ℤ := fun i => Z i.1 i.2
  have hScaledSum5 : ∀ a (ha : a ∈ 𝒮), (E a ha : ℝ) * ∑ i, ∑ j, (a i j : ℝ) * (x i j).re = Z a ha := by
    intro a ha
    have h := congrArg Complex.re (hSumEq33 a ha)
    simpa [Complex.re_sum, Complex.mul_re] using h
  have hNX : (N + 2) ^ e ≤ (X + 2) ^ ((s + 4) * e) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    calc N + 2 ≤ (s + 2) * (X + 2) ^ 3 := by
          have h1 : (X + 1) ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : 2 ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h3 := Nat.mul_le_mul_left (s + 1) h1
          rw [hN]
          nlinarith
      _ ≤ (X + 2) ^ (s + 1) * (X + 2) ^ 3 := by
          apply Nat.mul_le_mul_right
          calc s + 2 ≤ 2 ^ (s + 1) := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s + 1))
            _ ≤ (X + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ = (X + 2) ^ (s + 4) := by rw [← pow_add]
  have hXXLeN : X * X ≤ N := by
    rw [hN]
    calc X * X ≤ (X + 1) ^ 3 := by nlinarith [Nat.zero_le X]
      _ ≤ (s + 1) * (X + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have hSCubeLeN : s * (X * X * X) ≤ N := by
    rw [hN]
    apply Nat.mul_le_mul (Nat.le_succ s)
    calc X * X * X = X ^ 3 := by ring
      _ ≤ (X + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hCoeffsBounded : ∀ i, |B i| ≤ N ∧ ∀ k, |A i k| ≤ N := by
    rintro ⟨a, ha⟩
    constructor
    · have hS1 : |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ ∑ i : m, ∑ j : n, (X : ℝ) * X := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        have hai : |(a i j : ℝ)| ≤ (X : ℝ) := by exact_mod_cast hab a ha i j
        exact mul_le_mul hai (hx i j) (abs_nonneg _) (Nat.cast_nonneg _)
      have hS2 : ∑ i : m, ∑ j : n, (X : ℝ) * X = (s : ℝ) * (X * X) := by
        simp [Finset.sum_const, hs]; ring
      have hR : |(Z a ha : ℝ)| ≤ (N : ℝ) := by
        rw [← hScaledSum5 a ha, abs_mul, Nat.abs_cast]
        have hE : (E a ha : ℝ) ≤ X := by exact_mod_cast hELeX a ha
        calc (E a ha : ℝ) * |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ (X : ℝ) * ((s : ℝ) * (X * X)) := by
              rw [← hS2]; exact mul_le_mul hE hS1 (abs_nonneg _) (Nat.cast_nonneg _)
          _ = ((s * (X * X * X) : ℕ) : ℝ) := by push_cast; ring
          _ ≤ N := by exact_mod_cast hSCubeLeN
      exact_mod_cast hR
    · intro k
      simp only [A, abs_mul, Nat.abs_cast]
      have h1 : (E a ha : ℤ) ≤ X := by exact_mod_cast hELeX a ha
      have h2 := hab a ha k.1 k.2
      calc (E a ha : ℤ) * |a k.1 k.2| ≤ (X : ℤ) * X :=
            mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
        _ ≤ N := by exact_mod_cast hXXLeN
  obtain ⟨solutionSet, hSolution⟩ := he 𝒮 N A B hCoeffsBounded
  obtain ⟨q, z', hqNeZero6, hq, hZBound, hz'⟩ := hSolution ⟨fun k => (x k.1 k.2).re, by
    rintro ⟨a, ha⟩
    simp only [A, B, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast]
    rw [← hScaledSum5 a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring⟩
  let U : Submodule ℚ (Matrix m n ℚ) :=
    { carrier := {w | ∀ a ∈ 𝒮, ∑ i, ∑ j, (a i j : ℚ) * w i j = 0}
      add_mem' := by
        intro u v hu hWitness a ha
        simp [mul_add, Finset.sum_add_distrib, hu a ha, hWitness a ha]
      zero_mem' := by
        intro a ha
        simp
      smul_mem' := by
        intro c u hu a ha
        have h := hu a ha
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : ℚ) * (c * u i j) = c * ∑ i, ∑ j, (a i j : ℚ) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [h, mul_zero] }
  have hIntPowLe : ((N : ℤ) + 2) ^ e ≤ ((X : ℤ) + 2) ^ ((s + 4) * e) := by exact_mod_cast hNX
  have hUBound : MixedShimura2.SpannedByBounded U ((X + 2) ^ ((s + 4) * e)) := by
    intro w hw
    let φ : (m × n → ℚ) →ₗ[ℚ] Matrix m n ℚ :=
      { toFun := fun y => Matrix.of fun i j => y (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hw' : (fun k : m × n => w k.1 k.2) ∈ Submodule.span ℚ
        {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧
          y = fun k => (z k : ℚ)} := by
      apply solutionSet
      rintro ⟨a, ha⟩
      have h : ∑ i, ∑ j, (a i j : ℚ) * w i j = 0 := hw a ha
      simp only [A, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast, mul_assoc, ← Finset.mul_sum, h,
        mul_zero]
    have hφ : φ (fun k : m × n => w k.1 k.2) = w := by ext i j; rfl
    have h2 := Submodule.mem_map_of_mem (f := φ) hw'
    rw [← Submodule.span_image, hφ] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨y, ⟨z, hzb, hZCondition, rfl⟩, rfl⟩
    refine ⟨?_, Matrix.of fun i j => z (i, j), ?_, ?_⟩
    · intro a ha
      have h := hZCondition ⟨a, ha⟩
      simp only [A, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] at h
      have h' := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (hEPos4 a ha).ne')
      have h'' := congrArg (Int.cast : ℤ → ℚ) h'
      push_cast at h''
      exact h''
    · intro i j
      have := hzb (i, j)
      simp only [Matrix.of_apply]
      push_cast
      exact this.trans hIntPowLe
    · ext i j
      rfl
  refine ⟨q, fun i j => -z' (i, j), U, hqNeZero6, hq.trans hNX, ?_, hUBound, fun w => Iff.rfl, ?_, ?_⟩
  · intro i j
    rw [abs_neg]
    exact (hZBound (i, j)).trans hIntPowLe
  · intro a ha
    have h1 := hSumEq33 a ha
    have h2 := congrArg (Int.cast : ℤ → ℂ) (hz' ⟨a, ha⟩)
    simp only [A, B, Fintype.sum_prod_type] at h2
    push_cast at h2
    have hE : (E a ha : ℂ) ≠ 0 := by exact_mod_cast (hEPos4 a ha).ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hqNeZero6.ne'
    set S1 := ∑ i, ∑ j, (a i j : ℂ) * x i j with hS1
    set weightedSum := ∑ i, ∑ j, (a i j : ℂ) * (z' (i, j) : ℂ) with hS2
    have h2' : (E a ha : ℂ) * weightedSum = q * Z a ha := by
      rw [← h2, hS2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsplit : ∑ i, ∑ j, (a i j : ℂ) * (x i j + ((-z' (i, j) : ℤ) : ℂ) / (q : ℂ)) = S1 - weightedSum / q := by
      rw [hS1, hS2, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsplit]
    have key : (E a ha : ℂ) * (S1 - weightedSum / q) = 0 := by
      rw [mul_sub, ← mul_div_assoc, h1, h2']
      field_simp
      ring
    exact (mul_eq_zero.mp key).resolve_left hE
  · intro K _ _ w
    constructor
    · intro hw a ha
      refine Submodule.span_induction (p := fun w _ => ∑ i, ∑ j, (a i j : K) * w i j = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, rfl⟩
        have h : ∑ i, ∑ j, (a i j : ℚ) * u i j = 0 := hu a ha
        have h' := congrArg (Rat.cast : ℚ → K) h
        push_cast at h'
        simpa [Matrix.map_apply] using h'
      · simp
      · intro u v _ _ hu hWitness
        simp [mul_add, Finset.sum_add_distrib, hu, hWitness]
      · intro c u _ hu
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : K) * (c * u i j) = c * ∑ i, ∑ j, (a i j : K) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [hu, mul_zero]
    · intro hw
      classical
      let b := Module.Basis.ofVectorSpace ℚ K
      let T : Finset (Module.Basis.ofVectorSpaceIndex ℚ K) :=
        Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (b.repr (w i j)).support
      have hrep : ∀ i j, w i j = ∑ l ∈ T, b l * ((b.repr (w i j) l : ℚ) : K) := by
        intro i j
        have hsub : (b.repr (w i j)).support ⊆ T := by
          intro l hl
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hl⟩⟩
        conv_lhs => rw [← b.linearCombination_repr (w i j)]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun l (c : ℚ) => c • b l) (fun l _ => zero_smul ℚ _)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Rat.smul_def, mul_comm]
      let v : Module.Basis.ofVectorSpaceIndex ℚ K → Matrix m n ℚ := fun l => Matrix.of fun i j => b.repr (w i j) l
      have hWitness : ∀ l, v l ∈ U := by
        intro l a ha
        have h0 : ∑ i, ∑ j, (a i j : ℚ) • w i j = 0 := by
          rw [← hw a ha]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Rat.smul_def]
          push_cast
          rfl
        have h1 := congrArg (fun y => b.repr y l) h0
        simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
          map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
        simpa [v] using h1
      have hWEqSum : w = ∑ l ∈ T, b l • (v l).map (Rat.cast : ℚ → K) := by
        ext i j
        rw [hrep i j, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [v]
      rw [hWEqSum]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v l, hWitness l, rfl⟩)
end MixedShimura2.EffectiveSiegelBounds
end
section
namespace MixedShimura2.MixedArithmeticBoundsProof
open Matrix MixedShimura2 MixedShimura2.MixedArithmeticBounds MixedShimura2.SymmetricPairingLemmas Siegel2
theorem hCOneNe (hLocalUnif : Siegel2.LocalUniformization) (hA : MixedShimura2.MixedArithmeticBounds.LinearRelationApproximation) : MixedShimura2.MixedArithmeticBounds.BoundedRationalTranslationDecomposition := by
  intro g r m R₀ hB₀ β β' hCardProdLe
  obtain ⟨c, heBound7, hc⟩ := hA (SymplecticIndex g) (Fin r) _ (hB₀.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  rw [GrowthBounds.E_comp] at heBound7
  refine ⟨(m * r + 3 + 2 + m) * c, (GrowthBounds.le_E_succ_of_Le (k := 4) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), fun τ hτ v ψ D X hWitness hψ hE hR => ?_⟩
  clear β β' heBound7 hCardProdLe hB₀
  have hScaledSum5 := fun b => combinedForm_real_eq ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (intToRat (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR hScaledSum5
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : SymplecticIndex g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, hQBound, hZBound2, hNeg, hSquare, hElimination, hUSpec⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = combinedCoeffMatrix ψ D b i} (local_rules v) (fun i j => (hWitness i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨b1, e, a, e0, e1, e2⟩ := hb
      have hELeX2 : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (abs_coeffMatrix_le ψ D b i (fun p => by exact_mod_cast b1 p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((combinedCoeffMatrix ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [sum_coeffMatrix_eq_form, hScaledSum5, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [local_rules, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (scaled_quadratic_le_shifted_pow_mul _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, combinedLinearForm ψ D b w i = 0 := fun w => (hSquare w).trans
    ⟨fun h b hb i => (sum_coeffMatrix_eq_form ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (sum_coeffMatrix_eq_form ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, hQBound.trans hb, fun i j => (hZBound2 i j).trans (by exact_mod_cast hb), row_span_bound_mono2 hNeg hb, fun a ha w hw => ?_,
    (hUSpec ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (hLocalUnif g).2.2.2.1 (Set.range fun l => intToRat (ψ l))
    have h3 := (h1 a).1 (((hLocalUnif g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -hcLe2 τ * toR (intToRat (ψ l)) = toR (intToRat (ψ l)) * -hcLe2 τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [combinedForm_mul_commuting ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := hElimination a ha
    have h2 : ∀ i j, (v + realMatrix (hqFixed q z)) i j = v i j + z i j / q := fun i j => by
      simp [realMatrix, hqFixed, div_eq_inv_mul]
    simp only [local_rules, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, hNCondition, n, hn⟩ := exists_common_denominator37 fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := exists_common_denominator37 fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (hScaledSum5 n i).symm.trans (combinedForm_eq_scaled ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, combinedLinearForm ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [combinedLinearForm]
      | add _ _ _ _ p p' => rw [combinedForm_add, p, p', add_zero]
      | smul _ _ _ p => rw [combinedForm_smul, p, mul_zero]
    have h3 := h2 _ hs
    rw [combinedForm_smul, combinedForm_eq_scaled ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 hNCondition.ne') (Nat.cast_ne_zero.2 P0))
end MixedShimura2.MixedArithmeticBoundsProof
end
section
namespace MixedShimura2.SymmetricPairingLemmas
open Matrix MixedShimura2 MixedShimura2.MixedArithmeticBounds Siegel2
open MixedShimura2.Special2 (depth4)
theorem hCTwoNe (hA : MixedShimura2.MixedArithmeticBounds.LinearRelationApproximation) : MixedShimura2.MixedArithmeticBounds.BoundedTraceAnnihilatorDecomposition := by
  intro g r R₀ hB₀ β β'
  obtain ⟨boundExponent, heBound7, hMatrixSolution⟩ := hA (Fin r) (Fin r) _ (hB₀.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  rw [GrowthBounds.E_comp] at heBound7
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (SymplecticIndex g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * boundExponent) * boundExponent + k₁ * boundExponent := ⟨_, rfl⟩
  refine ⟨c, GrowthBounds.le_E_succ_of_Le (k := 4) hB₀ (by rw [hc, hk₁, hm₀]; repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)), ?_⟩
  clear β β' heBound7 hB₀
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have hOneLeXOne : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : MixedShimura2.IsPowerProductForm g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = integralSymplecticBracket B B') ∨
      ∃ i j, a = skewMatrixUnit i j}
  have hEntriesLeXOne : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have hJEntriesLeOne : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := abs_J_le_one
      have h1 := abs_matrix_mul_apply_le2 (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (abs_matrix_mul_apply_le2 B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) hJEntriesLeOne) hB i j
      have h2 := abs_matrix_mul_apply_le2 (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (abs_matrix_mul_apply_le2 Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) hJEntriesLeOne) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, integralSymplecticBracket, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact abs_antisymmElem_le i' j' i j (by exact_mod_cast hOneLeXOne)
  obtain ⟨-, -, W, -, -, -, hWBound, hW, -, -⟩ := hMatrixSolution X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨hEntriesLeXOne a ha, 1, 0, one_pos, hOneLeXOne, by simp⟩
  have hWMemImpliesCondition : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → IsSymmetricTraceAnnihilator χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (skewMatrixUnit i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_antisymmElem_mul] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : MixedShimura2.IsPowerProductForm g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : MixedShimura2.IsPowerProductForm g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * scaledBoxBudget w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← intAntisymmPairing_cast, trace_symm_mul_eq_sum_entries_mul _ hsym]
      have h := hχ' (integralSymplecticBracket B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => trace_pairing_zero_on_span _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, hChiSpec⟩ := weightedColumnBlocks W hWBound
  have hChiSymm : ∀ l, (χ l).IsSymm := fun l => (hWMemImpliesCondition _ (hχ l).1).1
  have hXOnePowLe : (X₁ + 2) ^ boundExponent ≤ (X + 2) ^ (k₁ * boundExponent) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ boundExponent
    rw [hX₁, hk₁]; exact twice_square_product_le_shifted_pow m₀ X
  refine ⟨χ, fun l => ⟨hWMemImpliesCondition _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ boundExponent ≤ (X + 2) ^ c :=
      hXOnePowLe.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ boundExponent : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn hNLeY hs hXY hsY hSystemCondition
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ boundExponent := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have hOneLeXTwo : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have hYLeXTwo : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = skewMatrixUnit i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := abs_sum_smul_le b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact abs_antisymmElem_le i' j' i j (by exact_mod_cast hOneLeXTwo)
  have hDenominatorExists : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, hEntry8, hSmulEq10⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have hELeY : e ≤ Y := by exact_mod_cast hEntry8
        calc e * n ≤ Y * Y := Nat.mul_le_mul hELeY hNLeY
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun hSmulEq10 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [sum_linear, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [trace_symm_mul_eq_sum_entries_mul _ (hChiSymm l)]
        ring
    · exact ⟨1, 0, one_pos, hOneLeXTwo, by rw [sum_antisymmElem_mul, isSymm_apply_symm hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, hLBound, hL, hSolutionRelation, hK⟩ := hMatrixSolution X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast hYLeXTwo)) (fun A hA => ⟨hS A hA, hDenominatorExists A hA⟩)
  have hXTwoPowLe : (X₂ + 2) ^ boundExponent ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have hNOneLePow : N₁ ≤ (Y + 2) ^ (k₁ * boundExponent) := by
      rw [hN₁]; exact hXOnePowLe.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * boundExponent) := by
      rw [pow_add, hX₂]
      exact (mixed_quadratic_le_shifted_pow_mul (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl hNOneLePow)
    calc (X₂ + 2) ^ boundExponent ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * boundExponent)) ^ boundExponent := Nat.pow_le_pow_left h1 boundExponent
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * boundExponent) * boundExponent) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have hqNeZero6 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hZSymm : ∀ i j, z j i = z i j := by
    intro i j
    have h := hSolutionRelation (skewMatrixUnit i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (sum_antisymmElem_mul (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [isSymm_apply_symm hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' hqNeZero6] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans hXTwoPowLe, fun i j => (hzb i j).trans (by exact_mod_cast hXTwoPowLe),
    row_span_bound_mono2 hLBound hXTwoPowLe, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [hqFixed, Matrix.smul_apply, Matrix.map_apply, hZSymm i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (skewMatrixUnit i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_antisymmElem_mul] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [sum_linear]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← trace_symm_mul_eq_sum_entries_mul _ (hChiSymm l), (hWMemImpliesCondition _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [sum_antisymmElem_mul, isSymm_apply_symm (symplectic_bracket_is_symm w w') i j, sub_self]
  · have hSumEntryEq : ∀ i j, (s + local_rules (realMatrix (hqFixed q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [local_rules, realMatrix, hqFixed, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [hSumEntryEq]
    exact hSolutionRelation a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← intAntisymmPairing_cast, trace_symm_mul_eq_sum_entries_mul _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [sum_antisymmElem_mul]; simp only [Matrix.map_apply]; rw [isSymm_apply_symm hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hChiSpec hW')
    obtain ⟨N, hN, m, hm⟩ := exists_common_positive_denominator t
    have hCombinationEntryEq : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have hCastCombinationEntryEq : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hCombinationEntryEq i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => trace_symm_mul_eq_sum_entries_mul _ (hChiSymm l) s
      simp only [e1]
      rw [← sum_linear m χ s, ← hβ, trace_symm_mul_eq_sum_entries_mul _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hCastCombinationEntryEq ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := hSystemCondition m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, hEntry8, hSmulEq10⟩ := hx
          rw [← sum_linear x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, hEntry8, hSmulEq10⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← sum_linear m χ S'] at hz
    simp only [hCastCombinationEntryEq ℚ] at hz
    rw [trace_symm_mul_eq_sum_entries_mul _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
end MixedShimura2.SymmetricPairingLemmas
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Siegel2
theorem kernel_spanned_by_small_vectors (exists_uniform_linear_system_bound : PointedDifferentialAlgebra.EffectiveIntegerLinearSolutions) (κ : Type) [Fintype κ] (k : ℕ) {R₀ : ℕ} (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀)
    (β : Fintype.card κ ≤ R₀) (β' : k ≤ R₀) : ∃ c, c ≤ GrowthBounds.E 2 R₀ ∧ ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), IntBoundedEntries X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, heBound7, he⟩ := exists_uniform_linear_system_bound κ R₀ hB₀ β
  refine ⟨(k + 2) * e, (GrowthBounds.le_E_succ_of_Le (k := 1) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), fun ε X A hA x hx => ?_⟩
  clear β β' heBound7 hB₀
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have h6 : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
theorem symplectic_stabilizer_small_span (exists_uniform_linear_system_bound : PointedDifferentialAlgebra.EffectiveIntegerLinearSolutions) (g r : ℕ) {R₀ : ℕ} (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀)
    (hgLe7 : g ≤ R₀) (β' : r ≤ R₀) : ∃ c, c ≤ GrowthBounds.E 4 R₀ ∧ ∀ (𝔩 : Submodule ℚ (MatrixFamily g ℚ)) (U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (X : ℕ),
    SpannedByBounded 𝔩 X → SpannedByBounded U X → ∀ a ∈ 𝔩, IsInfinitesimallySymplectic a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ IsInfinitesimallySymplectic a ∧ ∀ w ∈ U, a * w ∈ U) ∧ IntBoundedEntries X c a} := by
  obtain ⟨c, heBound7, hc⟩ := kernel_spanned_by_small_vectors exists_uniform_linear_system_bound (Fin (Module.finrank ℚ (MatrixFamily g ℚ)) ⊕
    Fin (Module.finrank ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) × Fin (Module.finrank ℚ (MixedShimura2.IsPowerProductForm g r ℚ))) (Fintype.card (SymplecticIndex g) + 3) (hB₀.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  rw [GrowthBounds.E_comp] at heBound7
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (MatrixFamily g ℚ))) + (c + 1), (GrowthBounds.le_E_succ_of_Le (k := 3) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  clear hgLe7 β' heBound7 hB₀
  obtain ⟨β, hβ, hβ'⟩ := exists_bounded_spanning_family2 h1
  obtain ⟨ω, hω, hOmegaSpec⟩ := exists_bounded_spanning_family2 h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => hOmegaSpec _ (h4 _ (hω j).1)
  have hA := normalizerSystem_mulVec_eq_zero_iff β ω
  refine map_span_mem_of_affine _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (normalizerSystem β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, h6⟩
    obtain ⟨h7, hTwoLeCube⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, IntBoundedEntries.sum2 fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := hOmegaSpec w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← hTwoLeCube]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, hUMem9, e⟩ := h6 (.inl i)
      exact e ▸ IntBoundedEntries.smul hUMem9 (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.translateWitt.mul (IntBoundedEntries.J g)).add ((IntBoundedEntries.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact IntBoundedEntries.holds_zero p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.neg2.mono (by omega) _ _, IntBoundedEntries.holds_zero p q]
theorem effective_normal_form_proof (exists_uniform_linear_system_bound : PointedDifferentialAlgebra.EffectiveIntegerLinearSolutions) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) : LieAlgebraGeneratorBounds := by
  intro g r R₀ hB₀ β β'
  obtain ⟨c, heBound7, hc⟩ := symplectic_stabilizer_small_span exists_uniform_linear_system_bound g r hB₀ β β'
  refine ⟨Fintype.card (SymplecticIndex (g + r)) + (Fintype.card (SymplecticIndex (g + r)) + (2 * Fintype.card (SymplecticIndex g) + 7 + (Fintype.card (SymplecticIndex g) + c + 1)) +
    (2 * Fintype.card (SymplecticIndex g) + 7)), (GrowthBounds.le_E_succ_of_Le (k := 4) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 h6 h7 hTwoLeCube hUMem9 hAdditionalCondition _ h A hA => ?_⟩
  clear β β' heBound7 hB₀
  have g1 := IntBoundedEntries.group_compatibility_of_lifts h5 h6 h7 hTwoLeCube hUMem9 hAdditionalCondition
  have g2 := IntBoundedEntries.group_compatibility_of_lifts (v := -v₀) (s := -s₀) h5 h6 h7 hTwoLeCube (by simpa using hUMem9) (by simpa using hAdditionalCondition)
  have e1 : jacobiBlockMatrix 1 (hqFixed q v₀) (hqFixed q' s₀) * jacobiBlockMatrix 1 (hqFixed q (-v₀)) (hqFixed q' (-s₀)) = 1 := by
    rw [(((rho_inv_mul_rho g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((rho_inv_mul_rho g r).1 ℚ).2.1]
    simp [ratQuotient_neg, scaledBoxBudget]
  rw [inv_eq_right_inv e1] at h
  generalize jacobiBlockMatrix 1 (hqFixed q v₀) (hqFixed q' s₀) = G at *
  generalize jacobiBlockMatrix 1 (hqFixed q (-v₀)) (hqFixed q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (MatrixFamily (g + r) ℚ)) = W
  clear h5 h6 h7 hTwoLeCube hUMem9 hAdditionalCondition exists_uniform_linear_system_bound rho_inv_mul_rho
  have lin : ∀ (t t' u : ℚ) a a' (v v' : MixedShimura2.IsPowerProductForm g r ℚ) S S', G' * toSubmodule2 t a v S * G + u • (G' * toSubmodule2 t' a' v' S' * G) =
      G' * toSubmodule2 (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : MatrixFamily g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ IsInfinitesimallySymplectic a ∧ ∀ w ∈ U, a * w ∈ U) → IntBoundedEntries X c a → IntBoundedEntries X 1 v →
      IntBoundedEntries X 1 S → G' * toSubmodule2 (t : ℚ) a v S * G ∈ W := fun t a v hWitness S hS ht ha b1 hVBound hSBound => by
    have hScaledMatrixBound : IntBoundedEntries X (Fintype.card (SymplecticIndex g) + c + 1) ((1 : ℚ) • toSubmodule2 (t : ℚ) a v S) := by
      refine IntBoundedEntries.matrixBlock 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [b1.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), hVBound.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (hVBound.translateWitt.mul (IntBoundedEntries.J g)).neg2.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), hSBound.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (IntBoundedEntries.smul (a := 0) ht IntBoundedEntries.one2).neg2.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (IntBoundedEntries.smul (a := 0) ht IntBoundedEntries.one2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B hIntEntries hProdEq24 using (g2.mul hScaledMatrixBound).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at hProdEq24
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, hWitness, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast hIntEntries i j, Matrix.ext hProdEq24⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : MatrixFamily g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ IsInfinitesimallySymplectic (0 : MatrixFamily g ℚ) ∧ ∀ w ∈ U, (0 : MatrixFamily g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [IsInfinitesimallySymplectic], fun w _ => by simp⟩
  obtain ⟨t, a, v, hWitness, S, hS, e, p1, ⟨b, hb, p2⟩, hRepresentation⟩ := (h A).1 hA
  have hAMap := map_span_mem_of_affine W (fun a => G' * toSubmodule2 0 a (0 : MixedShimura2.IsPowerProductForm g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 IntBoundedEntries.holds_zero IntBoundedEntries.holds_zero) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 hRepresentation)
  have hVMap := map_span_mem_of_affine W (fun v => G' * toSubmodule2 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 IntBoundedEntries.holds_zero (IntBoundedEntries.int hB) IntBoundedEntries.holds_zero) v (h3 hWitness)
  have hSMap := map_span_mem_of_affine W (fun S => G' * toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 IntBoundedEntries.holds_zero IntBoundedEntries.holds_zero (IntBoundedEntries.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem hAMap (W.smul_mem 1 hVMap)) (W.smul_mem 1 hSMap))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 IntBoundedEntries.holds_zero IntBoundedEntries.holds_zero IntBoundedEntries.holds_zero))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this
end MixedShimura2.MixedArithmeticBounds
end
