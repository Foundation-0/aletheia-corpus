/- Reading edition
Packages hypotheses for four-point height data attached to a coprime triple with a + b =
c, derives nonvanishing, coprimality and integrality facts, and states a degree estimate
along the direction (1, −1).
-/

module

public import P.Auxiliary.D.DisjointPrimeEvaluationEstimatesPart2
public import P.Auxiliary.S.SymmetricPowerMatricesAndBranchSpaces
public import P.Auxiliary.I.IntegerStepCodimensionProfiles

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open MetricCone ArithmeticModel Matrix
variable {A : ArithmeticModel}

theorem exists_integral_data_of_primitive {k : ℕ} (E : LocalModels.Data2 A.M k) (fin : ∀ v, A.isFiniteBasic (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (hPrimitiveRows : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : IntegralSupportData A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose s t hst using prim
  let intMat : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -t v, s v]
  have one : ∀ v, (intMat v).det = 1 := fun v => by
    rw [Matrix.det_fin_two_of]; linear_combination hst v
  have row : ∀ v j, intMatrixCast ℚ (intMat v) 0 j = E.g v 0 j := fun v j => by
    rw [hPrimitiveRows v]; fin_cases j <;> rfl
  have hMatDetNeZero : ∀ v, (intMatrixCast ℚ (intMat v)).det ≠ 0 := fun v => by
    rw [intMatrixCast, ← Int.cast_det, one]; simp
  refine ⟨⟨⟨fun v => intMatrixCast ℚ (intMat v), hMatDetNeZero, fun v w hvw => by simpa only [row] using E.pairwise_first_rows_independent hvw,
    E.z, E.R, E.int⟩, intMat, fun _ => rfl, one, fin, _, fun v =>
      Finset.le_sup (f := fun v => matrixHeight (intMat v)) (Finset.mem_univ v)⟩,
    fun v => funext (row v), rfl, rfl, fun v p => by simp [IntegralSupportData.u, intMat]⟩

structure FourPointHypotheses (a b c : ℕ) (E : LocalModels.Data2 A.M 4) (R₀ R₁ : ℕ) (ν : LocalPointData A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  wittAdditionPullback : Nat.Coprime a b
  one_le_left_radius : 1 ≤ R₀
  one_le_right_radius : 1 ≤ R₁
  fin : ∀ v, A.isFiniteBasic (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  g_zero_eq : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace FourPointHypotheses
variable {a b c : ℕ} {E : LocalModels.Data2 A.M 4} {R₀ R₁ : ℕ} {ν : LocalPointData A} (h : FourPointHypotheses a b c E R₀ R₁ ν)
include h

theorem degree2 : E.degree2 = 3 * R₀ + R₁ := by
  simp [LocalModels.Data2.degree2, h.range, Fin.sum_univ_four]; omega

theorem a_ne_zero2 : a ≠ 0 := by have := h.a_pos; omega

theorem b_ne_zero : b ≠ 0 := by have := h.a_pos; have := h.le; omega

theorem c_ne_zero : c ≠ 0 := by have := h.a_pos; have := h.add; omega

theorem coprime_a_c : Nat.Coprime a c := by
  rw [← h.add, Nat.coprime_self_add_right]; exact h.wittAdditionPullback

theorem coprime_b_c : Nat.Coprime b c := by
  rw [← h.add, Nat.coprime_add_self_right]; exact h.wittAdditionPullback.symm

theorem fourth_boundedBy : LocalModels.IsIntegerStep (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : LocalModels.IsIntegerStep (E.z v.castSucc) R₀ := by
  have hIntCastSucc := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using hIntCastSucc

theorem primeFactors_disjoint_support {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (hUPos : u ≠ 0) :
    Disjoint (primeDivisors u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν => h.off ℓ hν (((mem_primeDivisors hUPos).1 hℓ).trans hu)

theorem one_neg_one_off_support : E.IsAdapted (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have hc : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.c_ne_zero
  rw [LocalModels.Data2.ratio_scalar_descends, congrFun h.g_zero_eq v]
  fin_cases v <;> simp; linarith

theorem four_point_height_bound (d : DegreeTheory A) {C : ℝ} (hC : d.DisjointPrimeEvaluationBound C) :
    d.adjustedDegree2 ν (E.sectionSubmodule (2 * E.degree2)) +
        Real.log c * ((E.degree2 + ∑ v, (E.z v).mean2) * (R₁ - (E.z 3).mean2)) ≤
      -d.adjustedD ν (E.eval2 (1, -1)) + Real.log c * norm2 (E.z 3).center2 * norm2 (E.eval2 (1, -1)).center2 +
        Real.log 2 * (R₁ * E.degree2) + C * E.degree2 ^ 2 * Real.log (2 * E.degree2) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.c_ne_zero
  have hu0 : a + c ≠ 0 := by have := h.c_ne_zero; omega
  obtain ⟨E', hg, hz, hR, hu⟩ :=
    exists_integral_data_of_primitive E h.fin ![(1, 0), (-1, 1), (0, 1), ((c : ℤ), -(a : ℤ))]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime_a_c.symm).neg_right])
    (fun v => by rw [congrFun h.g_zero_eq v]; fin_cases v <;> simp)
  have hoff := h.one_neg_one_off_support
  obtain ⟨hTransferLeft, hTransferRight⟩ := adapted_eval_eq_of_first_rows_eq (D' := E'.toData2) hg hz hR hoff
  have hTransferRadius := sections_eq_of_first_rows_eq (D' := E'.toData2) hg hz hR (2 * E.degree2)
  have hTotalRadiusEq : E'.degree2 = E.degree2 := by simp only [LocalModels.Data2.degree2, hR]
  have hq : intPairToRat (1, -1) = (1, -1) := by simp [intPairToRat]
  have hHtOneNegOne : ht ((1 : ℤ), (-1 : ℤ)) = 0 := by simp [ht]
  let P : Fin 4 → Finset Nat.Primes := ![∅, ∅, ∅, primeDivisors (a + c)]
  have hPDisjoint : Pairwise fun v w => Disjoint (P v) (P w) := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp [P] at hvw ⊢
  have hdisj : ∀ v, Disjoint (P v) ν.supp := by
    intro v
    fin_cases v <;> first
      | exact Finset.disjoint_empty_left _
      | exact h.primeFactors_disjoint_support (dvd_mul_left _ _) hu0
  have key := (hC E' (1, -1) ν P isCoprime_one_left (by rw [hq]; exact hTransferLeft) hPDisjoint hdisj).1
  rw [hq, hTransferRight, hTotalRadiusEq, hTransferRadius, hz, hR, hHtOneNegOne, zero_mul, add_zero] at key
  set y := E.eval2 ((1 : ℚ), (-1 : ℚ)) with hy
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by rw [hu]; simp; omega
  have hERThreeEq : E.R 3 = R₁ := by rw [h.range]; rfl
  have hEmptyZero : ∀ u, primeLogWeight ∅ u = 0 := fun _ => Finset.sum_empty
  have hPrimeLogWeightEq : primeLogWeight (primeDivisors (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simp only [primeLogWeight, ← sum_log_padicVal_eq_log hu0, mul_comm]
  simp only [Fin.sum_univ_four, P, Matrix.cons_val, hu3, hPrimeLogWeightEq, hERThreeEq, hEmptyZero, Finset.sum_empty,
    mul_zero, zero_add, ← sum_local_defect_eq hu0] at key
  have hyTotalRadius : LocalModels.IsIntegerStep y E.degree2 := by rw [hy, ← E.supportFiltration_eval_of_adapted hoff]; exact E.supportFiltration_eval_boundedBy hoff.1
  have hyFirstMoment : y.mean2 = ∑ v, (E.z v).mean2 := by
    rw [hy, ← E.supportFiltration_eval_of_adapted hoff]; exact E.supportFiltration_degree_eq_sum hoff.1
  have hP : 0 ≤ ((E.degree2 : ℝ) + y.mean2) * ((R₁ : ℝ) - (E.z 3).mean2) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_degree_le hyTotalRadius)).1])
      (by linarith [(abs_le.1 (abs_degree_le h.fourth_boundedBy)).2])
  have hG := (abs_le.1 (abs_valuationPairing_le (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at hG
  have hN : 0 ≤ norm2 (E.z 3).center2 * norm2 y.center2 := mul_nonneg (normOf_nonneg _) (normOf_nonneg _)
  have hLogCLeLogAdd : Real.log c ≤ Real.log (a + c : ℕ) :=
    Real.log_le_log hc (by exact_mod_cast (show c ≤ a + c by omega))
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.le; have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  rw [← hyFirstMoment]
  linarith [mul_le_mul_of_nonneg_right hLogCLeLogAdd hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (norm_truncation_le h.fourth_boundedBy) (norm_truncation_le hyTotalRadius) (normOf_nonneg _)
      (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)]

end FourPointHypotheses
end FourPointHeights
end AuxiliaryTheory
