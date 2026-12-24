/- Reading edition
Proves the presentation matrix is triangular with nonzero diagonal, hence invertible,
preserves cell closures, and factors the flagged matrix with bounded quotient entries,
identifying the rounded subspace as an image.
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Zeta.T.TorusConjugateMatrixBounds
public import P.Zeta.P.PolynomialHouseSpanBounds
public import P.ZeroEstimates.S.ShiftedSubmoduleSlicesAndEvalRow
public import P.ZeroEstimates.C.CoordinateSplittingDegreeBounds
public import P.Auxiliary.B.BlockProductsAndDimension

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

namespace TriangularPresentation

variable {h} {k : ℕ}

theorem coeff_zero_shiftedHeight (E : h.ExpansionData k) : (linearFactorProduct2 E).coeff 0 = ∏ v, E.mappedLift v 0 1 := by
  simp [linearFactorProduct2, shiftOverlap, LocalModels.linearForm, coeff_zero_prod]

theorem coeff_zero_shiftedHeight_ne_zero (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) :
    algebraMap (𝓞 L) L ((linearFactorProduct2 E).coeff 0) ≠ 0 := by
  rw [coeff_zero_shiftedHeight, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have hAtV := h₀.2 v
  simp only [LocalModels.Data2.ratio_scalar_descends, mul_zero, mul_one, zero_add] at hAtV
  rw [E.cast v] at hAtV
  simpa only [toF, Matrix.map_apply] using hAtV

theorem presentation_upper_eq_zero (E : h.ExpansionData k) (b : ℕ) {r m : Fin (expansionSize k b)} (hrm : r < m) : productPowerCoeffMatrix E b r m = 0 := by
  simp only [productPowerCoeffMatrix, coeff_mul_X_pow']
  rw [if_neg (not_le.mpr (Fin.lt_def.mp hrm))]

theorem presentation_diag_eq (E : h.ExpansionData k) (b : ℕ) (m : Fin (expansionSize k b)) :
    productPowerCoeffMatrix E b m m = (linearFactorProduct2 E).coeff 0 ^ ((expansionSize k b - 1 - m) / k) := by
  simp only [productPowerCoeffMatrix, coeff_mul_X_pow', le_refl, if_true, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]

theorem presentation_cast_upper_eq_zero (E : h.ExpansionData k) (b : ℕ) {r m : Fin (expansionSize k b)} (hrm : r < m) :
    (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) r m = 0 := by
  simp only [toF, Matrix.map_apply, presentation_upper_eq_zero E b hrm, map_zero]

theorem presentation_cast_diag_ne_zero (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (b : ℕ) (m : Fin (expansionSize k b)) :
    (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) m m ≠ 0 := by
  simp only [toF, Matrix.map_apply, presentation_diag_eq, map_pow]
  exact pow_ne_zero _ (coeff_zero_shiftedHeight_ne_zero E h₀)

theorem det_ne_zero_of_triangular {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) : B.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular B (by
    unfold Matrix.IsLowerTriangular Matrix.BlockTriangular
    intro i j hij
    exact hB i j hij)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

theorem action_triangular_eq_diag {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    {y : Fin r → h.W.M.W} {j : Fin r} (hy : ∀ m : Fin r, m < j → y m = 0) :
    AuxiliaryTheory.act2 h.W.M.W B y j = B j j • y j := by
  rw [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_eq_single j]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · rw [hy m hlt, _root_.smul_zero]
    · rw [hB j m hgt, _root_.zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem map_smul_of_ne_zero2 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (A : h.W.M.Sub ι) : SubmoduleModel.Sub.map (c • t) A = SubmoduleModel.Sub.map t A := by
  apply Subtype.ext
  ext y
  rw [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, A.1.smul_mem c hx, by rw [AuxiliaryTheory.arithmeticAction_smul_apply, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, A.1.smul_mem _ hx, ?_⟩
    rw [AuxiliaryTheory.arithmeticAction_smul_apply, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

theorem cellClosure_comap_triangular {r : ℕ} (B : Matrix (Fin r) (Fin r) L) (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (G : h.W.M.Sub (Fin r)) (i : ℕ) :
    CellComplex.cellClosure h i (SubmoduleModel.Sub.comap2 B G) = CellComplex.cellClosure h i G := by
  by_cases hi : i < r
  · apply Subtype.ext
    ext c
    constructor
    · intro hc
      rw [CellComplex.RangeEstimates.mem_cellClosure_iff hi] at hc
      obtain ⟨y, hy, h0, hyc⟩ := hc
      have key : (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) ∈ (CellComplex.cellClosure h i G).1 := by
        rw [CellComplex.RangeEstimates.mem_cellClosure_iff hi]
        refine ⟨AuxiliaryTheory.act2 h.W.M.W B y, SubmoduleModel.Sub.mem_comap2.mp hy, fun j hj => ?_, ?_⟩
        · rw [action_triangular_eq_diag hB (fun m hm => h0 m (lt_trans (Fin.lt_def.mp hm) hj)), h0 j hj, _root_.smul_zero]
        · rw [action_triangular_eq_diag hB (fun m hm => h0 m (Fin.lt_def.mp hm)), hyc]
      have e : c = (B ⟨i, hi⟩ ⟨i, hi⟩)⁻¹ • (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) := by
        funext u
        simp [_root_.smul_smul, inv_mul_cancel₀ (hd _)]
      rw [e]
      exact Submodule.smul_mem _ _ key
    · intro hc
      rw [CellComplex.RangeEstimates.mem_cellClosure_iff hi] at hc
      obtain ⟨g, hg, h0, hGSpec⟩ := hc
      have hg' : g ∈ ((SubmoduleModel.Sub.comap2 B G).map B).1 := by
        rw [AuxiliaryTheory.LocalModels.Truncation.map_comap_of_det_ne_zero (det_ne_zero_of_triangular hB hd)]
        exact hg
      obtain ⟨y, hy, hyg⟩ := SubmoduleModel.Sub.mem_map2.mp hg'
      have hy0 : ∀ n, ∀ j : Fin r, (j : ℕ) = n → n < i → y j = 0 := by
        intro n
        refine Nat.strong_induction_on n ?_
        intro n ih j hjn hn
        have hYZeroBeforeJ : ∀ m : Fin r, m < j → y m = 0 := fun m hm =>
          ih m (by rw [← hjn]; exact Fin.lt_def.mp hm) m rfl (by have := Fin.lt_def.mp hm; omega)
        have hj := action_triangular_eq_diag hB hYZeroBeforeJ
        rw [hyg, h0 j (by omega)] at hj
        exact (_root_.smul_eq_zero.mp hj.symm).resolve_left (hd j)
      have key : (fun _ : Unit => y ⟨i, hi⟩) ∈ (CellComplex.cellClosure h i (SubmoduleModel.Sub.comap2 B G)).1 := by
        rw [CellComplex.RangeEstimates.mem_cellClosure_iff hi]
        exact ⟨y, hy, fun j hj => hy0 _ j rfl hj, rfl⟩
      have hi' := action_triangular_eq_diag (j := ⟨i, hi⟩) hB (fun m hm => hy0 _ m rfl (Fin.lt_def.mp hm))
      rw [hyg, hGSpec] at hi'
      have e : c = B ⟨i, hi⟩ ⟨i, hi⟩ • (fun _ : Unit => y ⟨i, hi⟩) := by
        funext u
        simpa using hi'
      rw [e]
      exact Submodule.smul_mem _ _ key
  · have e : CellComplex.shiftComap h i (SubmoduleModel.Sub.comap2 B G) = CellComplex.shiftComap h i G := by
      apply Subtype.ext
      ext x
      have hx : x = 0 := funext fun j => absurd j.isLt (by omega)
      subst hx
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    unfold CellComplex.cellClosure
    rw [e]

theorem presentation_det_ne_zero (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (b : ℕ) :
    (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L).det ≠ 0 :=
  det_ne_zero_of_triangular (fun _ _ hij => presentation_cast_upper_eq_zero E b hij) (presentation_cast_diag_ne_zero E h₀ b)

theorem toF_mul_eq_smul_of_sum {κ μ ι : Type} [Fintype μ] (A : Matrix κ μ (𝓞 L)) (B : Matrix μ ι (𝓞 L)) (c : 𝓞 L)
    (P : Matrix κ ι (𝓞 L)) (hAB : ∀ i j, ∑ m, A i m * B m j = c * P i j) :
    (toF A * toF B : Matrix κ ι L) = algebraMap (𝓞 L) L c • toF P := by
  ext i j
  show ∑ m, (toF A : Matrix κ μ L) i m * (toF B : Matrix μ ι L) m j = (algebraMap (𝓞 L) L c • toF P) i j
  simp only [toF, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← map_mul, ← hAB i j, map_sum]
  simp only [map_mul]

end TriangularPresentation

theorem presentation_mulVec_injective {k : ℕ} (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (b : ℕ) :
    Function.Injective (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact TriangularPresentation.presentation_det_ne_zero E h₀ b

theorem cellClosure_rounded_eq_torus {k : ℕ} (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (z : Fin k → h.W.M.F) (b i : ℕ) :
    CellComplex.cellClosure h i (expansionComap h E z b) = CellComplex.cellClosure h i (indicatorWeight h E z b) := by
  unfold expansionComap
  exact TriangularPresentation.cellClosure_comap_triangular _ (fun _ _ hij => TriangularPresentation.presentation_cast_upper_eq_zero E b hij)
    (TriangularPresentation.presentation_cast_diag_ne_zero E h₀ b) _ i

theorem exists_presentation_quotient_bound (k H : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : h.ExpansionData k), E.H ≤ H → E.IsAdapted (0, 1) → ∀ b : ℕ,
    ∃ Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) (𝓞 L),
      (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) * toF Q = (((linearFactorProduct2 E).coeff 0 : 𝓞 L) : L) ^ expansionSize k b • toF (expansionCoeffMatrix E b) ∧
        ∀ r p, NumberField.house ((Q r p : 𝓞 L) : L) ≤ C ^ expansionSize k b := by
  obtain ⟨PrimePowerDegreeLevelOne, hHeightEqMax⟩ : ∃ PrimePowerDegreeLevelOne : ℝ, PrimePowerDegreeLevelOne = max 1 (H : ℝ) := ⟨_, rfl⟩
  have hOneLeH2 : 1 ≤ PrimePowerDegreeLevelOne := hHeightEqMax ▸ le_max_left _ _
  obtain ⟨K, hKDef⟩ : ∃ K : ℝ, K = PolynomialSpanBounds.linearFactorHouseBound PrimePowerDegreeLevelOne k := ⟨_, rfl⟩
  have hp : 0 ≤ (2 * PrimePowerDegreeLevelOne) ^ k := pow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := by
    rw [hKDef]
    unfold PolynomialSpanBounds.linearFactorHouseBound
    exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith) zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) hp))
  refine ⟨max 1 ((2 * PrimePowerDegreeLevelOne) ^ k) * max 1 K,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro E hEBound h₀ b
  by_cases hKOrBZero : k = 0 ∨ b = 0
  · have he : expansionSize k b = 0 := by
      rcases hKOrBZero with rfl | rfl <;> simp [expansionSize]
    refine ⟨0, ?_, fun r _ => absurd r.isLt (by omega)⟩
    ext r p
    exact absurd r.isLt (by omega)
  push_neg at hKOrBZero
  obtain ⟨hKNeZero, hBNeZero⟩ := hKOrBZero
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hKNeZero
  have he1 : 1 ≤ expansionSize k b :=
    Nat.mul_pos (Nat.mul_pos two_pos (Nat.pos_of_ne_zero hKNeZero)) (Nat.pos_of_ne_zero hBNeZero)
  have hLiftWeightLe : ∀ v i j, PolynomialSpanBounds.integerHouse2 (E.mappedLift v i j) ≤ PrimePowerDegreeLevelOne := fun v i j =>
    (E.bound v i j).trans ((Nat.cast_le.mpr hEBound).trans (hHeightEqMax ▸ le_max_right _ _))
  have hPolynomialEqProd : linearFactorProduct2 E = ∏ v ∈ Finset.univ, (C (E.mappedLift v 0 0) * X + C (E.mappedLift v 0 1)) := rfl
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  have hP : linearFactorProduct2 E = C ((linearFactorProduct2 E).coeff 0) +
      X * ∑ l ∈ Finset.range k, C ((linearFactorProduct2 E).coeff (l + 1)) * X ^ l := by
    refine PolynomialSpanBounds.eq_const_add_X_mul_coeff_sum ?_
    have := PolynomialSpanBounds.natDegree_prod_linear_le (Finset.univ : Finset (Fin k)) (fun v => E.mappedLift v 0 0)
      (fun v => E.mappedLift v 0 1)
    rw [hcard] at this
    rw [hPolynomialEqProd]
    exact this
  have hK : ∀ a' b' : 𝓞 L, PolynomialSpanBounds.integerHouse2 a' ≤ PrimePowerDegreeLevelOne → PolynomialSpanBounds.integerHouse2 b' ≤ PrimePowerDegreeLevelOne →
      PolynomialSpanBounds.integerHouse2 ((linearFactorProduct2 E).coeff 0) * PolynomialSpanBounds.integerHouse2 a' + PolynomialSpanBounds.integerHouse2 b' *
        (PolynomialSpanBounds.integerHouse2 ((linearFactorProduct2 E).coeff 0) + 1 +
          ∑ l ∈ Finset.range k, PolynomialSpanBounds.integerHouse2 ((linearFactorProduct2 E).coeff (l + 1))) ≤ K := by
    intro a' b' ha hb
    have := PolynomialSpanBounds.combined_span_mono (Finset.univ : Finset (Fin k)) (fun v => E.mappedLift v 0 0) (fun v => E.mappedLift v 0 1)
      (by linarith) (fun v _ => hLiftWeightLe v 0 0) (fun v _ => hLiftWeightLe v 0 1) ha hb
    rw [hcard, ← hKDef] at this
    exact this
  have hπ : PolynomialSpanBounds.integerHouse2 ((linearFactorProduct2 E).coeff 0) ≤ (2 * PrimePowerDegreeLevelOne) ^ k := by
    have := PolynomialSpanBounds.house_coeff_prod_linear_le (Finset.univ : Finset (Fin k)) (fun v => E.mappedLift v 0 0)
      (fun v => E.mappedLift v 0 1) (by linarith) (fun v _ => hLiftWeightLe v 0 0) (fun v _ => hLiftWeightLe v 0 1) 0
    rw [hcard] at this
    exact this
  have hrep : ∀ p : Fin k × Fin (2 * b), ∃ q : ℕ → 𝓞 L,
      C ((linearFactorProduct2 E).coeff 0) ^ (expansionSize k b - 1) * (shiftOverlap E p.1 ^ (p.2 : ℕ) * secondLinearForm E p.1 ^ (2 * b - 1 - p.2) *
        ∏ v' ∈ Finset.univ.erase p.1, shiftOverlap E v' ^ (2 * b)) =
        ∑ m ∈ Finset.range (expansionSize k b - 1 + 1), C (q m) * PolynomialSpanBounds.spanGenerator (linearFactorProduct2 E) k (expansionSize k b - 1) m ∧
      ∑ m ∈ Finset.range (expansionSize k b - 1 + 1), PolynomialSpanBounds.integerHouse2 (q m) ≤ K ^ (expansionSize k b - 1) := by
    rintro ⟨v, i⟩
    have hi : (i : ℕ) < 2 * b := i.isLt
    have r1 := (PolynomialSpanBounds.degree_compatible_one (P := linearFactorProduct2 E) (k := k) ((linearFactorProduct2 E).coeff 0)).mul_linear_pow hk hP
      (E.mappedLift v 0 0) (E.mappedLift v 0 1) (hK _ _ (hLiftWeightLe v 0 0) (hLiftWeightLe v 0 1)) (i : ℕ)
    have r2 := r1.mul_linear_pow hk hP (E.mappedLift v 1 0) (E.mappedLift v 1 1) (hK _ _ (hLiftWeightLe v 1 0) (hLiftWeightLe v 1 1))
      (2 * b - 1 - i)
    have hErasedProdEstimate := r2.mul_prod_linear_pow hk hP (Finset.univ.erase v) (fun v' => E.mappedLift v' 0 0) (fun v' => E.mappedLift v' 0 1)
      (fun v' _ => hK _ _ (hLiftWeightLe v' 0 0) (hLiftWeightLe v' 0 1)) (2 * b)
    have hce : (Finset.univ.erase v).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), hcard]
    rw [hce] at hErasedProdEstimate
    have hD : 0 + (i : ℕ) + (2 * b - 1 - i) + (k - 1) * (2 * b) = expansionSize k b - 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e : 2 * (k' + 1) * b = k' * (2 * b) + 2 * b := by ring
      simp only [expansionSize, Nat.add_sub_cancel, e]
      omega
    rw [hD] at hErasedProdEstimate
    obtain ⟨q, hq, hqb⟩ := hErasedProdEstimate
    refine ⟨q, ?_, hqb.trans (le_of_eq ?_)⟩
    · rw [← hq]
      simp only [shiftOverlap, secondLinearForm, LocalModels.linearForm, one_mul]
    · rw [← hD]
      ring
  choose q hq hqb using hrep
  have key : ∀ (r : Fin (expansionSize k b)) (p : Fin k × Fin (2 * b)),
      ∑ m : Fin (expansionSize k b), productPowerCoeffMatrix E b r m * ((linearFactorProduct2 E).coeff 0 * q p m) =
        (linearFactorProduct2 E).coeff 0 ^ expansionSize k b * expansionCoeffMatrix E b r p := by
    intro r p
    have h1 := congrArg (fun F => Polynomial.coeff F (r : ℕ)) (hq p)
    simp only [finset_sum_coeff, coeff_C_mul, ← C_pow] at h1
    rw [Nat.sub_add_cancel he1] at h1
    have h2 : ∑ m : Fin (expansionSize k b), productPowerCoeffMatrix E b r m * ((linearFactorProduct2 E).coeff 0 * q p m) =
        (linearFactorProduct2 E).coeff 0 * ∑ m ∈ Finset.range (expansionSize k b),
          q p m * (PolynomialSpanBounds.spanGenerator (linearFactorProduct2 E) k (expansionSize k b - 1) m).coeff r := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m => (linearFactorProduct2 E).coeff 0 *
        (q p m * (PolynomialSpanBounds.spanGenerator (linearFactorProduct2 E) k (expansionSize k b - 1) m).coeff r))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [productPowerCoeffMatrix, PolynomialSpanBounds.spanGenerator]
      ring
    have h3 : (linearFactorProduct2 E).coeff 0 ^ expansionSize k b = (linearFactorProduct2 E).coeff 0 * (linearFactorProduct2 E).coeff 0 ^ (expansionSize k b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2, ← h1, h3]
    simp only [expansionCoeffMatrix]
    ring
  refine ⟨fun r p => (linearFactorProduct2 E).coeff 0 * q p r, ?_, ?_⟩
  · have M := TriangularPresentation.toF_mul_eq_smul_of_sum (productPowerCoeffMatrix E b) (fun r p => (linearFactorProduct2 E).coeff 0 * q p r) _ (expansionCoeffMatrix E b) key
    rw [map_pow] at M
    exact M
  · intro r p
    have hQWeightLe : PolynomialSpanBounds.integerHouse2 (q p r) ≤ K ^ (expansionSize k b - 1) :=
      (Finset.single_le_sum (fun m _ => PolynomialSpanBounds.integer_house_nonneg2 (q p m))
        (Finset.mem_range.mpr (by have := r.isLt; omega))).trans (hqb p)
    have hA : (2 * PrimePowerDegreeLevelOne) ^ k ≤ max 1 ((2 * PrimePowerDegreeLevelOne) ^ k) := le_max_right _ _
    have hM : K ^ (expansionSize k b - 1) ≤ max 1 K ^ (expansionSize k b - 1) := pow_le_pow_left₀ hK0 (le_max_right _ _) _
    have hA1 : max 1 ((2 * PrimePowerDegreeLevelOne) ^ k) ≤ max 1 ((2 * PrimePowerDegreeLevelOne) ^ k) ^ expansionSize k b :=
      le_self_pow₀ (le_max_left _ _) (by omega)
    have hM1 : max 1 K ^ (expansionSize k b - 1) ≤ max 1 K ^ expansionSize k b := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    have hHeightMaxPowNonneg : 0 ≤ max 1 ((2 * PrimePowerDegreeLevelOne) ^ k) ^ expansionSize k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have hKMaxPowNonneg : 0 ≤ max 1 K ^ expansionSize k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    calc NumberField.house ((((linearFactorProduct2 E).coeff 0 * q p r : 𝓞 L)) : L)
        ≤ PolynomialSpanBounds.integerHouse2 ((linearFactorProduct2 E).coeff 0) * PolynomialSpanBounds.integerHouse2 (q p r) := PolynomialSpanBounds.integer_house_mul_le2 _ _
      _ ≤ (2 * PrimePowerDegreeLevelOne) ^ k * K ^ (expansionSize k b - 1) := mul_le_mul hπ hQWeightLe (PolynomialSpanBounds.integer_house_nonneg2 _) hp
      _ ≤ max 1 ((2 * PrimePowerDegreeLevelOne) ^ k) ^ expansionSize k b * max 1 K ^ expansionSize k b :=
          mul_le_mul (hA.trans hA1) (hM.trans hM1) (pow_nonneg hK0 _) hHeightMaxPowNonneg
      _ = (max 1 ((2 * PrimePowerDegreeLevelOne) ^ k) * max 1 K) ^ expansionSize k b := (mul_pow _ _ _).symm

theorem map_quotient_eq_roundedGamma {k : ℕ} (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (z : Fin k → h.W.M.F) (b : ℕ)
    (Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) (𝓞 L)) {c : L} (hc : c ≠ 0)
    (hQ : (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) * toF Q = c • toF (expansionCoeffMatrix E b)) :
    SubmoduleModel.Sub.map (toF Q) (stepTensor2 h z b) = expansionComap h E z b := by
  have hMatrixAux := TriangularPresentation.presentation_det_ne_zero E h₀ b
  replace hQ : (toF (productPowerCoeffMatrix E b) * toF Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) = c • toF (expansionCoeffMatrix E b) := hQ
  unfold expansionComap
  rw [torusConjugate_eq_map_flagged, AuxiliaryTheory.LocalModels.Truncation.comap_eq_map_inv_of_det_ne_zero hMatrixAux, SubmoduleModel.Sub.map_map2]
  have hPb : (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) =
      c⁻¹ • (toF (productPowerCoeffMatrix E b) * toF Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) := by
    have := congrArg (fun M => c⁻¹ • M) hQ
    simp only [_root_.smul_smul, inv_mul_cancel₀ hc, _root_.one_smul] at this
    exact this.symm
  rw [hPb, Matrix.mul_smul, TriangularPresentation.map_smul_of_ne_zero2 (inv_ne_zero hc)]
  congr 1
  exact (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hMatrixAux)).symm

end ZetaTheory.GridApproximation.Scatter
