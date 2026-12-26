/- Reading edition
Builds the degree four duplication map of an elliptic curve as a homogeneous plane map and
deduces uniform torsion bounds from preperiodic point bounds for homogeneous maps.
-/

import P.AdditionalResults.A.AssemblyOfHomogeneousMapCertificates
import P.AdditionalResults.T.TorsionAndHeightLowerBoundStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace Proof8

theorem iterate_lift_eq_smul {K : Type} [Field K] {de : ℕ} (f : HomogeneousMap2 K de) (x : Option K) (n : ℕ) :
    ∃ c : K, c ≠ 0 ∧ f.act2^[n] (projCoords x) = c • projCoords ((evalProjective f)^[n] x) := by
  obtain ⟨-, -, -, -, -, -, -, ne, hMLast⟩ := M.homogeneous_map_basic_facts K de f
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨a, ha, e'⟩ := CoordinateFamily.exists_smul_projective_rep (ne _ (CoordinateFamily.projective_rep_ne_zero ((evalProjective f)^[n] x)))
    refine ⟨c ^ de * a⁻¹, mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, hMLast, evalProjective.eq_1 f ((evalProjective f)^[n] x), e', smul_smul,
      inv_mul_cancel_right₀ ha]

theorem preperiodic_of_iterate_eq {K : Type} [Field K] {de : ℕ} (f : HomogeneousMap2 K de) (x : Option K) {m n : ℕ} (h : m ≠ n)
    (e : (evalProjective f)^[m] x = (evalProjective f)^[n] x) : isPreperiodic3 f x := by
  wlog hmn : m < n generalizing m n
  · exact this h.symm e.symm (by omega)
  obtain ⟨a, ha, e₁⟩ := iterate_lift_eq_smul f x m
  obtain ⟨b, hb, e₂⟩ := iterate_lift_eq_smul f x n
  exact ⟨m, n, hmn, b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by rw [e₁, e₂, e, smul_smul, inv_mul_cancel_right₀ ha]⟩

theorem canonicalHeightLowerBound_holds (de : ℕ) : canonicalHeightLowerBound de := by
  intro hde hundred_le_lam
  obtain ⟨c, hc, h⟩ := heightBoundAtDim_holds de hde hundred_le_lam
  have t := supporting_conditions_hold
  have hTApply := t.hBound2_2 t.m0 (t.hStepBound27 proof_ingredients_hold.slotLabels t.m0)
  obtain ⟨C, -, hBound2_2⟩ := hTApply de hde
  refine ⟨2 * c, fun K _ _ f x hx => ?_⟩
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (t.normalized_representative_exists hTApply (t.commutatorBound2 t.m0 hTApply) de hde K f ∅).1
  have h := h K f
  rw [← Nat.cast_pow, ← Nat.cast_mul] at h
  have hProdPos : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h hProdPos ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, canonicalHeight4 f ((evalProjective f)^[n] x) = (de : ℝ) ^ n * canonicalHeight4 f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', canonicalHeight_eq_limit, evalProjective.eq_1 f ((evalProjective f)^[n] x),
        (hBound2_2 K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (CoordinateFamily.projective_rep_ne_zero _))).2.2.2.2.2, (hBound2_2 K f _ (CoordinateFamily.projective_rep_ne_zero _)).2.2.2.1,
        ← canonicalHeight_eq_limit, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (evalProjective f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (hBound2_2 K f _ (CoordinateFamily.projective_rep_ne_zero x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 hProdPos)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (preperiodic_of_iterate_eq f x hmn e), card_range,
    Nat.cast_le] at this
  omega

open MvPolynomial in
def duplicationMap {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] : HomogeneousMap2 K 4 where
  F := M.binaryForm2 4 ![-W.b₈, -2 * W.b₆, -W.b₄, 0, 1]
  G := M.binaryForm2 4 ![W.b₆, 2 * W.b₄, W.b₂, 4, 0]
  homogeneousLeft := M.binaryForm_isHomogeneous2 _ _
  homogeneousRight := M.binaryForm_isHomogeneous2 _ _
  hTrivialZero v hWitness := by
    by_contra hn
    push Not at hn
    rw [M.aeval_binary_form, M.aeval_binary_form] at hn
    refine (W.map (algebraMap K (AlgebraicClosure K))).addSubMap_ne_zero (x := ![v 0 ^ 2, 2 * v 0 * v 1, v 1 ^ 2])
      (fun h => hWitness (funext fun i => ?_)) (funext fun i => ?_)
    · fin_cases i
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 0)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 2)
    · obtain ⟨h₁, h₂⟩ := hn
      simp [Fin.sum_univ_five, map_ofNat] at h₁ h₂
      fin_cases i <;> simp [WeierstrassCurve.addSubMap]
      · linear_combination h₁
      · linear_combination h₂
      · ring

theorem duplicationMap_apply {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (x z : K) : (duplicationMap W).act2 ![x, z] =
    ![x ^ 4 - W.b₄ * x ^ 2 * z ^ 2 - 2 * W.b₆ * x * z ^ 3 - W.b₈ * z ^ 4,
      4 * x ^ 3 * z + W.b₂ * x ^ 2 * z ^ 2 + 2 * W.b₄ * x * z ^ 3 + W.b₆ * z ^ 4] := by
  rw [HomogeneousMap2.act2, duplicationMap]
  simp only [M.eval_binaryForm]
  congr 1
  · simp [Fin.sum_univ_five]; ring
  · congr 1; simp [Fin.sum_univ_five]; ring

open WeierstrassCurve.Affine in
theorem duplicationMap_xRep {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    evalProjective (duplicationMap W) (projRatio P.xRep) = projRatio (P + P).xRep := by
  cases P with
  | zero =>
    change evalProjective (duplicationMap W) (projRatio (projCoords none)) = projRatio ((0 : W.toAffine.Point) + 0).xRep
    rw [CoordinateFamily.projRatio_projCoords, add_zero, evalProjective, projCoords, duplicationMap_apply, Point.xRep_zero]
    simp [projRatio]
  | some x y h =>
    have e := (equation_iff x y).1 h.1
    have g : 4 * x ^ 3 * 1 + W.b₂ * x ^ 2 * 1 ^ 2 + 2 * W.b₄ * x * 1 ^ 3 + W.b₆ * 1 ^ 4 =
        (y - W.toAffine.negY x y) ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination -4 * e
    rw [Point.xRep_some, show ![x, 1] = projCoords (some x) from rfl, CoordinateFamily.projRatio_projCoords, evalProjective, projCoords, duplicationMap_apply, g]
    by_cases hy : y = W.toAffine.negY x y
    · rw [Point.add_self_of_Y_eq hy, Point.xRep_zero, ← hy]
      simp [projRatio]
    · have hy' := sub_ne_zero.2 hy
      rw [Point.add_self_of_Y_ne hy, Point.xRep_some, slope_of_Y_ne rfl hy]
      simp only [projRatio, Matrix.cons_val_one, Matrix.cons_val_zero, pow_ne_zero 2 hy', one_ne_zero, if_false, div_one,
        Option.some.injEq, addX]
      field_simp
      simp only [WeierstrassCurve.b₈, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * e

theorem torsion_card_le2 : torsionCountBound := by
  intro hundred_le_lam
  obtain ⟨c, -, h⟩ := main_bound_of_components 4 (by norm_num) hundred_le_lam
  refine ⟨2 * c, fun K _ _ _ W _ T hT => ?_⟩
  have it : ∀ (P : W.toAffine.Point) n, (evalProjective (duplicationMap W))^[n] (projRatio P.xRep) = projRatio (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, duplicationMap_xRep, pow_succ', mul_smul, two_smul]
  have a := h K (duplicationMap W) (T.image fun P => projRatio P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact preperiodic_of_iterate_eq _ _ hmn (by rw [it, it, e])
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at a
  have back : ∀ P : W.toAffine.Point, projCoords (projRatio P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg projCoords (CoordinateFamily.projRatio_projCoords none)
    | some x y h => exact congrArg projCoords (CoordinateFamily.projRatio_projCoords (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => projRatio P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg projCoords (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)

end Proof8

end TwoEmbeddingInterpolation.Resultant3

theorem TwoEmbeddingInterpolation.elliptic_torsion_card_bound : TwoEmbeddingInterpolation.torsionCountBound := TwoEmbeddingInterpolation.Resultant3.Proof8.torsion_card_le2

theorem TwoEmbeddingInterpolation.uniform_preperiodic_bound (de : ℕ) : TwoEmbeddingInterpolation.canonicalHeightLowerBound de := TwoEmbeddingInterpolation.Resultant3.Proof8.canonicalHeightLowerBound_holds de
