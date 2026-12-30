import AbcConjecture.NumberFields.FieldSide.LetterMap
import AbcConjecture.NumberFields.UniformInequality.RelationBounds

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality
open AbcFoundations.WittJets.PrimeClasses (ex)

namespace LetterLowerAux
variable {F : Type} [Field F] [NumberField F]

theorem log_abs_le_lp (n : ℤ) : Real.log |(n : ℝ)| ≤ lp n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [lp]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem lp_eq_log (n : ℤ) (h : n ≠ 0) : lp n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold lp; rw [max_eq_right h1]

theorem lp_le_of (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : lp n ≤ B := by
  rw [lp_eq_log n h]; exact hB

theorem lp_pow_le (x : ℤ) (k : ℕ) : lp (x ^ k) ≤ k * lp x := by
  induction k with
  | zero => simp [lp]
  | succ k ih =>
    rw [pow_succ]
    have := lp_mul_le (x ^ k) x
    push_cast
    linarith

theorem lp_mul_five_le (a b c e f : ℤ) : lp (a * b * c * e * f) ≤ lp a + lp b + lp c + lp e + lp f := by
  have := lp_mul_le (a * b * c * e) f
  have := lp_mul_le (a * b * c) e
  have := lp_mul_le (a * b) c
  have := lp_mul_le a b
  linarith

theorem gain_ne {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))

end LetterLowerAux

open LetterLowerAux in
theorem letterLowerOf : LetterLowerOf := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, lh (x * y) ≤ lh x + lh y := fun x y => (hL F x y).1
  have Lnm : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * lh x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have LnmMul : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, lh (n : 𝓞 F) = lp n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have hL1 : (1 : ℝ) ≤ lD F := one_le_logDiscriminantSize F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := by positivity
  have htr : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ hrne
  have ht0 : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have ht2 : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hr2)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have e6 : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (bezoutConst (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [bezoutConst]; push_cast; ring
  have hcF : (fieldStageConst (finrank ℚ F) r : ℝ) =
      100 * ((bezoutConst (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [fieldStageConst]; push_cast; ring
  have hD3 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have hEge : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (bezoutConst (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have hR0 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have hEL : (bezoutConst (finrank ℚ F) : ℝ) ≤ (bezoutConst (finrank ℚ F) : ℝ) * lD F :=
    le_mul_of_one_le_right (by positivity) hL1
  have hRL0 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * lD F) := by positivity
  have hRL1 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * lD F := le_mul_of_one_le_right hR0 hL1
  have hrD : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right hr4 hD.le
  have hoL : (fieldStageConst (finrank ℚ F) r : ℝ) ≤ (fieldStageConst (finrank ℚ F) r : ℝ) * lD F := by
    exact le_mul_of_one_le_right (by positivity) hL1
  have hho : (0 : ℝ) ≤ AbcVojtaHyperbolicity.ht X := le_trans (by positivity) hh

  have hDne : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have hL0 : (0 : ℝ) ≤ lD F := by linarith
  have hE1 : (1 : ℝ) ≤ (bezoutConst (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, hsb, hM0⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold PointElementBounds.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ hsb))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero hM0 hM1
  have hμF : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have hM1F : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : letterMap R FieldLetter.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have zm : letterMap R FieldLetter.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have zpsi : letterMap R FieldLetter.psi = R.φ := rfl
  have za : letterMap R FieldLetter.a0 = ((R.μ * R.sb ^ r * R.na * R.nb * R.nc : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have ea : (R.na : 𝓞 F) * R.a = R.U * R.a₂ := R.ea
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [PointElementBounds.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.sb : 𝓞 F) ^ r * R.nb * R.nc)) * ea
  have zb : letterMap R FieldLetter.b0 =
      ((R.μ * R.sa ^ r * R.na * R.nb * R.nc : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have eb : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.eb
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [PointElementBounds.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.sa : 𝓞 F) ^ r * R.na * R.nc)) * eb
  have lM0 : lp R.M₀ ≤ ((finrank ℚ F : ℝ) + bezoutConst (finrank ℚ F)) * lD F :=
    lp_le_of _ hM0 (by have := hB.bzM; have := hB.gcd; linarith)
  have lsa : lp R.sa ≤ finrank ℚ F * lD F := lp_le_of _ hsa hB.nearUnitBoundsFirst.1
  have lsb : lp R.sb ≤ finrank ℚ F * lD F := lp_le_of _ hsb hB.nub.1
  have lna : lp R.na ≤ (r : ℝ) ^ 4 * finrank ℚ F * lD F := lp_le_of _ hna hB.sa.1
  have lnb : lp R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * lD F := lp_le_of _ hnb hB.sb.1
  have lnc : lp R.nc ≤ (r : ℝ) ^ 4 * finrank ℚ F * lD F := lp_le_of _ hnc hB.sc.1
  have lM1 : lp R.M₁ ≤ lp (R.sa ^ r) + lp (R.sb ^ r) + lp R.na + lp R.nb + lp R.nc :=
    lp_mul_five_le _ _ _ _ _
  have lμ : lp R.μ ≤ lp R.M₀ + lp R.M₁ := lp_mul_le _ _
  have lpa := lp_pow_le R.sa r
  have lpb := lp_pow_le R.sb r
  have rsa : (r : ℝ) * lp R.sa ≤ r * (finrank ℚ F * lD F) := mul_le_mul_of_nonneg_left lsa (by positivity)
  have rsb : (r : ℝ) * lp R.sb ≤ r * (finrank ℚ F * lD F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : lp (R.μ * R.sb ^ r * R.na * R.nb * R.nc) ≤
      lp R.μ + lp (R.sb ^ r) + lp R.na + lp R.nb + lp R.nc := lp_mul_five_le _ _ _ _ _
  have lib : lp (R.μ * R.sa ^ r * R.na * R.nb * R.nc) ≤
      lp R.μ + lp (R.sa ^ r) + lp R.na + lp R.nb + lp R.nc := lp_mul_five_le _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + bezoutConst (finrank ℚ F)) * lD F +
      3 * r * finrank ℚ F * lD F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * lD F := ⟨_, rfl⟩
  have Kia : lp (R.μ * R.sb ^ r * R.na * R.nb * R.nc) ≤ K := by rw [hK]; linarith
  have Kib : lp (R.μ * R.sa ^ r * R.na * R.nb * R.nc) ≤ K := by rw [hK]; linarith
  have ha0 : lh (letterMap R FieldLetter.a0) ≤ lp (R.μ * R.sb ^ r * R.na * R.nb * R.nc) + lh (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.sb ^ r * R.na * R.nb * R.nc : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [za]; exact this
  have hb0 : lh (letterMap R FieldLetter.b0) ≤
      lp (R.μ * R.sa ^ r * R.na * R.nb * R.nc) + lh ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.sa ^ r * R.na * R.nb * R.nc : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [zb]; exact this
  have nA : (finrank ℚ F : ℝ) * lh (R.a * R.ζ ^ r) ≤ logNorm R.a + finrank ℚ F * (r * lD F) := by
    have := mul_le_mul_of_nonneg_left hB.nearUnitBoundsFirst.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm R.a / finrank ℚ F) = logNorm R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have nB : (finrank ℚ F : ℝ) * lh ((R.c - R.a) * R.ξ ^ r) ≤
      logNorm (R.c - R.a) + finrank ℚ F * (r * lD F) := by
    have := mul_le_mul_of_nonneg_left hB.nub.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm (R.c - R.a) / finrank ℚ F) = logNorm (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have Da0 := mul_le_mul_of_nonneg_left ha0 hD.le
  have Db0 := mul_le_mul_of_nonneg_left hb0 hD.le
  have DKa := mul_le_mul_of_nonneg_left Kia hD.le
  have DKb := mul_le_mul_of_nonneg_left Kib hD.le
  have Na := Lnm R.a hB.ha
  have Nb := Lnm (R.c - R.a) hB.hb
  have Nc := Lnm R.c R.hc
  have ua : logNorm R.a ≤ finrank ℚ F * (AbcVojtaHyperbolicity.ht X + lD F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.ba hD.le; linarith [Na.2]
  have ub : logNorm (R.c - R.a) ≤ finrank ℚ F * (AbcVojtaHyperbolicity.ht X + lD F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.bb hD.le; linarith [Nb.2]
  have uc : logNorm R.c ≤ finrank ℚ F * (AbcVojtaHyperbolicity.ht X + lD F) := by
    have := mul_le_mul_of_nonneg_left hB.bc hD.le; linarith [Nc.2]
  have ta := mul_le_mul_of_nonneg_left ua ht0
  have tb := mul_le_mul_of_nonneg_left ub ht0
  have tc := mul_le_mul_of_nonneg_left uc ht0
  have hU : (∏ j, R.ua j ^ ex r j) ≠ 0 := by
    intro h0
    have ea : (R.na : 𝓞 F) * R.a = (∏ j, R.ua j ^ ex r j) * R.a₂ := R.ea
    rw [h0, zero_mul] at ea
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha ea
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have eb : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.eb
    rw [h0, zero_mul] at eb
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb eb
  have hW : (∏ j, R.uc j ^ ex r j) ≠ 0 := by
    intro h0
    have ec : (R.nc : 𝓞 F) * R.c = (∏ j, R.uc j ^ ex r j) * R.c₂ := R.ec
    rw [h0, zero_mul] at ec
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc ec
  have hga := gain_ne hU
  have hgb := gain_ne hV
  have hgc := gain_ne hW
  have φeq : logNorm R.φ = logNorm (∏ j, R.ua j ^ (ex r j - 1)) + logNorm (∏ j, R.ub j ^ (ex r j - 1)) +
      logNorm (∏ j, R.uc j ^ (ex r j - 1)) := by
    show logNorm ((∏ j, R.ua j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.uc j ^ (ex r j - 1))) = _
    rw [LnmMul _ _ (mul_ne_zero hga hgb) hgc, LnmMul _ _ hga hgb]
  have sA := hB.sa.2.2
  have sB := hB.sb.2.2
  have sC := hB.sc.2.2
  rw [e2] at sA sB sC
  have rad := hB.rad
  have nc := hB.nc
  have hδD := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨Err, hErr⟩ : ∃ Err : ℝ, Err = 2 * K + 2 * r * lD F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * lD F + 12 * finrank ℚ F + 6) + 3 * lD F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (lh (letterMap R FieldLetter.a0) + lh (letterMap R FieldLetter.b0)) +
      finrank ℚ F * (δ * AbcVojtaHyperbolicity.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * AbcVojtaHyperbolicity.ht X) -
      finrank ℚ F * Err ≤ logNorm R.φ := by
    rw [hErr]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * lD F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * lD F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right ht2 (by positivity)
  have t16 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * lD F :=
    le_mul_of_one_le_right (by positivity) hL1
  have hRD0 : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have Cn : 2 * (bezoutConst (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ fieldStageConst (finrank ℚ F) r := by
    rw [hcF]; linarith
  have CnL := mul_le_mul_of_nonneg_right Cn hL0
  have hErrle : Err ≤ (fieldStageConst (finrank ℚ F) r : ℝ) * lD F := by
    rw [hErr, hK]; linarith
  have DErr := mul_le_mul_of_nonneg_left hErrle hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero hμF hM1F) R.hc
  · rw [zm]; exact pow_ne_zero _ hμF
  ·
    have h1 : logNorm (letterMap R FieldLetter.c) ≤ lp (Algebra.norm ℤ (letterMap R FieldLetter.c)) := log_abs_le_lp _
    rw [zc, LnmMul _ _ (mul_ne_zero hμF hM1F) R.hc] at h1
    have h2 := (Lnm _ (mul_ne_zero hμF hM1F)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (fieldStageConst (finrank ℚ F) r : ℝ) * lD F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (fieldStageConst (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : logNorm R.φ ≤ lp (Algebra.norm ℤ (letterMap R FieldLetter.psi)) := by rw [zpsi]; exact log_abs_le_lp _
    rw [e6]; linarith
  ·
    have h1 : lp (Algebra.norm ℤ (letterMap R FieldLetter.psi)) ≤ finrank ℚ F * lh R.φ := by
      rw [zpsi]; exact lp_norm_le _
    have h2 : lh R.φ ≤ lh (∏ j, R.ua j ^ (ex r j - 1)) + lh (∏ j, R.ub j ^ (ex r j - 1)) +
        lh (∏ j, R.uc j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.ua j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.uc j ^ (ex r j - 1))
      have := Lmul (∏ j, R.ua j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show lh ((∏ j, R.ua j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
        (∏ j, R.uc j ^ (ex r j - 1))) ≤ _
      linarith
    have gA : lh (∏ j, R.ua j ^ (ex r j - 1)) ≤ lh R.a + (r : ℝ) ^ 4 * lD F :=
      hB.sa.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have gB : lh (∏ j, R.ub j ^ (ex r j - 1)) ≤ lh (R.c - R.a) + (r : ℝ) ^ 4 * lD F :=
      hB.sb.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have gC : lh (∏ j, R.uc j ^ (ex r j - 1)) ≤ lh R.c + (r : ℝ) ^ 4 * lD F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have hcFL : (fieldStageConst (finrank ℚ F) r : ℝ) * lD F =
        100 * ((bezoutConst (finrank ℚ F) : ℝ) * lD F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * lD F)) +
        100 * ((r : ℝ) ^ 4 * lD F) := by rw [hcF]; ring
    have hLE : lD F ≤ (bezoutConst (finrank ℚ F) : ℝ) * lD F := le_mul_of_one_le_left hL0 hE1
    have Q : lh (∏ j, R.ua j ^ (ex r j - 1)) + lh (∏ j, R.ub j ^ (ex r j - 1)) +
        lh (∏ j, R.uc j ^ (ex r j - 1)) ≤ 10 * AbcVojtaHyperbolicity.ht X := by
      have := hB.ba; have := hB.bb; have := hB.bc
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith

end AbcNumberFields.F
