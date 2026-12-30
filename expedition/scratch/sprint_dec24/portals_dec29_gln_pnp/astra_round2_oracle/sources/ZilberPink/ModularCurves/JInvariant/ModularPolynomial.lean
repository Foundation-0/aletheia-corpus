import Mathlib
import ZilberPink.ModularCurves.JInvariant.Statements
import ZilberPink.ModularCurves.JInvariant.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.J.ModularPolynomial

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups Pointwise

noncomputable section


theorem qExpansion_E4_pow_coeff_zero (n : ℕ) : (PowerSeries.coeff 0) (qExpansion 1 ⇑(E₄.pow n)) = 1 := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_zero_eq_constantCoeff,
    map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, one_pow]

theorem exists_eq_discriminant_pow_mul_eval_modularJ : ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ,
    P.natDegree ≤ m ∧ ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (ZilberPinkModularCurves.modularJ τ) := by
  intro m
  induction m with
  | zero =>
    intro f
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (b := 0) (by simp) f)
    refine ⟨Polynomial.C c, by simp, fun τ => ?_⟩
    have h := congrFun hc τ
    simp only [coe_mcast, Function.const_apply] at h
    simp [h]
  | succ m ih =>
    intro f
    set c := (PowerSeries.coeff 0) (qExpansion 1 ⇑f) with hc
    let E : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (m + 1)))
    have hEc : ⇑E = ⇑(E₄.pow (3 * (m + 1))) := coe_mcast _ _
    let g : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) := f - c • E
    have hg0 : (PowerSeries.coeff 0) (qExpansion 1 ⇑g) = 0 := by
      have h1 : ⇑g = ⇑f - ⇑(c • E) := rfl
      rw [h1, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • E),
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E,
        map_sub, PowerSeries.coeff_smul, hEc, qExpansion_E4_pow_coeff_zero, smul_eq_mul, mul_one, ← hc, sub_self]
    let g' := CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)
    let h' : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) g'
    obtain ⟨P', hdeg, hP'⟩ := ih h'
    refine ⟨Polynomial.C c * Polynomial.X ^ (m + 1) + P', ?_, fun τ => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hdeg.trans (Nat.le_succ m)))
      exact Polynomial.natDegree_C_mul_X_pow_le c (m + 1)
    · have hgt : g τ = discriminant τ * h' τ := by
        rw [show h' τ = g' τ from congrFun (coe_mcast _ _) τ,
          ModularForm.discriminant_mul_discriminantEquiv_apply, ModularForm.toCuspForm_apply]
      have hf : f τ = g τ + c * E τ := by
        show f τ = (f τ - c * E τ) + c * E τ
        ring
      have hE : E τ = (ZilberPinkModularCurves.modularJ τ * discriminant τ) ^ (m + 1) := by
        rw [hEc, ModularForm.coe_pow, Pi.pow_apply, ZilberPinkModularCurves.jInvariant_mul_discriminant, ← pow_mul]
      rw [hf, hgt, hP' τ, hE]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring


def gQ (n : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![((n + 1 : ℕ) : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of]; positivity)

def gR (n : ℕ) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (gQ n)

theorem realLevelMatrix_val (n : ℕ) : (gR n : Matrix (Fin 2) (Fin 2) ℝ) = !![((n + 1 : ℕ) : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gR, gQ, Matrix.GeneralLinearGroup.map]

theorem realLevelMatrix_det (n : ℕ) : ((gR n).det : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, realLevelMatrix_val, Matrix.det_fin_two_of]; ring

theorem realLevelMatrix_det_pos (n : ℕ) : 0 < ((gR n).det : ℝ) := by
  rw [realLevelMatrix_det]; positivity

instance arith (n : ℕ) : (ConjAct.toConjAct (gR n)⁻¹ • 𝒮ℒ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj 𝒮ℒ (gQ n)⁻¹
  rwa [map_inv] at h

theorem coe_realLevelMatrix_smul (n : ℕ) (w : ℍ) : ((gR n • w : ℍ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (w : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (realLevelMatrix_det_pos n)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, realLevelMatrix_val]

theorem sigma_realLevelMatrix (n : ℕ) (z : ℂ) : UpperHalfPlane.σ (gR n) z = z := by
  have h := realLevelMatrix_det_pos n
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [UpperHalfPlane.σ, h]

theorem denom_realLevelMatrix (n : ℕ) (w : ℂ) : UpperHalfPlane.denom (gR n) w = 1 := by
  simp [UpperHalfPlane.denom, realLevelMatrix_val]

def Kf (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ 11 * UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ ^ (-12 : ℤ)

theorem cosetFun_mk_apply {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    quotientFunc (ModularForm.translate f (gR n))
        (⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧ :
          𝒮ℒ ⧸ (ConjAct.toConjAct (gR n)⁻¹ • 𝒮ℒ).subgroupOf 𝒮ℒ) τ =
      ((⇑f ∣[(12 : ℤ)] gR n) ∣[(12 : ℤ)] γ⁻¹) τ := by
  rw [quotientFunc_mk, ModularForm.coe_translate]
  show ((⇑f ∣[(12 : ℤ)] gR n) ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹) τ = _
  rw [← map_inv]
  rfl

theorem slash_slash_apply_eq_Kf_mul {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    ((⇑f ∣[(12 : ℤ)] gR n) ∣[(12 : ℤ)] γ⁻¹) τ =
      Kf n γ τ * f (gR n • (γ⁻¹ • τ)) := by
  rw [ModularForm.SL_slash_apply, ModularForm.slash_apply, sigma_realLevelMatrix, denom_realLevelMatrix, realLevelMatrix_det, Kf]
  have h : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_pos (by positivity)
  rw [h]
  norm_num
  ring

theorem Kf_ne (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : Kf n γ τ ≠ 0 := by
  unfold Kf
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

abbrev ConjugatedModularGroup (n : ℕ) : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct (gR n)⁻¹ • 𝒮ℒ

abbrev LevelCosets (n : ℕ) : Type := 𝒮ℒ ⧸ (ConjugatedModularGroup n).subgroupOf 𝒮ℒ

def E3 : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

def DiscriminantWeightTwelve : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

def EisensteinCubeSubDiscriminant (y : ℂ) : ModularForm 𝒮ℒ 12 := E3 - y • DiscriminantWeightTwelve

theorem E4_cube_apply (w : ℍ) : E3 w = E₄ w ^ 3 := by
  have h : ⇑E3 = ⇑(E₄.pow 3) := ModularForm.coe_mcast _ _
  rw [h, ModularForm.coe_pow, Pi.pow_apply]

theorem discriminantWeightTwelve_apply (w : ℍ) : DiscriminantWeightTwelve w = discriminant w := rfl

theorem Fy_apply_eq_discriminant_mul_sub (y : ℂ) (w : ℍ) : EisensteinCubeSubDiscriminant y w = discriminant w * (ZilberPinkModularCurves.modularJ w - y) := by
  have h1 : EisensteinCubeSubDiscriminant y w = E3 w - y * DiscriminantWeightTwelve w := rfl
  rw [h1, E4_cube_apply, discriminantWeightTwelve_apply, ← ZilberPinkModularCurves.jInvariant_mul_discriminant]
  ring

def qf {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ) (q : LevelCosets n)
    (τ : ℍ) : ℂ :=
  quotientFunc (ModularForm.translate f (gR n)) q τ

def cosetOf (n : ℕ) (γ : SL(2, ℤ)) : LevelCosets n :=
  ⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧

theorem rep (n : ℕ) (q : LevelCosets n) : ∃ γ : SL(2, ℤ), q = cosetOf n γ := by
  induction q using Quotient.inductionOn with
  | h h =>
    obtain ⟨_, ⟨γ, rfl⟩⟩ := h
    exact ⟨γ, rfl⟩

theorem qf_cosetOf_eq_Kf_mul {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    qf f n (cosetOf n γ) τ = Kf n γ τ * f (gR n • (γ⁻¹ • τ)) := by
  unfold qf cosetOf
  rw [cosetFun_mk_apply, slash_slash_apply_eq_Kf_mul]

theorem qf_Fy_eq_sub_mul (n : ℕ) (y : ℂ) (q : LevelCosets n) (τ : ℍ) :
    qf (EisensteinCubeSubDiscriminant y) n q τ = qf E3 n q τ - y * qf DiscriminantWeightTwelve n q τ := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [qf_cosetOf_eq_Kf_mul, qf_cosetOf_eq_Kf_mul, qf_cosetOf_eq_Kf_mul, Fy_apply_eq_discriminant_mul_sub, E4_cube_apply, discriminantWeightTwelve_apply, ← ZilberPinkModularCurves.jInvariant_mul_discriminant]
  ring

def CosetProductPolynomial (n : ℕ) (τ : ℍ) : Polynomial ℂ :=
  letI := Fintype.ofFinite (LevelCosets n)
  ∏ q : LevelCosets n, (Polynomial.C (qf E3 n q τ) - Polynomial.C (qf DiscriminantWeightTwelve n q τ) * Polynomial.X)

theorem norm_eval (n : ℕ) (y : ℂ) (τ : ℍ) :
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (EisensteinCubeSubDiscriminant y) (gR n))) τ = (CosetProductPolynomial n τ).eval y := by
  let _ := Fintype.ofFinite (LevelCosets n)
  rw [ModularForm.coe_norm, Finset.prod_apply, CosetProductPolynomial, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := qf_Fy_eq_sub_mul n y q τ
  unfold qf at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, qf]
  ring

theorem cosetProductPolynomial_deg (n : ℕ) (τ : ℍ) : (CosetProductPolynomial n τ).natDegree ≤ Nat.card (LevelCosets n) := by
  let _ := Fintype.ofFinite (LevelCosets n)
  rw [Nat.card_eq_fintype_card, CosetProductPolynomial]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _q : LevelCosets n, 1 := Finset.sum_le_sum fun q _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    _ = Fintype.card (LevelCosets n) := by simp

theorem factor_eval (n : ℕ) (y : ℂ) (q : LevelCosets n) (τ : ℍ) :
    (Polynomial.C (qf E3 n q τ) - Polynomial.C (qf DiscriminantWeightTwelve n q τ) * Polynomial.X).eval y =
      qf (EisensteinCubeSubDiscriminant y) n q τ := by
  rw [qf_Fy_eq_sub_mul]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem cosetProductPolynomial_eval_zero (n : ℕ) (τ : ℍ) (y : ℂ) :
    (CosetProductPolynomial n τ).eval y = 0 ↔ ∃ γ : SL(2, ℤ), ZilberPinkModularCurves.modularJ (gR n • (γ⁻¹ • τ)) = y := by
  let _ := Fintype.ofFinite (LevelCosets n)
  rw [CosetProductPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, -, hq⟩
    obtain ⟨γ, rfl⟩ := rep n q
    rw [factor_eval, qf_cosetOf_eq_Kf_mul, Fy_apply_eq_discriminant_mul_sub] at hq
    refine ⟨γ, ?_⟩
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (Kf_ne n γ τ)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (discriminant_ne_zero _)
      · exact sub_eq_zero.mp h
  · rintro ⟨γ, hγ⟩
    refine ⟨cosetOf n γ, Finset.mem_univ _, ?_⟩
    rw [factor_eval, qf_cosetOf_eq_Kf_mul, Fy_apply_eq_discriminant_mul_sub, hγ, sub_self, mul_zero, mul_zero]

theorem cosetProductPolynomial_ne (n : ℕ) (τ : ℍ) : CosetProductPolynomial n τ ≠ 0 := by
  let _ := Fintype.ofFinite (LevelCosets n)
  rw [CosetProductPolynomial, Finset.prod_ne_zero_iff]
  intro q _ h
  obtain ⟨γ, rfl⟩ := rep n q
  have h1 : (Polynomial.C (qf E3 n (cosetOf n γ) τ) -
      Polynomial.C (qf DiscriminantWeightTwelve n (cosetOf n γ) τ) * Polynomial.X).coeff 1 =
        -qf DiscriminantWeightTwelve n (cosetOf n γ) τ := by simp
  rw [h, Polynomial.coeff_zero, qf_cosetOf_eq_Kf_mul, discriminantWeightTwelve_apply] at h1
  exact mul_ne_zero (Kf_ne n γ τ) (discriminant_ne_zero _) (neg_eq_zero.mp h1.symm)

def TranslateNormForm (n : ℕ) (y : ℂ) : ModularForm 𝒮ℒ ((12 * Nat.card (LevelCosets n) : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring)
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (EisensteinCubeSubDiscriminant y) (gR n)))

def NormFormPolynomial (n k : ℕ) : Polynomial ℂ := Classical.choose (exists_eq_discriminant_pow_mul_eval_modularJ _ (TranslateNormForm n k))

theorem cosetProductPolynomial_eval_eq_mul_Pk (n k : ℕ) (τ : ℍ) :
    (CosetProductPolynomial n τ).eval (k : ℂ) = discriminant τ ^ Nat.card (LevelCosets n) * (NormFormPolynomial n k).eval (ZilberPinkModularCurves.modularJ τ) := by
  rw [← norm_eval]
  have h := (Classical.choose_spec (exists_eq_discriminant_pow_mul_eval_modularJ _ (TranslateNormForm n k))).2 τ
  rw [show TranslateNormForm n k τ = _ from congrFun (ModularForm.coe_mcast _ _) τ] at h
  exact h

def Phi (n : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ Finset.range (Nat.card (LevelCosets n) + 1),
    Polynomial.C (NormFormPolynomial n k) *
      (Lagrange.basis (Finset.range (Nat.card (LevelCosets n) + 1)) (fun i : ℕ => (i : ℂ)) k).map
        Polynomial.C

theorem evalEval_Phi (n : ℕ) (τ : ℍ) (y : ℂ) :
    Polynomial.evalEval (ZilberPinkModularCurves.modularJ τ) y (Phi n) =
      (CosetProductPolynomial n τ).eval y / discriminant τ ^ Nat.card (LevelCosets n) := by
  have hΔ : discriminant τ ^ Nat.card (LevelCosets n) ≠ 0 := pow_ne_zero _ (discriminant_ne_zero τ)
  set R := CosetProductPolynomial n τ * Polynomial.C (discriminant τ ^ Nat.card (LevelCosets n))⁻¹ with hR
  have hdeg : R.degree < ((Finset.range (Nat.card (LevelCosets n) + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (Polynomial.degree_le_natDegree)
      Polynomial.degree_C_le) ?_
    rw [add_zero]
    exact_mod_cast Nat.lt_succ_of_le (cosetProductPolynomial_deg n τ)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (Nat.card (LevelCosets n) + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hL := Lagrange.eq_interpolate hinj hdeg
  have hv : (fun i : ℕ => R.eval (i : ℂ)) = fun i => (NormFormPolynomial n i).eval (ZilberPinkModularCurves.modularJ τ) := by
    funext i
    rw [hR, Polynomial.eval_mul, Polynomial.eval_C, cosetProductPolynomial_eval_eq_mul_Pk]
    field_simp
  rw [hv] at hL
  have h2 : Polynomial.evalEval (ZilberPinkModularCurves.modularJ τ) y (Phi n) =
      (Lagrange.interpolate (Finset.range (Nat.card (LevelCosets n) + 1)) (fun i : ℕ => (i : ℂ))
        fun i => (NormFormPolynomial n i).eval (ZilberPinkModularCurves.modularJ τ)).eval y := by
    rw [Lagrange.interpolate_apply, Phi, Polynomial.eval_finsetSum, Polynomial.evalEval,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_map]
  rw [h2, ← hL, hR, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]

theorem modularPolynomialExists_aux : ZilberPinkModularCurves.J.J4b := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨Phi n, ?_, fun x y => ?_⟩
  · intro h0
    apply cosetProductPolynomial_ne n UpperHalfPlane.I
    refine Polynomial.funext fun y => ?_
    have h := evalEval_Phi n UpperHalfPlane.I y
    rw [h0] at h
    simp only [Polynomial.evalEval, Polynomial.eval_zero] at h
    rw [Polynomial.eval_zero]
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (pow_ne_zero _ (discriminant_ne_zero _))
  · have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (LevelCosets n) ≠ 0 :=
      fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
    constructor
    · intro h
      obtain ⟨τ, rfl⟩ := ZilberPinkModularCurves.J.J2_holds x
      rw [evalEval_Phi, div_eq_zero_iff, or_iff_left (hΔ τ), cosetProductPolynomial_eval_zero] at h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ⁻¹ • τ, gR n • (γ⁻¹ • τ), coe_realLevelMatrix_smul n _, ?_, hγ.symm⟩
      exact ((ZilberPinkModularCurves.J.JInvariantExpansion.transf γ⁻¹ τ).1).symm
    · rintro ⟨σ, σ', hσ', rfl, rfl⟩
      rw [evalEval_Phi, div_eq_zero_iff, or_iff_left (hΔ σ), cosetProductPolynomial_eval_zero]
      refine ⟨1, ?_⟩
      have h1 : gR n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
        apply UpperHalfPlane.ext
        rw [inv_one, one_smul, coe_realLevelMatrix_smul, hσ']
      rw [h1]

end

end ZilberPinkModularCurves.J.ModularPolynomial

namespace ZilberPinkModularCurves.J

theorem modularFormPolynomialInJ_holds : ZilberPinkModularCurves.J.J4a := ModularPolynomial.exists_eq_discriminant_pow_mul_eval_modularJ

theorem modularPolynomialExists_holds : ZilberPinkModularCurves.J.J4b := ModularPolynomial.modularPolynomialExists_aux

theorem modularPolynomial_holds : ZilberPinkModularCurves.J.J4 := ⟨modularFormPolynomialInJ_holds, modularPolynomialExists_holds⟩

end ZilberPinkModularCurves.J
