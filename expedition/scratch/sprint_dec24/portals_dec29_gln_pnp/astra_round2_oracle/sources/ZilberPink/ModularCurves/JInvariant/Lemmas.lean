import Mathlib
import ZilberPink.ModularCurves.JInvariant.Statements
import ZilberPink.ModularCurves.JInvariant.Surjectivity
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.J.MatrixRelationBasics

open UpperHalfPlane
open scoped MatrixGroups

abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem m2_ext {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : M2) = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem ent_dvd_mulL {A : M2} (B : M2) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (B * A) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l j) _

theorem ent_dvd_mulR {A : M2} (B : M2) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (A * B) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (h i l) _

theorem prim_mulL (γ : SL(2, ℤ)) {A : M2} (h : Prim A) : Prim ((γ : M2) * A) := by
  intro k hk
  refine h k ?_
  have e : ((γ⁻¹ : SL(2, ℤ)) : M2) * ((γ : M2) * A) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [← e]; exact ent_dvd_mulL _ hk

theorem prim_mulR (γ : SL(2, ℤ)) {A : M2} (h : Prim A) : Prim (A * (γ : M2)) := by
  intro k hk
  refine h k ?_
  have e : (A * (γ : M2)) * ((γ⁻¹ : SL(2, ℤ)) : M2) = A := by
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [← e]; exact ent_dvd_mulR _ hk

theorem primitive_levelDiagonal (N : ℤ) : Prim (dg N) := fun k h => isUnit_of_dvd_one (by simpa [dg] using h 1 1)

theorem lift_cop (e b d : ℤ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ k : ℤ, k ∣ e → k ∣ b → k ∣ d → IsUnit k) : ∃ x : ℤ, IsCoprime (e * x + b) d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hm : 0 < m := by exact_mod_cast hd
  have : NeZero m := ⟨hm.ne'⟩
  have hn0 : 0 < Int.gcd e m := Int.gcd_pos_of_ne_zero_left _ he.ne'
  have : NeZero (Int.gcd e m) := ⟨hn0.ne'⟩
  have hnm : Int.gcd e m ∣ m := by
    have : ((Int.gcd e m : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right _ _
    exact_mod_cast this
  have hbn : IsCoprime b (Int.gcd e m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hk := h (Int.gcd b (Int.gcd e m)) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
      (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))
    rw [Int.isUnit_iff] at hk
    omega
  have hx0 : (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) = b % (Int.gcd e m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn0.ne'))
  have hx0c : Nat.Coprime (b % (Int.gcd e m : ℤ)).toNat (Int.gcd e m) := by
    rw [← Nat.isCoprime_iff_coprime, hx0, Int.emod_def]
    rw [sub_eq_add_neg, ← mul_neg]
    exact hbn.add_mul_left_left _
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hnm (ZMod.unitOfCoprime _ hx0c)
  have hy : Nat.Coprime (v : ZMod m).val m := ZMod.val_coe_unit_coprime v
  have hyx : (((v : ZMod m).val : ℕ) : ZMod (Int.gcd e m)) = (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ZMod (Int.gcd e m)) := by
    have := congrArg Units.val hv
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [ZMod.natCast_val]; exact this
  have hdv : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - b := by
    have h1 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
      push_cast; exact hyx.symm
    have h2 : (Int.gcd e m : ℤ) ∣ (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) - b :=
      ⟨-(b / (Int.gcd e m : ℤ)), by rw [hx0, Int.emod_def]; ring⟩
    have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this
  obtain ⟨k, hk⟩ := hdv
  refine ⟨Int.gcdA e m * k, ?_⟩
  have hbz := Int.gcd_eq_gcd_ab e m
  have h3 : e * (Int.gcdA e m * k) + b = ((v : ZMod m).val : ℤ) + (m : ℤ) * (-(Int.gcdB e m * k)) := by
    linear_combination (-1 : ℤ) * hk + (-k) * hbz
  rw [h3, IsCoprime.add_mul_left_left_iff]
  exact Nat.isCoprime_iff_coprime.mpr hy

end ZilberPinkModularCurves.J.MatrixRelationBasics

namespace ZilberPinkModularCurves.J.MatrixRelationBasics

open UpperHalfPlane
open scoped MatrixGroups

theorem sl_mk (A : M2) (h : A.det = 1) : ∃ γ : SL(2, ℤ), (γ : M2) = A := ⟨⟨A, h⟩, rfl⟩

theorem j5a (g : M2) (hg : Prim g) (hN : 0 < g.det) :
    ∃ γ γ' : SL(2, ℤ), g = (γ' : M2) * dg g.det * (γ : M2) := by
  set N := g.det with hNdef
  have hpr : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
    rintro ⟨h1, h2⟩
    rw [hNdef, Matrix.det_fin_two, h1, h2] at hN; simp at hN
  have hg0 : 0 < Int.gcd (g 0 0) (g 1 0) := by
    rcases Nat.eq_zero_or_pos (Int.gcd (g 0 0) (g 1 0)) with h | h
    · exact absurd (Int.gcd_eq_zero_iff.mp h) hpr
    · exact h
  set e : ℤ := (Int.gcd (g 0 0) (g 1 0) : ℤ) with he
  have he0 : 0 < e := by rw [he]; exact_mod_cast hg0
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left (g 0 0) (g 1 0)
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right (g 0 0) (g 1 0)
  rw [← he] at hp hr
  have hbz := Int.gcd_eq_gcd_ab (g 0 0) (g 1 0)
  rw [← he] at hbz
  set s := Int.gcdA (g 0 0) (g 1 0)
  set t := Int.gcdB (g 0 0) (g 1 0)
  have hB : s * p' + t * r' = 1 := by
    refine mul_left_cancel₀ he0.ne' ?_
    linear_combination (-s) * hp + (-t) * hr - hbz
  obtain ⟨γ0, hγ0⟩ := sl_mk !![s, t; -r', p'] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  obtain ⟨γ0i, hγ0i⟩ := sl_mk !![p', -t; r', s] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  set b := s * g 0 1 + t * g 1 1
  set d := -r' * g 0 1 + p' * g 1 1
  have hA : (γ0 : M2) * g = !![e, b; 0, d] := by
    conv_lhs => rw [Matrix.eta_fin_two g]
    rw [hγ0, Matrix.mul_fin_two]
    exact m2_ext (by linear_combination s * hp + t * hr + e * hB) rfl
      (by linear_combination (-r') * hp + p' * hr) rfl
  have hNd : N = e * d := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, γ0.prop, one_mul, Matrix.det_fin_two_of] at h
    rw [hNdef, h]; ring
  have hd0 : 0 < d := by
    rw [hNd] at hN; exact pos_of_mul_pos_right hN he0.le
  have hPA : Prim (!![e, b; 0, d] : M2) := hA ▸ prim_mulL γ0 hg
  obtain ⟨x, hx⟩ := lift_cop e b d hd0 he0 (fun k h1 h2 h3 => hPA k (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]))
  obtain ⟨u, s', hus⟩ := hx
  obtain ⟨γ1, hγ1⟩ := sl_mk !![x, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨γ1i, hγ1i⟩ := sl_mk !![0, 1; -1, x] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨γ2, hγ2⟩ := sl_mk !![e * x + b, -s'; d, u] (by rw [Matrix.det_fin_two_of]; linear_combination hus)
  obtain ⟨Sm, hSm⟩ := sl_mk !![0, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨Si, hSi⟩ := sl_mk !![0, 1; -1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨T', hT'⟩ := sl_mk !![1, -(u * e); 0, 1] (by rw [Matrix.det_fin_two_of]; ring)
  have h1 : (γ0i : M2) * (γ0 : M2) = 1 := by
    rw [hγ0i, hγ0, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact m2_ext (by linear_combination hB) (by ring) (by ring) (by linear_combination hB)
  have h2 : (γ1 : M2) * (γ1i : M2) = 1 := by
    rw [hγ1, hγ1i, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact m2_ext (by ring) (by ring) (by ring) (by ring)
  have h3 : (!![e, b; 0, d] : M2) * (γ1 : M2) =
      (γ2 : M2) * ((Sm : M2) * dg N * (Si : M2) * (T' : M2)) := by
    rw [hγ1, hγ2, hSm, hSi, hT', dg]
    simp only [Matrix.mul_fin_two]
    exact m2_ext (by ring) (by linear_combination e * hus + s' * hNd) (by ring)
      (by linear_combination (-u) * hNd)
  refine ⟨Si * T' * γ1i, γ0i * γ2 * Sm, ?_⟩
  calc g = ((γ0i : M2) * (γ0 : M2)) * g * ((γ1 : M2) * (γ1i : M2)) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = (γ0i : M2) * (((γ0 : M2) * g) * (γ1 : M2)) * (γ1i : M2) := by
        simp only [Matrix.mul_assoc]
    _ = (γ0i : M2) * ((γ2 : M2) * ((Sm : M2) * dg N * (Si : M2) * (T' : M2))) * (γ1i : M2) := by
        rw [hA, h3]
    _ = _ := by simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

end ZilberPinkModularCurves.J.MatrixRelationBasics

namespace ZilberPinkModularCurves.J.MatrixRelationBasics

theorem disc_neg {τ : ℂ} (hτ : 0 < τ.im) {a b c : ℤ} (ha : a ≠ 0)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : b ^ 2 - 4 * a * c < 0 := by
  have h1 : ((2 * a : ℂ) * τ + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    push_cast; linear_combination (4 * (a : ℂ)) * hq
  have him : ((2 * a : ℂ) * τ + b).im = 2 * a * τ.im := by simp [Complex.mul_im]
  have e1 : (((2 * a : ℂ) * τ + b) ^ 2).im = 0 := by rw [h1, Complex.intCast_im]
  have e2 : (((2 * a : ℂ) * τ + b) ^ 2).re = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
    rw [h1, Complex.intCast_re]
  rw [sq, Complex.mul_im] at e1
  rw [sq, Complex.mul_re] at e2
  have hwi : ((2 * a : ℂ) * τ + b).im ≠ 0 := by
    rw [him]; have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hτ.ne'
  have hwr : ((2 * a : ℂ) * τ + b).re = 0 := by
    have : 2 * ((2 * a : ℂ) * τ + b).re * ((2 * a : ℂ) * τ + b).im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hwi
  have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by
    rw [← e2, hwr]; nlinarith [mul_self_pos.mpr hwi]
  exact_mod_cast this

theorem quadraticPointFixingMatrix_holds : ZilberPinkModularCurves.J.QuadraticPointFixingMatrix := by
  intro τ a b c κ hτ ha hq hprim hk
  have hD := disc_neg hτ ha hq
  have hdet := det_cmMat a b c κ
  obtain ⟨P, hP⟩ : ∃ P, P = a * c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ * κ := ⟨_, rfl⟩
  have hi : 2 ≤ (cmMat a b c κ).det ∧ |b ^ 2 - 4 * a * c| ≤ 4 * (cmMat a b c κ).det ∧
      (cmMat a b c κ).det ≤ |b ^ 2 - 4 * a * c| := by
    rw [abs_of_neg hD, hdet]
    rcases hk with hk | hk
    · have hb : b = 2 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 4 - 8 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 2 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
    · have hb : b = 3 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 9 - 12 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 3 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
  refine ⟨⟨by omega, ?_⟩, ?_, ?_, hi.2.2⟩
  · simp only [cmMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; linear_combination (-1 : ℂ) * hq
  · intro d hd
    have h00 := hd 0 0; have h01 := hd 0 1; have h10 := hd 1 0; have h11 := hd 1 1
    simp only [cmMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
    refine hprim d h10 ?_ (dvd_neg.mp h01)
    have := dvd_sub h11 h00; rwa [add_sub_cancel_left] at this
  · rw [max_le_iff]
    constructor
    · exact_mod_cast hi.1
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by linarith [hi.2.1] : |b ^ 2 - 4 * a * c| ≤ (cmMat a b c κ).det * 4)

end ZilberPinkModularCurves.J.MatrixRelationBasics

namespace ZilberPinkModularCurves.J.MatrixRelationBasics

open UpperHalfPlane
open scoped MatrixGroups

theorem mobiusRel_comp {g h : M2} {z w u : ℂ} (h1 : MobiusRel g z w) (h2 : MobiusRel h w u) : MobiusRel (h * g) z u := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h2.1 h1.1, ?_⟩
  have e1 := h1.2; have e2 := h2.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  linear_combination ((h 0 0 : ℂ) - u * (h 1 0 : ℂ)) * e1 +
    ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) * e2

theorem den_ne0 {g : M2} {z : ℂ} (hz : 0 < z.im) (hdet : g.det ≠ 0) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h0
  have i0 := congrArg Complex.im h0
  simp at i0
  have hc : g 1 0 = 0 := by
    rcases i0 with i0 | i0
    · exact_mod_cast i0
    · linarith
  have hd : (g 1 1 : ℂ) = 0 := by rw [hc] at h0; simpa using h0
  have hd' : g 1 1 = 0 := by exact_mod_cast hd
  rw [Matrix.det_fin_two, hc, hd'] at hdet; simp at hdet

theorem den_ne {g : M2} {z w : ℂ} (hz : 0 < z.im) (h : MobiusRel g z w) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := den_ne0 hz h.1.ne'

theorem mobiusRel_unique {g : M2} {z w w' : ℂ} (hz : 0 < z.im) (h : MobiusRel g z w) (h' : MobiusRel g z w') :
    w = w' := by
  have hd := den_ne hz h
  have e : w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = w' * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    rw [← h.2, ← h'.2]
  exact mul_right_cancel₀ hd e

theorem mobiusRel_smul (γ : SL(2, ℤ)) (τ : ℍ) : MobiusRel (γ : M2) τ ((γ • τ : ℍ) : ℂ) := by
  refine ⟨by rw [γ.prop]; norm_num, ?_⟩
  have hd : ((γ : M2) 1 0 : ℂ) * τ + ((γ : M2) 1 1 : ℂ) ≠ 0 :=
    den_ne0 τ.im_pos (by rw [γ.prop]; norm_num)
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_mul_cancel₀ _ hd]

theorem matrixRel_diagonal_nat_mul (N : ℕ) (hN : 0 < N) (τ : ℂ) : MobiusRel (dg N) τ ((N : ℂ) * τ) := by
  refine ⟨by rw [det_levelDiagonal]; exact_mod_cast hN, ?_⟩
  simp [dg]

theorem jC_eq_jF_mk {z : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) : modularJComplex₂ z = modularJ ⟨z, hz⟩ := by
  unfold modularJComplex₂; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem jInvariant_specialLinear_smul (γ : SL(2, ℤ)) (τ : ℍ) : modularJ (γ • τ) = modularJ τ := (JInvariantExpansion.transf γ τ).1

theorem cont_prim {g : M2} (h : Prim g) : cont g = 1 := by
  have hd : ∀ i j, (cont g : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have := Int.isUnit_iff.mp (h _ hd)
  omega

theorem modularRelOfMatrix_holds : ZilberPinkModularCurves.J.ModularRelOfMatrix := by
  intro g z w hz hM
  set c0 := cont g with hc0
  have hd : ∀ i j, (c0 : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have hc0p : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · exfalso
      have h0 : ∀ i j, g i j = 0 := fun i j => by
        have := hd i j; rw [h, Nat.cast_zero, zero_dvd_iff] at this; exact this
      have := hM.1; rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at this; simp at this
    · exact h
  set g0 : M2 := Matrix.of fun i j => g i j / c0 with hg0
  have hgg : ∀ i j, g i j = c0 * g0 i j := fun i j => by
    rw [hg0, Matrix.of_apply, Int.mul_ediv_cancel' (hd i j)]
  have hdet : g.det = (c0 : ℤ) ^ 2 * g0.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1]; ring
  have hc0z : (c0 : ℤ) ≠ 0 := by exact_mod_cast hc0p.ne'
  have hN : g.det / (c0 : ℤ) ^ 2 = g0.det := by
    rw [hdet, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hc0z)]
  have hpos : 0 < g0.det := by
    have := hM.1; rw [hdet] at this; exact pos_of_mul_pos_right this (by positivity)
  have hP0 : Prim g0 := by
    intro k hk
    have h1 : ∀ i j, (k.natAbs * c0 : ℕ) ∣ (g i j).natAbs := fun i j => by
      rw [hgg i j, Int.natAbs_mul, mul_comm]; exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (hk i j))
    have h2 : k.natAbs * c0 ∣ c0 := by
      rw [hc0]; unfold cont
      refine Nat.dvd_gcd ?_ ?_ <;> (rw [Int.natAbs_natCast]) <;> refine Nat.dvd_gcd ?_ ?_
      · exact h1 0 0
      · exact h1 0 1
      · exact h1 1 0
      · exact h1 1 1
    have h3 : k.natAbs ∣ 1 := by
      have := Nat.le_of_dvd hc0p h2
      have hk0 : k.natAbs ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at h2; omega
      have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero hk0]
      rw [this]
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h3)
  have hM0 : MobiusRel g0 z w := by
    refine ⟨hpos, ?_⟩
    have e := hM.2
    rw [hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1] at e
    push_cast at e
    have hc : (c0 : ℂ) ≠ 0 := by exact_mod_cast hc0p.ne'
    refine mul_left_cancel₀ hc ?_
    linear_combination e
  obtain ⟨γ, γ', hγ⟩ := ZilberPinkModularCurves.J.MatrixRelationBasics.j5a g0 hP0 hpos
  rw [hN]
  set τ : ℍ := γ • (⟨z, hz⟩ : ℍ)
  have hn : 0 < g0.det.toNat := by omega
  set τ' : ℍ := ⟨(g0.det.toNat : ℂ) * τ, by
    rw [Complex.mul_im]; simp; exact mul_pos (by exact_mod_cast hn) τ.im_pos⟩
  have h1 : MobiusRel (γ : M2) z τ := mobiusRel_smul γ ⟨z, hz⟩
  have h2 : MobiusRel (dg g0.det) (τ : ℂ) τ' := by
    have := matrixRel_diagonal_nat_mul _ hn τ; rw [Int.toNat_of_nonneg hpos.le] at this; exact this
  have h3 := mobiusRel_comp (mobiusRel_comp h1 h2) (mobiusRel_smul γ' τ')
  rw [← Matrix.mul_assoc, ← hγ] at h3
  have hw := mobiusRel_unique hz hM0 h3
  refine ⟨τ, τ', rfl, ?_, ?_⟩
  · rw [jC_eq_jF_mk hz, jInvariant_specialLinear_smul]
  · rw [hw, jC_coe_eq_jF, jInvariant_specialLinear_smul]

end ZilberPinkModularCurves.J.MatrixRelationBasics

namespace ZilberPinkModularCurves.J.MatrixRelationBasics

open UpperHalfPlane
open scoped MatrixGroups

theorem modRel_pos {N : ℕ} {x y : ℂ} (h : ModRel N x y) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exact absurd (h0 ▸ h) (ZilberPinkModularCurves.not_modRel_zero x y)
  · exact h0

theorem mobiusRel_inv (γ : SL(2, ℤ)) (τ : ℍ) : MobiusRel ((γ⁻¹ : SL(2, ℤ)) : M2) ((γ • τ : ℍ) : ℂ) τ := by
  have := mobiusRel_smul γ⁻¹ (γ • τ); rwa [inv_smul_smul] at this

theorem matrixOfModularRel_of_jFibres (h3c : ZilberPinkModularCurves.P.J3c) : ZilberPinkModularCurves.J.MatrixOfModularRel := by
  intro N z w hz hw ⟨τ, τ', hτ', hx, hy⟩
  have hN := modRel_pos ⟨τ, τ', hτ', hx, hy⟩
  obtain ⟨γ1, h1⟩ := h3c τ ⟨z, hz⟩ (by rw [← hx, jC_eq_jF_mk hz])
  obtain ⟨γ2, h2⟩ := h3c τ' ⟨w, hw⟩ (by rw [← hy, jC_eq_jF_mk hw])
  refine ⟨(γ2 : M2) * (dg N * ((γ1⁻¹ : SL(2, ℤ)) : M2)), ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]; exact prim_mulR _ (prim_mulL _ (primitive_levelDiagonal _))
  · rw [Matrix.det_mul, Matrix.det_mul, γ2.prop, (γ1⁻¹).prop, det_levelDiagonal]; ring
  · have a1 := mobiusRel_inv γ1 τ
    rw [← h1] at a1
    have a2 := matrixRel_diagonal_nat_mul N hN τ; rw [← hτ'] at a2
    have a3 := mobiusRel_smul γ2 τ'; rw [← h2] at a3
    exact mobiusRel_comp (mobiusRel_comp a1 a2) a3

theorem modularRelSymm_holds : ZilberPinkModularCurves.J.ModularRelSymm := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := modRel_pos ⟨τ, τ', hτ', hx, hy⟩
  refine ⟨ModularGroup.S • τ', ModularGroup.S • τ, ?_, ?_, ?_⟩
  · rw [modular_S_smul, modular_S_smul]
    show (-(τ : ℂ))⁻¹ = (N : ℂ) * (-(τ' : ℂ))⁻¹
    rw [hτ']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have := τ.ne_zero
    field_simp
  · rw [hy, jInvariant_specialLinear_smul]
  · rw [hx, jInvariant_specialLinear_smul]

theorem modularRelTrans_of_jFibres (h3c : ZilberPinkModularCurves.P.J3c) : ZilberPinkModularCurves.J.ModularRelTrans := by
  intro N M x y w ⟨τ, τ1, h1, hx, hy⟩ ⟨σ, σ1, h2, hy', hw⟩
  have hN := modRel_pos ⟨τ, τ1, h1, hx, hy⟩
  have hM := modRel_pos ⟨σ, σ1, h2, hy', hw⟩
  obtain ⟨γ, hγ⟩ := h3c τ1 σ (by rw [← hy, ← hy'])
  have a1 := matrixRel_diagonal_nat_mul N hN τ; rw [← h1] at a1
  have a2 := mobiusRel_smul γ τ1; rw [← hγ] at a2
  have a3 := matrixRel_diagonal_nat_mul M hM σ; rw [← h2] at a3
  have := modularRelOfMatrix_holds _ _ _ τ.im_pos (mobiusRel_comp (mobiusRel_comp a1 a2) a3)
  rw [jC_coe_eq_jF, jC_coe_eq_jF, ← hx, ← hw] at this
  exact ⟨_, this⟩

def Quad (τ : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

theorem quadratic_of_mobiusRel {g : M2} {σ τ : ℂ} (hτ : 0 < τ.im) (h : MobiusRel g σ τ) (hq : Quad σ) : Quad τ := by
  obtain ⟨a, b, c, ha, hq⟩ := hq
  set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
  have hσ : (p : ℂ) * σ + q = τ * (r * σ + s) := h.2
  set A := a * s ^ 2 - b * s * r + c * r ^ 2
  set B := -2 * a * s * q + b * (s * p + q * r) - 2 * c * p * r
  set C := a * q ^ 2 - b * q * p + c * p ^ 2
  have hE : (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0 := by
    simp only [A, B, C]; push_cast
    linear_combination (((p : ℂ) - r * τ) ^ 2) * hq +
      (-((a : ℂ) * ((s : ℂ) * τ - q + ((p : ℂ) - r * τ) * σ) + (b : ℂ) * ((p : ℂ) - r * τ))) * hσ
  have hdet : g.det ^ 2 * a = A * p ^ 2 + B * p * r + C * r ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [A, B, C, p, q, r, s]; ring
  refine ⟨A, B, C, ?_, hE⟩
  intro hA
  rw [hA] at hE; simp at hE
  have i1 := congrArg Complex.im hE; simp at i1
  have hB : B = 0 := by
    rcases i1 with i1 | i1
    · exact_mod_cast i1
    · linarith
  rw [hB] at hE; simp at hE
  have hC : C = 0 := by exact_mod_cast hE
  rw [hA, hB, hC] at hdet
  have h0 : g.det ^ 2 * a = 0 := by simpa using hdet
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) h.1.ne'
  · exact ha h0

theorem isCMValue_iff_quadratic (x : ℂ) : IsCMValue x ↔ ∃ τ : ℍ, Quad τ ∧ x = modularJ τ :=
  ⟨fun ⟨τ, a, b, c, ha, hq, hx⟩ => ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩,
    fun ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩ => ⟨τ, a, b, c, ha, hq, hx⟩⟩

theorem quadratic_of_modularJ_eq (h3c : ZilberPinkModularCurves.P.J3c) {σ τ : ℍ} (h : modularJ σ = modularJ τ) (hq : Quad σ) : Quad τ := by
  obtain ⟨γ, hγ⟩ := h3c σ τ h
  have := mobiusRel_smul γ σ; rw [← hγ] at this
  exact quadratic_of_mobiusRel τ.im_pos this hq

theorem modularRelPreservesCM_of_jFibres (h3c : ZilberPinkModularCurves.P.J3c) : ZilberPinkModularCurves.J.ModularRelPreservesCM := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := modRel_pos ⟨τ, τ', hτ', hx, hy⟩
  rw [isCMValue_iff_quadratic, isCMValue_iff_quadratic]
  constructor
  · rintro ⟨σ, hq, hσ⟩
    have q1 := quadratic_of_modularJ_eq h3c (hσ.symm.trans hx) hq
    have a1 := matrixRel_diagonal_nat_mul N hN τ; rw [← hτ'] at a1
    exact ⟨τ', quadratic_of_mobiusRel τ'.im_pos a1 q1, hy⟩
  · rintro ⟨σ, hq, hσ⟩
    have q1 := quadratic_of_modularJ_eq h3c (hσ.symm.trans hy) hq
    have a1 : MobiusRel (!![1, 0; 0, (N : ℤ)] : M2) τ' τ := by
      refine ⟨by rw [Matrix.det_fin_two_of]; simp; exact hN, ?_⟩
      simp [hτ']; ring
    exact ⟨τ, quadratic_of_mobiusRel τ.im_pos a1 q1, hx⟩

end ZilberPinkModularCurves.J.MatrixRelationBasics

namespace ZilberPinkModularCurves.J.MatrixRelationBasics

open UpperHalfPlane
open scoped MatrixGroups

theorem natAbs_one {k : ℤ} {g : ℕ} (hg : 0 < g) (h : k.natAbs * g ∣ g) : IsUnit k := by
  have h1 := Nat.le_of_dvd hg h
  have hk0 : k.natAbs ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at h; omega
  have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero hk0]
  exact Int.isUnit_iff_natAbs_eq.mpr this

theorem prim_reduce {a b c : ℤ} (ha : a ≠ 0) : ∃ a' b' c' k : ℤ, k ≠ 0 ∧ a = k * a' ∧ b = k * b' ∧
    c = k * c' ∧ ∀ d : ℤ, d ∣ a' → d ∣ b' → d ∣ c' → IsUnit d := by
  have hg : 0 < Int.gcd a (Int.gcd b c) := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a (Int.gcd b c)
  obtain ⟨b', hb'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_left b c)
  obtain ⟨c', hc'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_right b c)
  refine ⟨a', b', c', _, by exact_mod_cast hg.ne', ha', hb', hc', ?_⟩
  intro d h1 h2 h3
  have k : ∀ {y y' : ℤ}, y = (Int.gcd a (Int.gcd b c) : ℤ) * y' → d ∣ y' →
      ((d.natAbs * Int.gcd a (Int.gcd b c) : ℕ) : ℤ) ∣ y := by
    intro y y' hy hd
    rw [hy, Nat.cast_mul, mul_comm (d.natAbs : ℤ)]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mpr hd)
  exact natAbs_one hg (Int.dvd_gcd (k ha' h1)
    (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (k hb' h2) (k hc' h3))))

theorem isCMIffModularRelSelf_of_jFibres (h3c : ZilberPinkModularCurves.P.J3c) : ZilberPinkModularCurves.J.IsCMIffModularRelSelf := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨a', b', c', k, hk, rfl, rfl, rfl, hp⟩ := prim_reduce (b := b) (c := c) ha
    have ha' : a' ≠ 0 := by rintro rfl; simp at ha
    have hq' : (a' : ℂ) * τ ^ 2 + (b' : ℂ) * τ + (c' : ℂ) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      refine mul_left_cancel₀ hk' ?_
      push_cast at hq; linear_combination hq
    obtain ⟨h1, h2, h3, -⟩ := quadraticPointFixingMatrix_holds τ a' b' c' ((3 - b') / 2) τ.im_pos ha' hq' hp (by omega)
    have h4 := modularRelOfMatrix_holds _ _ _ τ.im_pos h1
    rw [cont_prim h2, Nat.cast_one, one_pow, Int.ediv_one, jC_coe_eq_jF, ← hx] at h4
    refine ⟨_, ?_, h4⟩
    have h5 : (2 : ℝ) ≤ ((cmMat a' b' c' ((3 - b') / 2)).det : ℝ) := le_trans (le_max_left _ _) h3
    have h6 : (2 : ℤ) ≤ (cmMat a' b' c' ((3 - b') / 2)).det := by exact_mod_cast h5
    omega
  · rintro ⟨N, hN2, τ, τ', hτ', hx, hy⟩
    obtain ⟨γ, hγ⟩ := h3c τ' τ (by rw [← hy, ← hx])
    have hN : 0 < N := by omega
    have a1 := matrixRel_diagonal_nat_mul N hN τ; rw [← hτ'] at a1
    have a2 := mobiusRel_smul γ τ'; rw [← hγ] at a2
    have a3 := mobiusRel_comp a1 a2
    have hP : Prim ((γ : M2) * dg N) := prim_mulL _ (primitive_levelDiagonal _)
    have hdet : ((γ : M2) * dg N).det = N := by rw [Matrix.det_mul, γ.prop, det_levelDiagonal, one_mul]
    set hm := (γ : M2) * dg N
    have e := a3.2
    rw [isCMValue_iff_quadratic]
    refine ⟨τ, ?_, hx⟩
    by_cases hc : hm 1 0 = 0
    · exfalso
      have e' : ((hm 1 1 - hm 0 0 : ℤ) : ℂ) * τ = (hm 0 1 : ℂ) := by
        rw [hc] at e; push_cast at e ⊢; linear_combination -e
      have i1 := congrArg Complex.im e'
      rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.intCast_im, zero_mul,
        add_zero] at i1
      have hd : hm 1 1 = hm 0 0 := by
        rcases mul_eq_zero.mp i1 with h | h
        · have : hm 1 1 - hm 0 0 = 0 := by exact_mod_cast h
          omega
        · exact absurd h τ.im_pos.ne'
      rw [hd, sub_self, Int.cast_zero, zero_mul] at e'
      have hb : hm 0 1 = 0 := by exact_mod_cast e'.symm
      have hu := hP (hm 0 0) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd])
      rw [Matrix.det_fin_two, hb, hc, hd] at hdet
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at hdet <;> omega
    · exact ⟨hm 1 0, hm 1 1 - hm 0 0, -hm 0 1, hc, by push_cast; linear_combination -e⟩

theorem indep_one {τ : ℂ} (hτ : 0 < τ.im) : LinearIndependent ℝ ![(1 : ℂ), τ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have i := congrArg Complex.im hst
  simp at i
  have ht : t = 0 := by
    rcases i with i | i
    · exact i
    · linarith
  subst ht; simp at hst; exact ⟨hst, rfl⟩

theorem latticeJInvariant_congr {L L' : PeriodPair} (h : L.lattice = L'.lattice) : ZilberPinkModularCurves.P.latticeJInvariant L = ZilberPinkModularCurves.P.latticeJInvariant L' := by
  have hG : L.G = L'.G := by funext n; unfold PeriodPair.G; rw [h]
  unfold ZilberPinkModularCurves.P.latticeJInvariant PeriodPair.g₂ PeriodPair.g₃; rw [hG]

theorem swap_pair (L : PeriodPair) :
    ∃ L' : PeriodPair, L'.ω₁ = L.ω₂ ∧ L'.ω₂ = L.ω₁ ∧ L'.lattice = L.lattice := by
  refine ⟨⟨L.ω₂, L.ω₁, ?_⟩, rfl, rfl, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have := LinearIndependent.pair_iff.mp L.indep t s (by rw [add_comm]; exact h)
    exact ⟨this.2, this.1⟩
  · show Submodule.span ℤ {L.ω₂, L.ω₁} = Submodule.span ℤ {L.ω₁, L.ω₂}
    rw [Set.pair_comm]

theorem omega_one_ne_zero₂ (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0; simpa using this

theorem im_ne (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have hz : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, hz, div_mul_cancel₀ _ (omega_one_ne_zero₂ L)]; simp)
  norm_num at this

theorem isCMIffLatticeEndomorphism_conditional (h3b : ZilberPinkModularCurves.P.J3b) : ZilberPinkModularCurves.J.IsCMIffLatticeEndomorphism := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨L, h1, h2⟩ : ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = τ :=
      ⟨⟨1, τ, indep_one τ.im_pos⟩, rfl, rfl⟩
    refine ⟨L, ?_, (a : ℂ) * τ, ?_, ?_⟩
    · rw [h3b.1 L (by rw [h1, h2, div_one]; exact τ.im_pos), h1, h2, div_one, jC_coe_eq_jF, hx]
    · rintro ⟨n, hn⟩
      have i1 := congrArg Complex.im hn
      rw [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero] at i1
      rcases mul_eq_zero.mp i1.symm with h | h
      · exact ha (by exact_mod_cast h)
      · exact τ.im_pos.ne' h
    · intro ω hω
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
      refine PeriodPair.mem_lattice.mpr ⟨-n * c, a * m - n * b, ?_⟩
      rw [h1, h2]; push_cast; linear_combination (-(n : ℂ)) * hq
  · rintro ⟨L, hL, β, hβ, hmul⟩
    obtain ⟨L', hlat, hj, hpos⟩ : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
        ZilberPinkModularCurves.P.latticeJInvariant L' = ZilberPinkModularCurves.P.latticeJInvariant L ∧ 0 < (L'.ω₂ / L'.ω₁).im := by
      rcases lt_trichotomy (L.ω₂ / L.ω₁).im 0 with h | h | h
      · obtain ⟨L', e1, e2, e3⟩ := swap_pair L
        refine ⟨L', e3, latticeJInvariant_congr e3, ?_⟩
        rw [e1, e2, ← inv_div, Complex.inv_im]
        have : L.ω₂ / L.ω₁ ≠ 0 := fun h0 => im_ne L (by rw [h0]; simp)
        exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr this)
      · exact absurd h (im_ne L)
      · exact ⟨L, rfl, rfl, h⟩
    have hω := omega_one_ne_zero₂ L'
    have hω2 : L'.ω₂ = L'.ω₂ / L'.ω₁ * L'.ω₁ := by rw [div_mul_cancel₀ _ hω]
    have m1 := hmul _ (hlat ▸ L'.ω₁_mem_lattice); rw [← hlat] at m1
    have m2 := hmul _ (hlat ▸ L'.ω₂_mem_lattice); rw [← hlat] at m2
    obtain ⟨m, n, e1⟩ := PeriodPair.mem_lattice.mp m1
    obtain ⟨p, q, e2⟩ := PeriodPair.mem_lattice.mp m2
    set τ := L'.ω₂ / L'.ω₁
    rw [hω2] at e1 e2
    have hb1 : β = m + n * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e1)
    have hb2 : β * τ = p + q * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e2)
    have hn : n ≠ 0 := by
      rintro rfl; exact hβ ⟨m, by rw [hb1]; simp⟩
    have hτ : ((UpperHalfPlane.ofComplex τ : ℍ) : ℂ) = τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    refine ⟨UpperHalfPlane.ofComplex τ, n, m - q, -p, hn, ?_, ?_⟩
    · rw [hτ]; push_cast; linear_combination (-τ) * hb1 + hb2
    · rw [← hL, ← hj, h3b.1 L' hpos]; rfl

end ZilberPinkModularCurves.J.MatrixRelationBasics

namespace ZilberPinkModularCurves.J

theorem J5a_holds : J5a := MatrixRelationBasics.j5a
theorem modularRelOfMatrix_holds₂ : ModularRelOfMatrix := MatrixRelationBasics.modularRelOfMatrix_holds
theorem matrixOfModularRel_holds : MatrixOfModularRel := MatrixRelationBasics.matrixOfModularRel_of_jFibres J3c_holds
theorem J5b_holds : J5b := ⟨modularRelOfMatrix_holds₂, matrixOfModularRel_holds⟩
theorem modularRelSymm_holds₂ : ModularRelSymm := MatrixRelationBasics.modularRelSymm_holds
theorem modularRelTrans_holds : ModularRelTrans := MatrixRelationBasics.modularRelTrans_of_jFibres J3c_holds
theorem modularRelPreservesCM_holds : ModularRelPreservesCM := MatrixRelationBasics.modularRelPreservesCM_of_jFibres J3c_holds
theorem J5c_holds : J5c := ⟨modularRelSymm_holds₂, modularRelTrans_holds, modularRelPreservesCM_holds⟩
theorem quadraticPointFixingMatrix_holds₂ : QuadraticPointFixingMatrix := MatrixRelationBasics.quadraticPointFixingMatrix_holds
theorem isCMIffModularRelSelf_holds : IsCMIffModularRelSelf := MatrixRelationBasics.isCMIffModularRelSelf_of_jFibres J3c_holds
theorem isCMIffLatticeEndomorphism_holds : IsCMIffLatticeEndomorphism := MatrixRelationBasics.isCMIffLatticeEndomorphism_conditional latticeJInvariant_holds
theorem J5d_holds : J5d := ⟨quadraticPointFixingMatrix_holds₂, isCMIffModularRelSelf_holds, isCMIffLatticeEndomorphism_holds⟩
theorem J5_holds : J5 := ⟨J5a_holds, J5b_holds, J5c_holds, J5d_holds⟩

end ZilberPinkModularCurves.J
