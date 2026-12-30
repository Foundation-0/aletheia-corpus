import Mathlib
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G.LegendreParameterAndFactorials

open Finset PowerSeries

theorem iter_add {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_add, ih]

theorem iter_zero {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) :
    (⇑D)^[n] (0 : A) = 0 :=
  Function.iterate_fixed (map_zero D) n

theorem iter_one_succ {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) :
    (⇑D)^[n + 1] (1 : A) = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero, iter_zero]

theorem iter_leibniz {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a * b) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑D)^[ij.1] a * (⇑D)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, nsmul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ij hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

theorem choose_fac {O : Type} [CommRing O] (i j : ℕ) :
    ((i + j).choose i : O) * (Nat.factorial i : O) * (Nat.factorial j : O) =
      (Nat.factorial (i + j) : O) := by
  rw [Nat.choose_symm_add]
  have h := congrArg (fun n : ℕ => (n : O)) (Nat.add_choose_mul_factorial_mul_factorial i j)
  push_cast at h
  exact h

noncomputable def trunc {A O : Type} [CommRing A] [CommRing O] (D : Derivation ℤ A A)
    (α : A →+* O) (T : ℕ) (b : A) : Polynomial O :=
  ∑ j ∈ range T, Polynomial.C (α ((⇑D)^[j] b) * Ring.inverse (Nat.factorial j : O)) *
    Polynomial.X ^ j

theorem coeff_trunc {A O : Type} [CommRing A] [CommRing O] (D : Derivation ℤ A A)
    (α : A →+* O) (T : ℕ) (b : A) (n : ℕ) :
    (trunc D α T b).coeff n =
      if n < T then α ((⇑D)^[n] b) * Ring.inverse (Nat.factorial n : O) else 0 := by
  rw [trunc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [mem_range]

theorem mk_eval_eq {O : Type} [CommRing O] (t : O) (T : ℕ) {p q : Polynomial O}
    (h : Polynomial.X ^ T ∣ p - q) :
    Ideal.Quotient.mk (Ideal.span {t ^ T}) (p.eval t) =
      Ideal.Quotient.mk (Ideal.span {t ^ T}) (q.eval t) := by
  rw [Ideal.Quotient.eq, ← Polynomial.eval_sub, Ideal.mem_span_singleton]
  simpa using Polynomial.eval_dvd (x := t) h

theorem isUnit_fac {O : Type} [CommRing O] {T j : ℕ} (hT : IsUnit (Nat.factorial T : O))
    (hj : j ≤ T) : IsUnit (Nat.factorial j : O) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hj)) hT

theorem inv_fac_mul {O : Type} [CommRing O] (i j : ℕ) (ui : IsUnit (Nat.factorial i : O))
    (uj : IsUnit (Nat.factorial j : O)) (ud : IsUnit (Nat.factorial (i + j) : O)) :
    ((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O) =
      Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) := by
  have h := choose_fac (O := O) i j
  calc ((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O)
      = ((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O) *
          (Ring.inverse (Nat.factorial i : O) * (Nat.factorial i : O)) *
          (Ring.inverse (Nat.factorial j : O) * (Nat.factorial j : O)) := by
        rw [Ring.inverse_mul_cancel _ ui, Ring.inverse_mul_cancel _ uj]; ring
    _ = Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) *
          (((i + j).choose i : O) * (Nat.factorial i : O) * (Nat.factorial j : O)) *
          Ring.inverse (Nat.factorial (i + j) : O) := by ring
    _ = Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) *
          ((Nat.factorial (i + j) : O) * Ring.inverse (Nat.factorial (i + j) : O)) := by
        rw [h]; ring
    _ = Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) := by
        rw [Ring.mul_inverse_cancel _ ud, mul_one]

noncomputable def serHom {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L]
    (D : Derivation ℤ A A) (α : A →+* L) : A →+* PowerSeries L where
  toFun := derivSeries D α
  map_one' := by
    ext n
    rcases n with _ | n
    · simp [derivSeries]
    · simp [derivSeries, iter_one_succ]
  map_mul' := by
    intro a b
    ext n
    simp only [derivSeries, coeff_mul, coeff_mk]
    rw [iter_leibniz, map_sum, smul_sum]
    refine sum_congr rfl fun ij hij => ?_
    obtain ⟨i, j⟩ := ij
    have hn : i + j = n := mem_antidiagonal.1 hij
    subst hn
    rw [map_nsmul, map_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm]
    congr 1
    have h := choose_fac (O := ℚ) i j
    have hi : (Nat.factorial i : ℚ) ≠ 0 := by positivity
    have hj : (Nat.factorial j : ℚ) ≠ 0 := by positivity
    have hc : ((i + j).choose i : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
    rw [← h]
    field_simp
  map_zero' := by
    ext n
    simp [derivSeries]
  map_add' := by
    intro a b
    ext n
    simp [derivSeries, smul_add]

end IsogenyEstimate.G.LegendreParameterAndFactorials

namespace IsogenyEstimate.G

open Finset PowerSeries IsogenyEstimate.G.LegendreParameterAndFactorials

theorem G3i_holds : G3i := by
  intro A L _ _ _ D α
  refine ⟨⟨serHom D α, fun b => rfl⟩, ?_⟩
  intro b
  ext n
  rw [coeff_derivative]
  simp only [derivSeries, coeff_mk]
  rw [← Function.iterate_succ_apply]
  have e : ((n : L) + 1) = ((n + 1 : ℕ) : L) := by push_cast; ring
  rw [e, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem derivSeriesCommutes_holds : DerivSeriesCommutes := by
  intro A _ _ D b
  ext j
  simp only [derivSeries, coeff_mk, RingHom.id_apply]
  rw [map_rat_smul, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem ringHomEqTaylorSeries_holds : RingHomEqTaylorSeries := by
  intro Y L _ _ _ D S hS Φ hΦ
  have hall : ∀ b, derivative (Φ b) = Φ (D b) := by
    intro b
    have hb : b ∈ Subring.closure S := hS ▸ Subring.mem_top b
    induction hb using Subring.closure_induction with
    | mem x hx => exact hΦ x hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | neg x _ hx => simp only [map_neg, hx]
    | mul x y _ _ hx hy => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hx, hy]
  have key : ∀ n b, coeff n (Φ b) =
      ((Nat.factorial n : ℚ))⁻¹ • constantCoeff (Φ ((⇑D)^[n] b)) := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      have h1 := coeff_derivative (Φ b) n
      rw [hall, ih, ← Function.iterate_succ_apply] at h1
      have e : coeff (n + 1) (Φ b) =
          ((n + 1 : ℚ))⁻¹ • (coeff (n + 1) (Φ b) * ((n : L) + 1)) := by
        rw [show ((n : L) + 1) = algebraMap ℚ L (n + 1) by simp, mul_comm, ← Algebra.smul_def,
          smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [e, ← h1, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
  intro b
  ext n
  rw [key]
  simp only [derivSeries, coeff_mk, RingHom.comp_apply]

end IsogenyEstimate.G

namespace IsogenyEstimate.G.LegendreParameterAndFactorials

open Finset PowerSeries

noncomputable def truncHom {A O : Type} [CommRing A] [CommRing O] (D : Derivation ℤ A A)
    (α : A →+* O) (t : O) (T : ℕ) (hT : IsUnit (Nat.factorial T : O)) :
    A →+* O ⧸ Ideal.span {t ^ T} where
  toFun b := Ideal.Quotient.mk _ ((trunc D α T b).eval t)
  map_one' := by
    show Ideal.Quotient.mk _ ((trunc D α T 1).eval t) = 1
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {t ^ T})), ← Polynomial.eval_one (x := t)]
    apply mk_eval_eq
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, Polynomial.coeff_one]
    rcases d with _ | d
    · simp
    · simp [iter_one_succ]
  map_mul' := by
    intro a b
    show Ideal.Quotient.mk _ ((trunc D α T (a * b)).eval t) =
      Ideal.Quotient.mk _ ((trunc D α T a).eval t) * Ideal.Quotient.mk _ ((trunc D α T b).eval t)
    rw [← map_mul, ← Polynomial.eval_mul]
    apply mk_eval_eq
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, Polynomial.coeff_mul, sub_eq_zero,
      iter_leibniz, map_sum, sum_mul]
    refine sum_congr rfl fun ij hij => ?_
    obtain ⟨i, j⟩ := ij
    have hn : i + j = d := mem_antidiagonal.1 hij
    subst hn
    have hi : i < T := by omega
    have hj : j < T := by omega
    rw [coeff_trunc, coeff_trunc, if_pos hi, if_pos hj, map_nsmul, map_mul, nsmul_eq_mul]
    have e := inv_fac_mul (O := O) i j (isUnit_fac hT hi.le) (isUnit_fac hT hj.le)
      (isUnit_fac hT hd.le)
    calc ((i + j).choose i : O) * (α ((⇑D)^[i] a) * α ((⇑D)^[j] b)) *
          Ring.inverse (Nat.factorial (i + j) : O)
        = α ((⇑D)^[i] a) * α ((⇑D)^[j] b) *
          (((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O)) := by ring
      _ = _ := by rw [e]; ring
  map_zero' := by
    show Ideal.Quotient.mk _ ((trunc D α T 0).eval t) = 0
    simp [trunc]
  map_add' := by
    intro a b
    show Ideal.Quotient.mk _ ((trunc D α T (a + b)).eval t) =
      Ideal.Quotient.mk _ ((trunc D α T a).eval t) + Ideal.Quotient.mk _ ((trunc D α T b).eval t)
    rw [← map_add, ← Polynomial.eval_add]
    congr 2
    simp only [trunc, iter_add, map_add, add_mul, sum_add_distrib]

end IsogenyEstimate.G.LegendreParameterAndFactorials

namespace IsogenyEstimate.G

open IsogenyEstimate.G.LegendreParameterAndFactorials in
theorem truncatedTaylorRingHom_holds : TruncatedTaylorRingHom := by
  intro A O _ _ D α t T hT
  refine ⟨truncHom D α t T hT, fun b => ?_⟩
  show Ideal.Quotient.mk _ ((trunc D α T b).eval t) = _
  congr 1
  rw [trunc, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

end IsogenyEstimate.G
