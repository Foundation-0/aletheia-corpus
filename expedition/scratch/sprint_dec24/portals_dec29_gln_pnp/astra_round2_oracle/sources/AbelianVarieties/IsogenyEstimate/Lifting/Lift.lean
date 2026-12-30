import Mathlib
import AbelianVarieties.IsogenyEstimate.Lifting.Statements
import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionValues
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationSeries
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationExtension
import AbelianVarieties.IsogenyEstimate.Lifting.TorsionLifting
import AbelianVarieties.IsogenyEstimate.Lifting.LiftingRing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L.VeluLiftCongruence

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem finsum_cstar_mults {Om : Type} [Field Om] [DecidableEq Om] {M : Type} [AddCommMonoid M]
    (l : Om) (T : (Leg l).toAffine.Point) (N : ℕ) (hN : addOrderOf T = N) (hN1 : 0 < N)
    (G : (Leg l).toAffine.Point → M) :
    ∑ᶠ S ∈ Cstar l (AddSubgroup.zmultiples T), G S = ∑ i ∈ Finset.Ioo 0 N, G (i • T) := by
  have hT : IsOfFinAddOrder T := by rw [← addOrderOf_pos_iff]; omega
  rw [← finsum_mem_coe_finset]
  symm
  apply finsum_mem_eq_of_bijOn (fun i : ℕ => i • T)
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi
      refine ⟨AddSubgroup.nsmul_mem_zmultiples T i, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro h0
      have := addOrderOf_le_of_nsmul_eq_zero hi.1 h0
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
      exact nsmul_injOn_Iio_addOrderOf (by simp only [Set.mem_Iio]; omega)
        (by simp only [Set.mem_Iio]; omega) hij
    · rintro S ⟨hS, hS0⟩
      rw [SetLike.mem_coe, hT.mem_zmultiples_iff_mem_range_addOrderOf] at hS
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      simp only [Finset.mem_range] at hi
      refine ⟨Nat.pos_of_ne_zero fun h0 => hS0 ?_, by omega⟩
      simp [h0]
  · intro i _; rfl

theorem map_inverse {A E : Type} [CommRing A] [Field E] (α : A →+* E) {u : A} (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, U.inv_mul, map_one])

theorem eval_derivative_legendreCubic_eq {R : Type} [CommRing R] (l u : R) :
    (derivative (fR l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [fR, derivative_mul, derivative_X, derivative_sub, derivative_C, derivative_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero]
  ring

theorem eval_fR {R : Type} [CommRing R] (l u : R) : (fR l).eval u = u * (u - 1) * (u - l) := by
  simp [fR]

section Vel

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 y1 : L} {hx : x1 ∈ O} {hy : y1 ∈ O}

theorem map_veluLift {E : Type} [Field E] [CharZero E] [DecidableEq E]
    (α : AA O x1 y1 hx hy →+* E) (N : ℕ) (hN1 : 0 < N)
    (hu2 : IsUnit (2 : AA O x1 y1 hx hy)) (hu3 : IsUnit (3 : AA O x1 y1 hx hy))
    (huN : IsUnit (N : AA O x1 y1 hx hy))
    (hul : IsUnit (lA O x1 y1 hx hy)) (hul1 : IsUnit (lA O x1 y1 hx hy - 1))
    (x y : E) (h : (Leg (α (lA O x1 y1 hx hy))).toAffine.Nonsingular x y)
    (hord : addOrderOf (Point.some x y h) = N)
    (hX : ∀ i, 0 < i → i < N → xc (i • Point.some x y h) = α (multipleCoordinates₂ O x1 y1 hx hy i).1)
    (i : Fin 5) :
    α (veluLift O x1 y1 hx hy N i) =
      vel (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) i := by
  have hord' : ord (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = N := by rw [ord, Nat.card_zmultiples, hord]
  have hsx : sx (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, α (multipleCoordinates₂ O x1 y1 hx hy j).1 := by
    rw [sx, finsum_cstar_mults _ _ N hord hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2]
  have ht1 : t1 (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (3 * α (multipleCoordinates₂ O x1 y1 hx hy j).1 ^ 2 -
      2 * (1 + α (lA O x1 y1 hx hy)) * α (multipleCoordinates₂ O x1 y1 hx hy j).1 + α (lA O x1 y1 hx hy)) := by
    rw [t1, finsum_cstar_mults _ _ N hord hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2, IsogenyEstimate.V.VeluTranslates.eval_df]
  have ht2 : t2 (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (2 * (α (multipleCoordinates₂ O x1 y1 hx hy j).1 *
      (α (multipleCoordinates₂ O x1 y1 hx hy j).1 - 1) * (α (multipleCoordinates₂ O x1 y1 hx hy j).1 - α (lA O x1 y1 hx hy))) +
      α (multipleCoordinates₂ O x1 y1 hx hy j).1 * (3 * α (multipleCoordinates₂ O x1 y1 hx hy j).1 ^ 2 -
      2 * (1 + α (lA O x1 y1 hx hy)) * α (multipleCoordinates₂ O x1 y1 hx hy j).1 + α (lA O x1 y1 hx hy))) := by
    rw [t2, finsum_cstar_mults _ _ N hord hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj
      rw [hX j hj.1 hj.2, IsogenyEstimate.V.VeluTranslates.eval_df, IsogenyEstimate.V.VeluTranslates.eval_f]
  have h27 : IsUnit (27 : AA O x1 y1 hx hy) := by
    have := hu3.pow 3; norm_num at this; exact this
  have h9 : IsUnit (9 * (N : AA O x1 y1 hx hy) ^ 2) := by
    have := (hu3.pow 2).mul (huN.pow 2)
    rwa [show (3 : AA O x1 y1 hx hy) ^ 2 = 9 by norm_num] at this
  have e2 : α 2 = 2 := map_ofNat α 2
  have e3 : α 3 = 3 := map_ofNat α 3
  have e4 : α 4 = 4 := map_ofNat α 4
  have e5 : α 5 = 5 := map_ofNat α 5
  have e7 : α 7 = 7 := map_ofNat α 7
  have e9 : α 9 = 9 := map_ofNat α 9
  have e27 : α 27 = 27 := map_ofNat α 27
  have h2n : IsUnit (2 * (N : AA O x1 y1 hx hy) ^ 3) := hu2.mul (huN.pow 3)
  have hll : IsUnit (2 * lA O x1 y1 hx hy * (lA O x1 y1 hx hy - 1)) := (hu2.mul hul).mul hul1
  fin_cases i <;>
    simp [veluLift, vel, P, p, Q, R, a, a2, hsx, ht1, ht2, hord', legendreDerivEval, eval_derivative_legendreCubic_eq, eval_fR,
      map_inverse α hu3, map_inverse α huN, map_inverse α h27, map_inverse α h9, map_inverse α h2n,
      map_inverse α hll, div_eq_mul_inv, e2, e3, e4, e5, e7, e9, e27]

end Vel


section Val

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

abbrev PlaceValuationSubring : ValuationSubring F := (w.valuation F).valuationSubring

theorem finitePlaceAbs_eq_one_iff (x : F) : Core.finitePlaceAbs w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.finitePlaceAbs, NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w))

theorem finitePlaceAbs_lt_one_iff (x : F) : Core.finitePlaceAbs w x < 1 ↔ w.valuation F x < 1 := by
  rw [Core.finitePlaceAbs, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_lt_coe]
  exact WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem finitePlaceAbs_le_one_iff (x : F) : Core.finitePlaceAbs w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.finitePlaceAbs, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem valuation_eq_one_iff_finitePlaceAbs_eq_one (x : F) : (PlaceValuationSubring w).valuation x = 1 ↔ Core.finitePlaceAbs w x = 1 := by
  rw [finitePlaceAbs_eq_one_iff, ((w.valuation F).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one]

theorem isUnit_of_finitePlaceAbs_eq_one (u : PlaceValuationSubring w) (h : Core.finitePlaceAbs w (u : F) = 1) : IsUnit u :=
  (ValuationSubring.valuation_eq_one_iff _ u).2 ((valuation_eq_one_iff_finitePlaceAbs_eq_one w _).2 h)

theorem finitePlaceAbs_unit_left {a b : F} (h : Core.finitePlaceAbs w (a * b) = 1) (ha : Core.finitePlaceAbs w a ≤ 1)
    (hb : Core.finitePlaceAbs w b ≤ 1) : Core.finitePlaceAbs w a = 1 := by
  simp only [Core.finitePlaceAbs, map_mul] at h ha hb ⊢
  have h0 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg a
  have h1 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg b
  nlinarith

def ValuationFiltration (i : ℕ) : Ideal (PlaceValuationSubring w) where
  carrier := {a | w.valuation F (a : F) ≤ WithZero.exp (-(i : ℤ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact le_trans (Valuation.map_add _ _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [show ((c * a : PlaceValuationSubring w) : F) = (c : F) * a from rfl, map_mul]
    exact le_trans (mul_le_of_le_one_left' c.2) ha

theorem valuationFiltration_one {a : PlaceValuationSubring w} (ha : a ∈ IsLocalRing.maximalIdeal (PlaceValuationSubring w)) : a ∈ ValuationFiltration w 1 := by
  have h := (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 ha
  show w.valuation F (a : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, Nat.cast_one, neg_add_cancel, WithZero.exp_zero]

theorem valuationFiltration_mul {i : ℕ} (hi : 1 ≤ i) {a b : PlaceValuationSubring w} (ha : a ∈ ValuationFiltration w i) (hb : b ∈ ValuationFiltration w i) :
    a * b ∈ ValuationFiltration w (i + 1) := by
  show w.valuation F ((a * b : PlaceValuationSubring w) : F) ≤ _
  rw [show ((a * b : PlaceValuationSubring w) : F) = (a : F) * b from rfl, map_mul]
  refine le_trans (mul_le_mul' ha hb) ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  push_cast; omega

theorem valuationFiltration_span (t : PlaceValuationSubring w) (ht : (t : F) ≠ 0) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a ∈ ValuationFiltration w n, a ∈ Ideal.span {t ^ k} := by
  have hv : w.valuation F (t : F) ≠ 0 := by simpa using ht
  refine ⟨(-((k : ℤ) * WithZero.log (w.valuation F (t : F)))).toNat + 1, by omega, fun a ha => ?_⟩
  have ha' : w.valuation F (a : F) ≤ w.valuation F ((t : F) ^ k) := by
    refine le_trans ha ?_
    rw [map_pow, ← WithZero.exp_log hv, ← WithZero.exp_nsmul, WithZero.exp_log hv,
      WithZero.exp_le_exp, nsmul_eq_mul]
    have := Int.self_le_toNat (-((k : ℤ) * WithZero.log (w.valuation F (t : F))))
    omega
  have htk : ((t : F) ^ k) ≠ 0 := pow_ne_zero _ ht
  have hmem : (a : F) / (t : F) ^ k ∈ PlaceValuationSubring w := by
    show w.valuation F _ ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 (by simpa using htk))).2 ha'
  refine (Ideal.mem_span_singleton').2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  show (a : F) / (t : F) ^ k * ((t ^ k : PlaceValuationSubring w) : F) = a
  rw [show ((t ^ k : PlaceValuationSubring w) : F) = (t : F) ^ k from rfl]
  field_simp

end Val

section Ring

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 y1 : L} {hx : x1 ∈ O} {hy : y1 ∈ O}

theorem localEval_algebraMap_eq (p : MvPolynomial (Fin 2) O) :
    al0 O x1 y1 hx hy (algebraMap _ _ p) = evT O x1 y1 hx hy p :=
  IsLocalization.lift_eq _ _

theorem algebraMap_liftingRing_eq_C (c : O) : algebraMap O (AA O x1 y1 hx hy) c =
    algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) (MvPolynomial.C c) := rfl

theorem localEval_algebraMap_const (c : O) : al0 O x1 y1 hx hy (algebraMap O _ c) = c := by
  rw [algebraMap_liftingRing_eq_C, localEval_algebraMap_eq]; simp [evT]

theorem isUnit_of_localEval_isUnit (b : AA O x1 y1 hx hy) (hb : IsUnit (al0 O x1 y1 hx hy b)) : IsUnit b := by
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (pT O x1 y1 hx hy).primeCompl b
  have hs : IsUnit (algebraMap _ (AA O x1 y1 hx hy) (s : MvPolynomial (Fin 2) O)) :=
    IsLocalization.map_units _ s
  have hp : p ∈ (pT O x1 y1 hx hy).primeCompl := by
    intro hmem
    have hu : IsUnit (evT O x1 y1 hx hy p) := by
      rw [← localEval_algebraMap_eq, ← hps, map_mul]; exact hb.mul (hs.map _)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (RingHom.mem_ker.1 hmem)
  have hpu := IsLocalization.map_units (AA O x1 y1 hx hy) (⟨p, hp⟩ : (pT O x1 y1 hx hy).primeCompl)
  exact isUnit_of_mul_isUnit_left (show IsUnit (b * _) by rw [hps]; exact hpu)

theorem liftRing_induction (Q : AA O x1 y1 hx hy → Prop) (hC : ∀ c : O, Q (algebraMap O _ c))
    (hX : Q (xA O x1 y1 hx hy)) (hY : Q (yA O x1 y1 hx hy))
    (hadd : ∀ a b, Q a → Q b → Q (a + b)) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (hdiv : ∀ a s, IsUnit s → Q s → Q (a * s) → Q a) (b : AA O x1 y1 hx hy) : Q b := by
  have hp : ∀ p : MvPolynomial (Fin 2) O, Q (algebraMap _ (AA O x1 y1 hx hy) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [← algebraMap_liftingRing_eq_C]; exact hC c
    | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul]; refine hmul _ _ hp ?_
      fin_cases n
      · exact hX
      · exact hY
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (pT O x1 y1 hx hy).primeCompl b
  exact hdiv b _ (IsLocalization.map_units _ s) (hp _) (by rw [hps]; exact hp p)

theorem deriv_inv_zero {A : Type} [CommRing A] (d : Derivation ℤ A A) {u : A} (hu : IsUnit u)
    (hd : d u = 0) : d (Ring.inverse u) = 0 := by
  have h1 : d (u * Ring.inverse u) = 0 := by
    rw [Ring.mul_inverse_cancel u hu, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at h1
  exact hu.mul_right_eq_zero.1 h1

theorem step {S : Type} [CommRing S] (γ1 γ2 : AA O x1 y1 hx hy →+* S) (J J' : Ideal S)
    (hJJ : ∀ a b, a ∈ J → b ∈ J → a * b ∈ J') (hδ : ∀ b, γ1 b - γ2 b ∈ J)
    (hO : ∀ c : O, γ1 (algebraMap O _ c) = γ2 (algebraMap O _ c))
    (d1 d2 : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy))
    (h1O : VanishesOnValuationSubring (O := O) d1) (h2O : VanishesOnValuationSubring (O := O) d2)
    (h1x : d1 (xA O x1 y1 hx hy) = 2 * yA O x1 y1 hx hy)
    (h1y : d1 (yA O x1 y1 hx hy) = legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy))
    (h2x : d2 (xA O x1 y1 hx hy) = 0) (h2y : d2 (yA O x1 y1 hx hy) = 1)
    (hy2 : IsUnit (2 * yA O x1 y1 hx hy)) (l hh : AA O x1 y1 hx hy) (hl : γ1 l = γ2 l)
    (h1l : d1 l = 0) (h2l : IsUnit (d2 l)) (hhh : γ1 hh = γ2 hh) (h1hh : IsUnit (d1 hh)) :
    ∀ b, γ1 b - γ2 b ∈ J' := by
  obtain ⟨u, hu⟩ : ∃ u, u = γ2 (Ring.inverse (2 * yA O x1 y1 hx hy)) *
      (γ1 (xA O x1 y1 hx hy) - γ2 (xA O x1 y1 hx hy)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (γ1 (yA O x1 y1 hx hy) - γ2 (yA O x1 y1 hx hy)) -
      γ2 (legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy)) * u := ⟨_, rfl⟩
  have hE : ∀ b, γ1 b - γ2 b - γ2 (d1 b) * u - γ2 (d2 b) * v ∈ J' := by
    refine liftRing_induction _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; rw [hO c, h1O c, h2O c]; simp
    · have h2 : γ2 (2 * yA O x1 y1 hx hy) * γ2 (Ring.inverse (2 * yA O x1 y1 hx hy)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hy2, map_one]
      have e : γ1 (xA O x1 y1 hx hy) - γ2 (xA O x1 y1 hx hy) - γ2 (d1 (xA O x1 y1 hx hy)) * u -
          γ2 (d2 (xA O x1 y1 hx hy)) * v = 0 := by
        rw [h1x, h2x, map_zero, hu]
        linear_combination (-(γ1 (xA O x1 y1 hx hy) - γ2 (xA O x1 y1 hx hy))) * h2
      rw [e]; exact J'.zero_mem
    · have e : γ1 (yA O x1 y1 hx hy) - γ2 (yA O x1 y1 hx hy) - γ2 (d1 (yA O x1 y1 hx hy)) * u -
          γ2 (d2 (yA O x1 y1 hx hy)) * v = 0 := by
        rw [h1y, h2y, map_one, hv]; ring
      rw [e]; exact J'.zero_mem
    · intro a b ha hb
      have e : γ1 (a + b) - γ2 (a + b) - γ2 (d1 (a + b)) * u - γ2 (d2 (a + b)) * v =
          (γ1 a - γ2 a - γ2 (d1 a) * u - γ2 (d2 a) * v) +
            (γ1 b - γ2 b - γ2 (d1 b) * u - γ2 (d2 b) * v) := by
        simp only [map_add]; ring
      rw [e]; exact J'.add_mem ha hb
    · intro a b ha hb
      have e : γ1 (a * b) - γ2 (a * b) - γ2 (d1 (a * b)) * u - γ2 (d2 (a * b)) * v =
          γ2 a * (γ1 b - γ2 b - γ2 (d1 b) * u - γ2 (d2 b) * v) +
            γ2 b * (γ1 a - γ2 a - γ2 (d1 a) * u - γ2 (d2 a) * v) +
            (γ1 a - γ2 a) * (γ1 b - γ2 b) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [e]
      exact J'.add_mem (J'.add_mem (J'.mul_mem_left _ hb) (J'.mul_mem_left _ ha))
        (hJJ _ _ (hδ a) (hδ b))
    · intro a s hs hsQ hasQ
      have e : γ2 s * (γ1 a - γ2 a - γ2 (d1 a) * u - γ2 (d2 a) * v) =
          (γ1 (a * s) - γ2 (a * s) - γ2 (d1 (a * s)) * u - γ2 (d2 (a * s)) * v) -
            γ2 a * (γ1 s - γ2 s - γ2 (d1 s) * u - γ2 (d2 s) * v) -
            (γ1 a - γ2 a) * (γ1 s - γ2 s) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [← Ideal.unit_mul_mem_iff_mem _ (hs.map γ2), e]
      exact J'.sub_mem (J'.sub_mem hasQ (J'.mul_mem_left _ hsQ)) (hJJ _ _ (hδ a) (hδ s))
  have hvJ : v ∈ J' := by
    have h := hE l
    rw [hl, h1l, map_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_mem_iff] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (h2l.map γ2)).1 h
  have huJ : u ∈ J' := by
    have h := hE hh
    rw [hhh, sub_self, zero_sub] at h
    have e : γ2 (d1 hh) * u = -(-(γ2 (d1 hh) * u) - γ2 (d2 hh) * v) - γ2 (d2 hh) * v := by ring
    refine (Ideal.unit_mul_mem_iff_mem _ (h1hh.map γ2)).1 ?_
    rw [e]; exact J'.sub_mem (J'.neg_mem h) (J'.mul_mem_left _ hvJ)
  intro b
  have e : γ1 b - γ2 b = (γ1 b - γ2 b - γ2 (d1 b) * u - γ2 (d2 b) * v) + γ2 (d1 b) * u +
      γ2 (d2 b) * v := by ring
  rw [e]; exact J'.add_mem (J'.add_mem (hE b) (J'.mul_mem_left _ huJ)) (J'.mul_mem_left _ hvJ)

end Ring

section Sums

theorem taylor_sum_of_derivation_eq_zero {A O : Type} [CommRing A] [CommRing O] (DA : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : DA b = 0) :
    ∑ j ∈ Finset.range (k + 1), α ((⇑DA)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) = α b := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, hb, IsogenyEstimate.G.LegendreParameterAndFactorials.iter_zero, map_zero, zero_mul, zero_mul]]
  simp

theorem taylor_sum_of_derivation_eq_one {A O : Type} [CommRing A] [CommRing O] (DA : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : DA b = 1) :
    ∑ j ∈ Finset.range (k + 2), α ((⇑DA)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) =
      α b + t := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hb,
      Derivation.map_one_eq_zero, IsogenyEstimate.G.LegendreParameterAndFactorials.iter_zero, map_zero, zero_mul, zero_mul]]
  simp [hb]
  ring

theorem some_congr {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {x y x' y' : E}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (ex : x = x') (ey : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst ex; subst ey; rfl

end Sums

section Cong

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem cong_all {x1 y1 : F} {hx : x1 ∈ PlaceValuationSubring w} {hy : y1 ∈ PlaceValuationSubring w} (N k : ℕ) (hk1 : 1 ≤ k)
    (β : AA (PlaceValuationSubring w) x1 y1 hx hy →+* PlaceValuationSubring w)
    (DA d1 dy : Derivation ℤ (AA (PlaceValuationSubring w) x1 y1 hx hy) (AA (PlaceValuationSubring w) x1 y1 hx hy))
    (tO : PlaceValuationSubring w) (ht0 : (tO : F) ≠ 0) (htm : tO ∈ IsLocalRing.maximalIdeal (PlaceValuationSubring w))
    (htO : tO = β (lA (PlaceValuationSubring w) x1 y1 hx hy) - al0 (PlaceValuationSubring w) x1 y1 hx hy (lA (PlaceValuationSubring w) x1 y1 hx hy))
    (ψ : AA (PlaceValuationSubring w) x1 y1 hx hy →+* PlaceValuationSubring w ⧸ Ideal.span {tO ^ k})
    (hψ : ∀ b, ψ b = Ideal.Quotient.mk _ (∑ j ∈ Finset.range k,
      al0 (PlaceValuationSubring w) x1 y1 hx hy ((⇑DA)^[j] b) * tO ^ j * Ring.inverse (j.factorial : PlaceValuationSubring w)))
    (hresb : ∀ b, β b - al0 (PlaceValuationSubring w) x1 y1 hx hy b ∈ IsLocalRing.maximalIdeal (PlaceValuationSubring w))
    (hβO : ∀ c : PlaceValuationSubring w, β (algebraMap (PlaceValuationSubring w) _ c) = c) (hβhh : β (hhA (PlaceValuationSubring w) x1 y1 hx hy N) = 0)
    (hDO : VanishesOnValuationSubring (O := PlaceValuationSubring w) DA) (hDl : DA (lA (PlaceValuationSubring w) x1 y1 hx hy) = 1)
    (hDhh : DA (hhA (PlaceValuationSubring w) x1 y1 hx hy N) = 0)
    (hhh0 : al0 (PlaceValuationSubring w) x1 y1 hx hy (hhA (PlaceValuationSubring w) x1 y1 hx hy N) = 0)
    (h1O : VanishesOnValuationSubring (O := PlaceValuationSubring w) d1) (h1x : d1 (xA (PlaceValuationSubring w) x1 y1 hx hy) = 2 * yA (PlaceValuationSubring w) x1 y1 hx hy)
    (h1y : d1 (yA (PlaceValuationSubring w) x1 y1 hx hy) = legendreDerivEval (PlaceValuationSubring w) x1 y1 hx hy (xA (PlaceValuationSubring w) x1 y1 hx hy))
    (h1l : d1 (lA (PlaceValuationSubring w) x1 y1 hx hy) = 0) (h1hh : IsUnit (d1 (hhA (PlaceValuationSubring w) x1 y1 hx hy N)))
    (hdyO : VanishesOnValuationSubring (O := PlaceValuationSubring w) dy) (hdyx : dy (xA (PlaceValuationSubring w) x1 y1 hx hy) = 0)
    (hdyy : dy (yA (PlaceValuationSubring w) x1 y1 hx hy) = 1) (h2l : IsUnit (dy (lA (PlaceValuationSubring w) x1 y1 hx hy)))
    (hy2 : IsUnit (2 * yA (PlaceValuationSubring w) x1 y1 hx hy)) (b : AA (PlaceValuationSubring w) x1 y1 hx hy) :
    β b - ∑ j ∈ Finset.range k, al0 (PlaceValuationSubring w) x1 y1 hx hy ((⇑DA)^[j] b) * tO ^ j *
      Ring.inverse (j.factorial : PlaceValuationSubring w) ∈ Ideal.span {tO ^ k} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbase : ∀ b, (Ideal.Quotient.mk (Ideal.span {tO ^ (k' + 1)})).comp β b - ψ b ∈ (ValuationFiltration w 1).map (Ideal.Quotient.mk (Ideal.span {tO ^ (k' + 1)})) := by
    intro b
    rw [RingHom.comp_apply, hψ, ← map_sub]
    apply Ideal.mem_map_of_mem
    apply valuationFiltration_one
    rw [Finset.sum_range_succ']
    have hs : ∑ j ∈ Finset.range k', al0 (PlaceValuationSubring w) x1 y1 hx hy ((⇑DA)^[j + 1] b) * tO ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : PlaceValuationSubring w) ∈ IsLocalRing.maximalIdeal (PlaceValuationSubring w) :=
      Ideal.sum_mem _ fun j _ => by
        rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htm))
    have e : β b - (∑ j ∈ Finset.range k', al0 (PlaceValuationSubring w) x1 y1 hx hy ((⇑DA)^[j + 1] b) * tO ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : PlaceValuationSubring w) + al0 (PlaceValuationSubring w) x1 y1 hx hy ((⇑DA)^[0] b) * tO ^ 0 *
        Ring.inverse ((0 : ℕ).factorial : PlaceValuationSubring w)) = (β b - al0 (PlaceValuationSubring w) x1 y1 hx hy b) -
        ∑ j ∈ Finset.range k', al0 (PlaceValuationSubring w) x1 y1 hx hy ((⇑DA)^[j + 1] b) * tO ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : PlaceValuationSubring w) := by
      simp; ring
    rw [e]; exact Ideal.sub_mem _ (hresb b) hs
  have hall : ∀ i, 1 ≤ i → ∀ b, (Ideal.Quotient.mk (Ideal.span {tO ^ (k' + 1)})).comp β b - ψ b ∈
      (ValuationFiltration w i).map (Ideal.Quotient.mk (Ideal.span {tO ^ (k' + 1)})) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      refine step ((Ideal.Quotient.mk (Ideal.span {tO ^ (k' + 1)})).comp β) ψ _ _ ?_ ih ?_ d1 dy h1O hdyO h1x h1y hdyx hdyy
        hy2 (lA (PlaceValuationSubring w) x1 y1 hx hy) (hhA (PlaceValuationSubring w) x1 y1 hx hy N) ?_ h1l h2l ?_ h1hh
      · intro a c ha hc
        obtain ⟨a', ha', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
        obtain ⟨c', hc', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
        rw [← map_mul]; exact Ideal.mem_map_of_mem _ (valuationFiltration_mul w hi ha' hc')
      · intro c
        rw [RingHom.comp_apply, hβO, hψ, taylor_sum_of_derivation_eq_zero _ _ _ _ _ (hDO c), localEval_algebraMap_const]
      · rw [RingHom.comp_apply, hψ]
        refine Ideal.Quotient.eq.2 ?_
        rcases k' with _ | k''
        · simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, pow_zero,
            Nat.factorial_zero, Nat.cast_one, Ring.inverse_one, mul_one, ← htO]
          exact Ideal.subset_span (by simp)
        · rw [taylor_sum_of_derivation_eq_one _ _ _ _ _ hDl, show β (lA (PlaceValuationSubring w) x1 y1 hx hy) - (al0 (PlaceValuationSubring w) x1 y1 hx hy (lA (PlaceValuationSubring w) x1 y1 hx hy) + tO) = 0 by rw [htO]; ring]
          exact Ideal.zero_mem _
      · rw [RingHom.comp_apply, hψ, hβhh, taylor_sum_of_derivation_eq_zero _ _ _ _ _ hDhh, hhh0]
  obtain ⟨n, hn1, hn⟩ := valuationFiltration_span w tO ht0 (k' + 1)
  obtain ⟨a, ha, hae⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hall n hn1 b)
  have h0 : (Ideal.Quotient.mk (Ideal.span {tO ^ (k' + 1)})) (β b) - ψ b = 0 := by
    rw [← RingHom.comp_apply (Ideal.Quotient.mk (Ideal.span {tO ^ (k' + 1)})) β, ← hae]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hn a ha)
  rw [hψ, ← map_sub] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end Cong

end

end IsogenyEstimate.L.VeluLiftCongruence

namespace IsogenyEstimate.L

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.L.VeluLiftCongruence NumberField IsDedekindDomain

theorem L2_of_L1 (hL1i : L1i) (hInvariantDerivationFormulas : InvariantDerivationFormulas) (hParameterDerivationExists : ParameterDerivationExists) : L2 := by
  intro F _ _ _ w N k l0 x1 y1 l' x1' y1' h h' hN5 hord hord' hw2N hw3 hwk hwl0 hwl0' hwl'
    hwl1' hdx hdy hne
  have hle : ∀ n : ℕ, Core.finitePlaceAbs w (n : F) ≤ 1 := fun n =>
    NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n
  have h2le : Core.finitePlaceAbs w 2 ≤ 1 := by
    have := hle 2; rwa [Nat.cast_ofNat] at this
  have h2 : Core.finitePlaceAbs w 2 = 1 := finitePlaceAbs_unit_left w hw2N h2le (hle N)
  have hN1 : Core.finitePlaceAbs w (N : F) = 1 := finitePlaceAbs_unit_left w (by rwa [mul_comm] at hw2N) (hle N) h2le
  have hUO : UnitsO (PlaceValuationSubring w) l0 N := ⟨(valuation_eq_one_iff_finitePlaceAbs_eq_one w _).2 hw2N, (valuation_eq_one_iff_finitePlaceAbs_eq_one w _).2 hw3,
    (valuation_eq_one_iff_finitePlaceAbs_eq_one w _).2 hwl0, (valuation_eq_one_iff_finitePlaceAbs_eq_one w _).2 hwl0'⟩
  obtain ⟨hx, hy, -, -, hy2, -, hxx, hl0, hmul⟩ := hL1i F l0 x1 y1 h N (PlaceValuationSubring w) hN5 hord hUO
  obtain ⟨d1, h1O, h1x, h1y, h1l, -, hhh0, -, h1hh⟩ :=
    hInvariantDerivationFormulas F l0 x1 y1 h N (PlaceValuationSubring w) hN5 hord hUO hx hy
  obtain ⟨⟨DA, hDO, hDl, hDhh⟩, hΦ⟩ := hParameterDerivationExists F l0 x1 y1 h N (PlaceValuationSubring w) hN5 hord hUO hx hy
  obtain ⟨-, -, -, -, -, hcoef⟩ := hΦ DA hDO hDl hDhh
  have hc : ∀ (i : Fin 5) (j : ℕ),
      ((al0 (PlaceValuationSubring w) x1 y1 hx hy ((⇑DA)^[j] (veluLift (PlaceValuationSubring w) x1 y1 hx hy N i)) : PlaceValuationSubring w) : F) =
        MvPolynomial.aeval (vel l0 (AddSubgroup.zmultiples (Point.some x1 y1 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) := by
    intro i j
    have e := congrArg (PowerSeries.coeff j) (hcoef i)
    simp only [IsogenyEstimate.G.derivSeries, PowerSeries.coeff_mk, RingHom.comp_apply] at e
    exact smul_right_injective F (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))) e
  have hdx' : x1' - x1 ∈ PlaceValuationSubring w := le_of_lt ((finitePlaceAbs_lt_one_iff w _).1 hdx)
  have hdy' : y1' - y1 ∈ PlaceValuationSubring w := le_of_lt ((finitePlaceAbs_lt_one_iff w _).1 hdy)
  have hx' : x1' ∈ PlaceValuationSubring w := by simpa using (PlaceValuationSubring w).add_mem _ _ hx hdx'
  have hy' : y1' ∈ PlaceValuationSubring w := by simpa using (PlaceValuationSubring w).add_mem _ _ hy hdy'
  have hmx : (⟨x1', hx'⟩ : PlaceValuationSubring w) - ⟨x1, hx⟩ ∈ IsLocalRing.maximalIdeal (PlaceValuationSubring w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((finitePlaceAbs_lt_one_iff w _).1 hdx)
  have hmy : (⟨y1', hy'⟩ : PlaceValuationSubring w) - ⟨y1, hy⟩ ∈ IsLocalRing.maximalIdeal (PlaceValuationSubring w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((finitePlaceAbs_lt_one_iff w _).1 hdy)
  have hres : (IsLocalRing.residue (PlaceValuationSubring w)).comp (evT (PlaceValuationSubring w) x1' y1' hx' hy') =
      (IsLocalRing.residue (PlaceValuationSubring w)).comp (evT (PlaceValuationSubring w) x1 y1 hx hy) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [evT]) (fun i => ?_)
    fin_cases i
    · simp only [RingHom.comp_apply, evT, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 hmx
    · simp only [RingHom.comp_apply, evT, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 hmy
  obtain ⟨β, hβ⟩ : ∃ β : AA (PlaceValuationSubring w) x1 y1 hx hy →+* PlaceValuationSubring w,
      ∀ p, β (algebraMap _ _ p) = evT (PlaceValuationSubring w) x1' y1' hx' hy' p :=
    ⟨IsLocalization.lift (M := (pT (PlaceValuationSubring w) x1 y1 hx hy).primeCompl)
      (g := evT (PlaceValuationSubring w) x1' y1' hx' hy') fun u =>
        (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 (by
          exact (RingHom.congr_fun hres u).symm.trans h0)),
     fun p => IsLocalization.lift_eq _ _⟩
  have hβO : ∀ c : PlaceValuationSubring w, β (algebraMap (PlaceValuationSubring w) _ c) = c := fun c => by
    rw [algebraMap_liftingRing_eq_C, hβ]; simp [evT]
  have hβx : β (xA (PlaceValuationSubring w) x1 y1 hx hy) = ⟨x1', hx'⟩ := by rw [xA, hβ]; simp [evT]
  have hβy : β (yA (PlaceValuationSubring w) x1 y1 hx hy) = ⟨y1', hy'⟩ := by rw [yA, hβ]; simp [evT]
  have hresb : ∀ b, β b - al0 (PlaceValuationSubring w) x1 y1 hx hy b ∈ IsLocalRing.maximalIdeal (PlaceValuationSubring w) := by
    have e : (IsLocalRing.residue (PlaceValuationSubring w)).comp β =
        (IsLocalRing.residue (PlaceValuationSubring w)).comp (al0 (PlaceValuationSubring w) x1 y1 hx hy) := by
      refine IsLocalization.ringHom_ext (pT (PlaceValuationSubring w) x1 y1 hx hy).primeCompl (RingHom.ext fun p => ?_)
      simp only [RingHom.comp_apply, hβ, localEval_algebraMap_eq]
      exact RingHom.congr_fun hres p
    intro b; exact Ideal.Quotient.eq.1 (RingHom.congr_fun e b)
  obtain ⟨α, hα⟩ : ∃ α : AA (PlaceValuationSubring w) x1 y1 hx hy →+* F, α = (algebraMap (PlaceValuationSubring w) F).comp β :=
    ⟨_, rfl⟩
  have hαb : ∀ b, α b = (β b : F) := fun b => by rw [hα]; rfl
  have hαx : α (xA (PlaceValuationSubring w) x1 y1 hx hy) = x1' := by rw [hαb, hβx]
  have hαy : α (yA (PlaceValuationSubring w) x1 y1 hx hy) = y1' := by rw [hαb, hβy]
  have hxx' : x1' * (x1' - 1) ≠ 0 := by
    have := (hxx.map α).ne_zero
    rwa [map_mul, map_sub, map_one, hαx] at this
  have hαl : α (lA (PlaceValuationSubring w) x1 y1 hx hy) = l' := by
    have e : α (lA (PlaceValuationSubring w) x1 y1 hx hy) = x1' - y1' ^ 2 * (x1' * (x1' - 1))⁻¹ := by
      rw [lA, map_sub, map_mul, map_pow, map_inverse α hxx, map_mul, map_sub, map_one, hαx, hαy]
    have heq := h'.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [Leg, a2] at heq
    have hy2' : y1' ^ 2 = x1' * (x1' - 1) * (x1' - l') := by linear_combination heq
    rw [e, hy2', mul_comm (x1' * (x1' - 1)) (x1' - l'), mul_assoc, mul_inv_cancel₀ hxx', mul_one]
    ring
  subst hαl
  have hmulT : ∀ i, 0 < i → i < N → ∃ hi : (Leg (α (lA (PlaceValuationSubring w) x1 y1 hx hy))).toAffine.Nonsingular
      (α (multipleCoordinates₂ (PlaceValuationSubring w) x1 y1 hx hy i).1) (α (multipleCoordinates₂ (PlaceValuationSubring w) x1 y1 hx hy i).2),
      Point.some _ _ hi = i • Point.some x1' y1' h' := by
    intro i hi0 hiN
    obtain ⟨h1, hi, e⟩ := hmul F α i hi0 hiN
    exact ⟨hi, by rw [e, some_congr h1 h' hαx hαy]⟩
  have hXi : ∀ i, 0 < i → i < N →
      xc (i • Point.some x1' y1' h') = α (multipleCoordinates₂ (PlaceValuationSubring w) x1 y1 hx hy i).1 := by
    intro i hi0 hiN; obtain ⟨hi, e⟩ := hmulT i hi0 hiN; rw [← e]; rfl
  have hu_of : ∀ b : AA (PlaceValuationSubring w) x1 y1 hx hy,
      Core.finitePlaceAbs w (algebraMap (PlaceValuationSubring w) F (al0 (PlaceValuationSubring w) x1 y1 hx hy b)) = 1 → IsUnit b :=
    fun b hb => isUnit_of_localEval_isUnit b (isUnit_of_finitePlaceAbs_eq_one w _ hb)
  have hu2 : IsUnit (2 : AA (PlaceValuationSubring w) x1 y1 hx hy) :=
    hu_of _ (by rw [map_ofNat, map_ofNat]; exact h2)
  have hu3 : IsUnit (3 : AA (PlaceValuationSubring w) x1 y1 hx hy) :=
    hu_of _ (by rw [map_ofNat, map_ofNat]; exact hw3)
  have huN : IsUnit (N : AA (PlaceValuationSubring w) x1 y1 hx hy) :=
    hu_of _ (by rw [map_natCast, map_natCast]; exact hN1)
  have hul : IsUnit (lA (PlaceValuationSubring w) x1 y1 hx hy) :=
    hu_of _ (by rw [ValuationSubring.algebraMap_apply, hl0]; exact hwl0)
  have hul1 : IsUnit (lA (PlaceValuationSubring w) x1 y1 hx hy - 1) := hu_of _ (by
    rw [map_sub, map_one, map_sub, map_one, ValuationSubring.algebraMap_apply, hl0]
    have e := (NumberField.HeightOneSpectrum.adicAbv F w).map_sub (1 : F) l0
    show NumberField.HeightOneSpectrum.adicAbv F w (l0 - 1) = 1
    rw [← e]; exact hwl0')
  have hvelq := map_veluLift α N (by omega) hu2 hu3 huN hul hul1 x1' y1' h' hord' hXi
  have hαhh : α (hhA (PlaceValuationSubring w) x1 y1 hx hy N) = 0 := by
    obtain ⟨hi, e⟩ := hmulT (N - 1) (by omega) (by omega)
    have hneg : (N - 1) • Point.some x1' y1' h' = -Point.some x1' y1' h' := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega), ← hord', addOrderOf_nsmul_eq_zero]
    rw [hneg, Point.neg_some] at e
    have ex := (Point.some.inj e).1
    rw [hhA, map_sub, ex, hαx, sub_self]
  have hβhh : β (hhA (PlaceValuationSubring w) x1 y1 hx hy N) = 0 := Subtype.ext (by rw [← hαb, hαhh]; rfl)
  obtain ⟨tO, htO⟩ : ∃ tO : PlaceValuationSubring w, tO = β (lA (PlaceValuationSubring w) x1 y1 hx hy) -
      al0 (PlaceValuationSubring w) x1 y1 hx hy (lA (PlaceValuationSubring w) x1 y1 hx hy) := ⟨_, rfl⟩
  have htF : (tO : F) = α (lA (PlaceValuationSubring w) x1 y1 hx hy) - l0 := by rw [htO, ← hl0, hαb]; rfl
  have htm : tO ∈ IsLocalRing.maximalIdeal (PlaceValuationSubring w) := htO ▸ hresb _
  have ht0 : (tO : F) ≠ 0 := by rw [htF]; exact sub_ne_zero.2 hne
  have hk : IsUnit (k.factorial : PlaceValuationSubring w) := isUnit_of_finitePlaceAbs_eq_one w _ (by
    rw [show ((k.factorial : PlaceValuationSubring w) : F) = (k.factorial : F) from
      map_natCast (algebraMap (PlaceValuationSubring w) F) _]; exact hwk)
  obtain ⟨ψ, hψ⟩ := IsogenyEstimate.G.truncatedTaylorRingHom_holds (AA (PlaceValuationSubring w) x1 y1 hx hy) (PlaceValuationSubring w) DA (al0 (PlaceValuationSubring w) x1 y1 hx hy)
    tO k hk
  obtain ⟨dy, hdy, -⟩ := IsogenyEstimate.G.G1i_holds ℤ (MvPolynomial (Fin 2) (PlaceValuationSubring w)) (AA (PlaceValuationSubring w) x1 y1 hx hy)
    (pT (PlaceValuationSubring w) x1 y1 hx hy).primeCompl ((MvPolynomial.pderiv 1).restrictScalars ℤ)
  have hdyx : dy (xA (PlaceValuationSubring w) x1 y1 hx hy) = 0 := by rw [xA, hdy]; simp
  have hdyy : dy (yA (PlaceValuationSubring w) x1 y1 hx hy) = 1 := by rw [yA, hdy]; simp
  have hdyO : VanishesOnValuationSubring (O := PlaceValuationSubring w) dy := fun c => by rw [algebraMap_liftingRing_eq_C, hdy]; simp
  have h2l : IsUnit (dy (lA (PlaceValuationSubring w) x1 y1 hx hy)) := by
    have hinv : dy (Ring.inverse (xA (PlaceValuationSubring w) x1 y1 hx hy * (xA (PlaceValuationSubring w) x1 y1 hx hy - 1))) = 0 :=
      deriv_inv_zero dy hxx (by
        rw [Derivation.leibniz, map_sub, hdyx, Derivation.map_one_eq_zero]; simp)
    have e : dy (lA (PlaceValuationSubring w) x1 y1 hx hy) = -(2 * yA (PlaceValuationSubring w) x1 y1 hx hy *
        Ring.inverse (xA (PlaceValuationSubring w) x1 y1 hx hy * (xA (PlaceValuationSubring w) x1 y1 hx hy - 1))) := by
      rw [lA, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hinv, hdyx, hdyy]; simp; ring
    rw [e]; exact (hy2.mul (isUnit_ringInverse.2 hxx)).neg
  have hcong : ∀ b, β b - ∑ j ∈ Finset.range k, al0 (PlaceValuationSubring w) x1 y1 hx hy ((⇑DA)^[j] b) * tO ^ j *
      Ring.inverse (j.factorial : PlaceValuationSubring w) ∈ Ideal.span {tO ^ k} := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · subst hk0; intro b; simp
    exact cong_all w N k hk1 β DA d1 dy tO ht0 htm htO ψ hψ hresb hβO hβhh hDO hDl hDhh hhh0
      h1O h1x h1y h1l (isUnit_of_localEval_isUnit _ h1hh) hdyO hdyx hdyy h2l hy2
  have hy_i : ∀ i, vel l0 (AddSubgroup.zmultiples (Point.some x1 y1 h)) i =
      ((al0 (PlaceValuationSubring w) x1 y1 hx hy (veluLift (PlaceValuationSubring w) x1 y1 hx hy N i) : PlaceValuationSubring w) : F) := by
    intro i; have e := hc i 0
    simp only [Function.iterate_zero, id, MvPolynomial.aeval_X] at e; exact e.symm
  have hq_i : ∀ i, vel (α (lA (PlaceValuationSubring w) x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some x1' y1' h')) i =
      ((β (veluLift (PlaceValuationSubring w) x1 y1 hx hy N i) : PlaceValuationSubring w) : F) := fun i => by rw [← hvelq, hαb]
  have hq0 : vel (α (lA (PlaceValuationSubring w) x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some x1' y1' h')) 0 -
      vel l0 (AddSubgroup.zmultiples (Point.some x1 y1 h)) 0 = (tO : F) := by
    rw [htF]; simp [vel]
  unfold Core.Taylor
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i _ => ?_⟩
  · rw [hy_i]; exact (al0 (PlaceValuationSubring w) x1 y1 hx hy _).2
  · rw [hq_i]; exact (β _).2
  · rw [hq0]
    exact (finitePlaceAbs_lt_one_iff w _).2 ((Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 htm)
  · rw [hq0]
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (hcong (veluLift (PlaceValuationSubring w) x1 y1 hx hy N i))
    have hsumF : algebraMap (PlaceValuationSubring w) F (∑ j ∈ Finset.range k, al0 (PlaceValuationSubring w) x1 y1 hx hy
        ((⇑DA)^[j] (veluLift (PlaceValuationSubring w) x1 y1 hx hy N i)) * tO ^ j * Ring.inverse (j.factorial : PlaceValuationSubring w)) =
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (vel l0 (AddSubgroup.zmultiples (Point.some x1 y1 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (tO : F) ^ j / (j.factorial : F) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_pow,
        map_inverse _ (IsogenyEstimate.G.LegendreParameterAndFactorials.isUnit_fac hk (by simp at hj; omega)), map_natCast,
        div_eq_mul_inv, ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, hc i j]
    have e : vel (α (lA (PlaceValuationSubring w) x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some x1' y1' h')) i -
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (vel l0 (AddSubgroup.zmultiples (Point.some x1 y1 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (tO : F) ^ j / (j.factorial : F) =
        (c : F) * (tO : F) ^ k := by
      rw [hq_i, ← hsumF]
      have := congrArg (algebraMap (PlaceValuationSubring w) F) hc'
      rw [map_mul, map_pow, map_sub] at this
      simp only [ValuationSubring.algebraMap_apply] at this ⊢
      rw [← this]
    rw [e]
    simp only [Core.finitePlaceAbs, map_mul, map_pow]
    have hk1 : NumberField.HeightOneSpectrum.adicAbv F w (k.factorial : F) = 1 := hwk
    have hc1 : NumberField.HeightOneSpectrum.adicAbv F w (c : F) ≤ 1 := (finitePlaceAbs_le_one_iff w _).2 c.2
    rw [hk1, one_mul]
    exact mul_le_of_le_one_left (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc1

theorem L2_holds : IsogenyEstimate.L.L2 := L2_of_L1 torsion_lifting invariantDerivationFormulas_holds parameterDerivationExists_holds

end IsogenyEstimate.L
