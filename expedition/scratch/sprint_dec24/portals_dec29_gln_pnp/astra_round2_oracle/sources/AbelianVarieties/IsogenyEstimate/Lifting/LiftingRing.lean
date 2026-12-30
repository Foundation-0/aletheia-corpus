import Mathlib
import AbelianVarieties.IsogenyEstimate.Lifting.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationExtension
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationSeries
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.Velu.Main
import AbelianVarieties.IsogenyEstimate.Lifting.TorsionLifting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L.LiftingRingDerivation

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1 : L) (hx : x1 ∈ O) (hy : y1 ∈ O)

theorem isLocalRing_liftingRing : IsLocalRing (AA O x1 y1 hx hy) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (pT O x1 y1 hx hy)))

theorem isScalarTower_liftingRing : IsScalarTower O (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) :=
  inferInstanceAs (IsScalarTower O (MvPolynomial (Fin 2) O) (Localization.AtPrime (pT O x1 y1 hx hy)))

theorem localEval_algebraMap_mvPolynomial (q : MvPolynomial (Fin 2) O) :
    al0 O x1 y1 hx hy (algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) q) = evT O x1 y1 hx hy q :=
  IsLocalization.lift_eq _ _

theorem coe_localEval_abscissa : ((al0 O x1 y1 hx hy (xA O x1 y1 hx hy) : O) : L) = x1 := by
  rw [xA, localEval_algebraMap_mvPolynomial, evT, MvPolynomial.eval_X]; rfl

theorem coe_localEval_ordinate : ((al0 O x1 y1 hx hy (yA O x1 y1 hx hy) : O) : L) = y1 := by
  rw [yA, localEval_algebraMap_mvPolynomial, evT, MvPolynomial.eval_X]; rfl

theorem isUnit_liftingRing_of_localEval (u : AA O x1 y1 hx hy) (hu : IsUnit (al0 O x1 y1 hx hy u)) : IsUnit u := by
  have := isLocalRing_liftingRing O x1 y1 hx hy
  by_contra hn
  have hm : u ∈ IsLocalRing.maximalIdeal (AA O x1 y1 hx hy) := hn
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (pT O x1 y1 hx hy) (AA O x1 y1 hx hy)] at hm
  have hle : Ideal.map (algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy)) (pT O x1 y1 hx hy) ≤
      RingHom.ker ((IsLocalRing.residue O).comp (al0 O x1 y1 hx hy)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, localEval_algebraMap_mvPolynomial]
    exact hq
  have h0 := hle hm
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at h0
  exact h0 hu

end Ring

theorem map_inverse {A E : Type} [CommRing A] [Field E] (α : A →+* E) (u : A) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem isUnit_inverse {A : Type} [CommRing A] (u : A) (hu : IsUnit u) : IsUnit (Ring.inverse u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Units.isUnit _

theorem deriv_inverse {A : Type} [CommRing A] (d : Derivation ℤ A A) (u : A) (hu : IsUnit u) :
    d (Ring.inverse u) = -(Ring.inverse u) ^ 2 * d u := by
  have h := congrArg d (Ring.mul_inverse_cancel u hu)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hi := Ring.inverse_mul_cancel u hu
  linear_combination (Ring.inverse u) * h - d (Ring.inverse u) * hi

def serHom {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L) :
    A →+* PowerSeries L where
  toFun := IsogenyEstimate.G.derivSeries D α
  map_one' := by
    obtain ⟨Φ, hΦ⟩ := (IsogenyEstimate.G.G3i_holds A L D α).1
    rw [← hΦ, map_one]
  map_mul' a b := by
    obtain ⟨Φ, hΦ⟩ := (IsogenyEstimate.G.G3i_holds A L D α).1
    simp only [← hΦ, map_mul]
  map_zero' := by
    obtain ⟨Φ, hΦ⟩ := (IsogenyEstimate.G.G3i_holds A L D α).1
    rw [← hΦ, map_zero]
  map_add' a b := by
    obtain ⟨Φ, hΦ⟩ := (IsogenyEstimate.G.G3i_holds A L D α).1
    simp only [← hΦ, map_add]

theorem serHom_apply {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A)
    (α : A →+* L) (b : A) : serHom D α b = IsogenyEstimate.G.derivSeries D α b := rfl

theorem eval_fR {R : Type*} [CommRing R] (l u : R) : (fR l).eval u = u * (u - 1) * (u - l) := by
  simp [fR]

theorem eval_derivative_legendreCubic {R : Type*} [CommRing R] (l u : R) :
    (derivative (fR l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [fR, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

theorem eval_f' {E : Type} [Field E] (l u : E) : (IsogenyEstimate.f l).eval u = u * (u - 1) * (u - l) := by
  simp [IsogenyEstimate.f]

theorem eval_df' {E : Type} [Field E] (l u : E) :
    (derivative (IsogenyEstimate.f l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [IsogenyEstimate.f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

end

end IsogenyEstimate.L.LiftingRingDerivation

namespace IsogenyEstimate.L.LiftingRingDerivation

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Vel

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1 : L) (hx : x1 ∈ O) (hy : y1 ∈ O)

theorem veluLift_map {E : Type} [Field E] [DecidableEq E] (α : AA O x1 y1 hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (hpts : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (Leg (α (lA O x1 y1 hx hy))).toAffine.Nonsingular (α (xA O x1 y1 hx hy))
          (α (yA O x1 y1 hx hy)))
        (hi : (Leg (α (lA O x1 y1 hx hy))).toAffine.Nonsingular (α (multipleCoordinates₂ O x1 y1 hx hy i).1)
          (α (multipleCoordinates₂ O x1 y1 hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : AA O x1 y1 hx hy)) (hu2 : IsUnit (2 : AA O x1 y1 hx hy))
    (huN : IsUnit (N : AA O x1 y1 hx hy))
    (hul : IsUnit (2 * lA O x1 y1 hx hy * (lA O x1 y1 hx hy - 1)))
    (h1 : (Leg (α (lA O x1 y1 hx hy))).toAffine.Nonsingular (α (xA O x1 y1 hx hy)) (α (yA O x1 y1 hx hy)))
    (hord : addOrderOf (Point.some _ _ h1) = N) (i : Fin 5) :
    α (veluLift O x1 y1 hx hy N i) = vel (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) i := by
  have hpos : 0 < N := by omega
  have hxi : ∀ i ∈ Finset.Ioo 0 N,
      xc (i • Point.some _ _ h1) = α (multipleCoordinates₂ O x1 y1 hx hy i).1 := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    obtain ⟨h1', hi', he⟩ := hpts i hi.1 hi.2
    have he' : i • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
    rw [he']
    rfl
  have hC : Cstar (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) =
      ((Finset.Ioo 0 N).image (fun i => i • Point.some _ _ h1) : Set _) := by
    ext T
    simp only [Cstar, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hT, hT0⟩
      have hfin : IsOfFinAddOrder (Point.some _ _ h1) := by rw [← addOrderOf_pos_iff]; omega
      rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, hord] at hT
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨k, ⟨?_, Finset.mem_range.1 hk⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hT0
      · exact h0
    · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
      refine ⟨AddSubgroup.nsmul_mem_zmultiples _ k, ?_⟩
      obtain ⟨h1', hi', he⟩ := hpts k hk0 hkN
      have he' : k • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
      rw [he']
      exact Point.some_ne_zero _
  have hsum : ∀ φ : (Leg (α (lA O x1 y1 hx hy))).toAffine.Point → E,
      ∑ᶠ T ∈ Cstar (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)), φ T =
        ∑ i ∈ Finset.Ioo 0 N, φ (i • Point.some _ _ h1) := by
    intro φ
    rw [hC, finsum_mem_coe_finset, Finset.sum_image]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    exact nsmul_injOn_Iio_addOrderOf (x := Point.some _ _ h1) (by rw [Set.mem_Iio, hord]; exact hi.2)
      (by rw [Set.mem_Iio, hord]; exact hj.2) hij
  have hsx : α (∑ i ∈ Finset.Ioo 0 N, (multipleCoordinates₂ O x1 y1 hx hy i).1) = sx (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, sx, hsum]
    exact Finset.sum_congr rfl fun i hi => (hxi i hi).symm
  have ht1 : α (∑ i ∈ Finset.Ioo 0 N, legendreDerivEval O x1 y1 hx hy (multipleCoordinates₂ O x1 y1 hx hy i).1) = t1 (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, t1, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, legendreDerivEval, eval_derivative_legendreCubic, eval_df']
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have ht2 : α (∑ i ∈ Finset.Ioo 0 N, (2 * (fR (lA O x1 y1 hx hy)).eval (multipleCoordinates₂ O x1 y1 hx hy i).1 +
      (multipleCoordinates₂ O x1 y1 hx hy i).1 * legendreDerivEval O x1 y1 hx hy (multipleCoordinates₂ O x1 y1 hx hy i).1)) = t2 (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, t2, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, legendreDerivEval, eval_derivative_legendreCubic, eval_df', eval_fR, eval_f']
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hn : ((ord (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) : ℕ) : E) = (N : E) := by
    rw [ord, Nat.card_zmultiples, hord]
  have hi3 : α (Ring.inverse 3) = (3 : E)⁻¹ := by rw [map_inverse α _ hu3, map_ofNat]
  have hi27 : α (Ring.inverse 27) = (27 : E)⁻¹ := by
    rw [map_inverse α _ (by convert hu3.pow 3 using 1; norm_num), map_ofNat]
  have hin : α (Ring.inverse (N : AA O x1 y1 hx hy)) = (N : E)⁻¹ := by
    rw [map_inverse α _ huN, map_natCast]
  have hi9 : α (Ring.inverse (9 * (N : AA O x1 y1 hx hy) ^ 2)) = (9 * (N : E) ^ 2)⁻¹ := by
    rw [map_inverse α _ ((by convert hu3.pow 2 using 1; norm_num : IsUnit (9 : AA O x1 y1 hx hy)).mul (huN.pow 2))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have hi2 : α (Ring.inverse (2 * (N : AA O x1 y1 hx hy) ^ 3)) = (2 * (N : E) ^ 3)⁻¹ := by
    rw [map_inverse α _ (hu2.mul (huN.pow 3))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have hil : α (Ring.inverse (2 * lA O x1 y1 hx hy * (lA O x1 y1 hx hy - 1))) = (2 * α (lA O x1 y1 hx hy) * (α (lA O x1 y1 hx hy) - 1))⁻¹ := by
    rw [map_inverse α _ hul]
    simp only [map_mul, map_sub, map_ofNat, map_one]
  fin_cases i
  · rfl
  · show α (Ring.inverse (2 * lA O x1 y1 hx hy * (lA O x1 y1 hx hy - 1))) = IsogenyEstimate.a (α (lA O x1 y1 hx hy))
    rw [hil, IsogenyEstimate.a, one_div]
  · show α (((-(1 + lA O x1 y1 hx hy)) * Ring.inverse 3 - ∑ i ∈ Finset.Ioo 0 N, (multipleCoordinates₂ O x1 y1 hx hy i).1) *
        Ring.inverse (N : AA O x1 y1 hx hy) + lA O x1 y1 hx hy) = IsogenyEstimate.P (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_add, map_mul, map_sub, map_mul, hi3, hsx, hin, IsogenyEstimate.P, IsogenyEstimate.p, hn, IsogenyEstimate.a2]
    simp only [map_neg, map_add, map_one]
    ring
  · show α (((-(1 + lA O x1 y1 hx hy)) ^ 2 - 3 * (lA O x1 y1 hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        legendreDerivEval O x1 y1 hx hy (multipleCoordinates₂ O x1 y1 hx hy i).1)) * Ring.inverse (9 * (N : AA O x1 y1 hx hy) ^ 2)) =
        IsogenyEstimate.Q (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_mul, hi9, map_sub, map_mul, map_sub, map_mul, ht1, IsogenyEstimate.Q, hn, IsogenyEstimate.a2]
    simp only [map_neg, map_add, map_one, map_pow, map_ofNat]
    ring
  · show α ((2 * (-(1 + lA O x1 y1 hx hy)) ^ 3 * Ring.inverse 27 - (-(1 + lA O x1 y1 hx hy)) * (lA O x1 y1 hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        legendreDerivEval O x1 y1 hx hy (multipleCoordinates₂ O x1 y1 hx hy i).1) * Ring.inverse 3 +
        (-4 * (-(1 + lA O x1 y1 hx hy)) * ∑ i ∈ Finset.Ioo 0 N, legendreDerivEval O x1 y1 hx hy (multipleCoordinates₂ O x1 y1 hx hy i).1 -
          7 * ∑ i ∈ Finset.Ioo 0 N, (2 * (fR (lA O x1 y1 hx hy)).eval (multipleCoordinates₂ O x1 y1 hx hy i).1 +
            (multipleCoordinates₂ O x1 y1 hx hy i).1 * legendreDerivEval O x1 y1 hx hy (multipleCoordinates₂ O x1 y1 hx hy i).1))) *
        Ring.inverse (2 * (N : AA O x1 y1 hx hy) ^ 3)) = IsogenyEstimate.R (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one, hi27, hi3, hi2, ht1, ht2]
    rw [IsogenyEstimate.R, hn, IsogenyEstimate.a2]
    ring

theorem veluLift_map' {E : Type} [Field E] [DecidableEq E] (α : AA O x1 y1 hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (hpts : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (Leg (α (lA O x1 y1 hx hy))).toAffine.Nonsingular (α (xA O x1 y1 hx hy))
          (α (yA O x1 y1 hx hy)))
        (hi : (Leg (α (lA O x1 y1 hx hy))).toAffine.Nonsingular (α (multipleCoordinates₂ O x1 y1 hx hy i).1)
          (α (multipleCoordinates₂ O x1 y1 hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : AA O x1 y1 hx hy)) (hu2 : IsUnit (2 : AA O x1 y1 hx hy))
    (huN : IsUnit (N : AA O x1 y1 hx hy))
    (hul : IsUnit (2 * lA O x1 y1 hx hy * (lA O x1 y1 hx hy - 1)))
    (l' x' y' : E) (hl : α (lA O x1 y1 hx hy) = l') (hxx : α (xA O x1 y1 hx hy) = x')
    (hyy : α (yA O x1 y1 hx hy) = y') (h' : (Leg l').toAffine.Nonsingular x' y')
    (hord : addOrderOf (Point.some _ _ h') = N) (i : Fin 5) :
    α (veluLift O x1 y1 hx hy N i) = vel l' (AddSubgroup.zmultiples (Point.some _ _ h')) i := by
  subst hl hxx hyy
  exact veluLift_map O x1 y1 hx hy α N hN hpts hu3 hu2 huN hul h' hord i

end Vel

end

end IsogenyEstimate.L.LiftingRingDerivation

namespace IsogenyEstimate.L.LiftingRingDerivation

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem map_aeval {A E : Type} [CommRing A] [CommRing E] (α : A →+* E) (v : Fin 5 → A)
    (g : MvPolynomial (Fin 5) ℤ) : α (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => α (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

theorem closure_range_X : Subring.closure (Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ)) = ⊤ := by
  have hall : ∀ g : MvPolynomial (Fin 5) ℤ, g ∈ Subring.closure (Set.range MvPolynomial.X) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show MvPolynomial.C a = ((a : ℤ) : MvPolynomial (Fin 5) ℤ) by simp]
      exact intCast_mem _ a
    | add p q hp hq => exact Subring.add_mem _ hp hq
    | mul_X p i hp => exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)
  exact eq_top_iff.2 fun g _ => hall g

theorem exists_der_field {E : Type} [CommRing E] (δ : E → E) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : ∃ δ' : Derivation ℤ E E, ∀ a, δ' a = δ a := by
  let f : E →+ E := AddMonoidHom.mk' δ hadd
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; simp only [one_mul, mul_one] at this
    linear_combination -this
  refine ⟨Derivation.mk' ⟨⟨δ, hadd⟩, fun n a => ?_⟩ (fun a b => ?_), fun a => rfl⟩
  · exact map_zsmul f n a
  · simp only [smul_eq_mul]; exact hmul a b

section Main

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1 : L) (hx : x1 ∈ O) (hy : y1 ∈ O)

theorem exists_derivation_ordinate : ∃ d : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy), VanishesOnValuationSubring (O := O) d ∧
    d (xA O x1 y1 hx hy) = 0 ∧ d (yA O x1 y1 hx hy) = 1 := by
  haveI := isScalarTower_liftingRing O x1 y1 hx hy
  obtain ⟨D', hD', -⟩ := IsogenyEstimate.G.G1i_holds O (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy)
    (pT O x1 y1 hx hy).primeCompl (MvPolynomial.pderiv 1)
  refine ⟨D'.restrictScalars ℤ, fun c => ?_, ?_, ?_⟩
  · rw [Derivation.restrictScalars_apply]; exact D'.map_algebraMap c
  · rw [Derivation.restrictScalars_apply, xA, hD', MvPolynomial.pderiv_X]; simp
  · rw [Derivation.restrictScalars_apply, yA, hD', MvPolynomial.pderiv_X]; simp

theorem exists_derivation_parameter_eq_one₂ (N : ℕ) (d : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy)) (hdO : VanishesOnValuationSubring (O := O) d)
    (hdl : d (lA O x1 y1 hx hy) = 0) (hdh : IsUnit (d (hhA O x1 y1 hx hy N)))
    (hw : IsUnit (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1))) (h2y : IsUnit (2 * yA O x1 y1 hx hy)) :
    ∃ DA : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy), VanishesOnValuationSubring (O := O) DA ∧
      DA (lA O x1 y1 hx hy) = 1 ∧ DA (hhA O x1 y1 hx hy N) = 0 := by
  obtain ⟨e, heO, hex, hey⟩ := exists_derivation_ordinate O x1 y1 hx hy
  have hew : e (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1)) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hex]; simp
  have hel : e (lA O x1 y1 hx hy) =
      -(2 * yA O x1 y1 hx hy * Ring.inverse (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1))) := by
    rw [lA, map_sub, hex, Derivation.leibniz, deriv_inverse e _ hw, hew, Derivation.leibniz_pow, hey]
    simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, mul_one]
    ring
  have hu : IsUnit (e (lA O x1 y1 hx hy)) := by
    rw [hel]; exact (h2y.mul (isUnit_inverse _ hw)).neg
  have hD1l : (Ring.inverse (e (lA O x1 y1 hx hy)) • e) (lA O x1 y1 hx hy) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  refine ⟨Ring.inverse (e (lA O x1 y1 hx hy)) • e -
    ((Ring.inverse (e (lA O x1 y1 hx hy)) • e) (hhA O x1 y1 hx hy N) * Ring.inverse (d (hhA O x1 y1 hx hy N))) • d,
    fun c => ?_, ?_, ?_⟩
  · rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, heO c, hdO c]; simp
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hdl, mul_zero, sub_zero]
    exact Ring.inverse_mul_cancel _ hu
  · rw [Derivation.sub_apply, Derivation.smul_apply (r := _ * _), smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ hdh, mul_one, sub_self]

end Main

theorem parameterDerivationExists_of (hL1i : L1i) (hInvariantDerivationFormulas : InvariantDerivationFormulas) : ParameterDerivationExists := by
  classical
  intro L _ _ _ l0 x1 y1 h N O h5 hord hU hx hy
  obtain ⟨hx', hy', -, -, h2y, -, hw, hl0, hpts⟩ := hL1i L l0 x1 y1 h N O h5 hord hU
  obtain ⟨d, hdO, -, -, hdl, -, hh0, -, hdhu⟩ := hInvariantDerivationFormulas L l0 x1 y1 h N O h5 hord hU hx hy
  have hdu : IsUnit (d (hhA O x1 y1 hx hy N)) := isUnit_liftingRing_of_localEval O x1 y1 hx hy _ hdhu
  refine ⟨exists_derivation_parameter_eq_one₂ O x1 y1 hx hy N d hdO hdl hdu hw h2y, ?_⟩
  intro DA hDO hDl hDh Φ
  have hnat : ∀ k : ℕ, O.valuation (k : L) = 1 → IsUnit (k : O) := fun k hk =>
    (O.valuation_eq_one_iff _).2 (by simpa using hk)
  have hnatA : ∀ k : ℕ, IsUnit (k : O) → IsUnit (k : AA O x1 y1 hx hy) := fun k hk => by
    have := hk.map (algebraMap O (AA O x1 y1 hx hy)); rwa [map_natCast] at this
  have hu2NO : IsUnit ((2 * N : ℕ) : O) := hnat _ (by push_cast; exact hU.1)
  have hu2O : IsUnit ((2 : ℕ) : O) := by
    rw [Nat.cast_mul] at hu2NO; exact isUnit_of_mul_isUnit_left hu2NO
  have hu2N : IsUnit (2 * (N : AA O x1 y1 hx hy)) := by
    have := hnatA _ hu2NO; push_cast at this; exact this
  have hu2 : IsUnit (2 : AA O x1 y1 hx hy) := isUnit_of_mul_isUnit_left hu2N
  have huN : IsUnit (N : AA O x1 y1 hx hy) := isUnit_of_mul_isUnit_right hu2N
  have hu3 : IsUnit (3 : AA O x1 y1 hx hy) := by
    have := hnatA 3 (hnat 3 (by rw [Nat.cast_ofNat]; exact hU.2.1)); rwa [Nat.cast_ofNat] at this
  have hul : IsUnit (2 * lA O x1 y1 hx hy * (lA O x1 y1 hx hy - 1)) := by
    apply isUnit_liftingRing_of_localEval
    have ha : IsUnit (al0 O x1 y1 hx hy (lA O x1 y1 hx hy)) :=
      (O.valuation_eq_one_iff _).2 (by rw [hl0]; exact hU.2.2.1)
    have ha1 : IsUnit (al0 O x1 y1 hx hy (lA O x1 y1 hx hy) - 1) :=
      (O.valuation_eq_one_iff _).2 (by push_cast; rw [hl0, Valuation.map_sub_swap]; exact hU.2.2.2)
    rw [show (2 : AA O x1 y1 hx hy) = ((2 : ℕ) : AA O x1 y1 hx hy) by norm_num, map_mul, map_mul, map_sub,
      map_natCast, map_one]
    exact (hu2O.mul ha).mul ha1
  let α0 : AA O x1 y1 hx hy →+* L := (algebraMap O L).comp (al0 O x1 y1 hx hy)
  let S : AA O x1 y1 hx hy →+* PowerSeries L := serHom DA α0
  let α : AA O x1 y1 hx hy →+* LaurentSeries L := (HahnSeries.ofPowerSeries ℤ L).comp S
  have hS : ∀ b, S b = Φ b := fun b => rfl
  have hΦhh : Φ (hhA O x1 y1 hx hy N) = 0 := by
    ext j
    show (PowerSeries.coeff j) (IsogenyEstimate.G.derivSeries DA α0 (hhA O x1 y1 hx hy N)) = 0
    rw [IsogenyEstimate.G.derivSeries, PowerSeries.coeff_mk]
    cases j with
    | zero =>
      show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (al0 O x1 y1 hx hy (hhA O x1 y1 hx hy N)) = 0
      rw [hh0, map_zero, smul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, hDh, Function.iterate_fixed (map_zero DA), map_zero, smul_zero]
  have hΦl : Φ (lA O x1 y1 hx hy) = PowerSeries.C l0 + PowerSeries.X := by
    ext j
    show (PowerSeries.coeff j) (IsogenyEstimate.G.derivSeries DA α0 (lA O x1 y1 hx hy)) = _
    rw [IsogenyEstimate.G.derivSeries, PowerSeries.coeff_mk]
    rcases j with _ | _ | j
    · show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (al0 O x1 y1 hx hy (lA O x1 y1 hx hy)) = _
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_X, if_true]
      rw [show algebraMap O L (al0 O x1 y1 hx hy (lA O x1 y1 hx hy)) = l0 from hl0]
      simp
    · rw [Function.iterate_one, hDl, map_one]
      simp [PowerSeries.coeff_X]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hDl, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero DA), map_zero, smul_zero]
      simp [PowerSeries.coeff_X]
  have hptsα := hpts (LaurentSeries L) α
  obtain ⟨hT, -, -⟩ := hptsα 1 (by omega) (by omega)
  have hαhh : α (hhA O x1 y1 hx hy N) = 0 := by
    show HahnSeries.ofPowerSeries ℤ L (S (hhA O x1 y1 hx hy N)) = 0
    rw [hS, hΦhh, map_zero]
  have hxN : α (multipleCoordinates₂ O x1 y1 hx hy (N - 1)).1 = α (xA O x1 y1 hx hy) := by
    have := hαhh; rw [hhA, map_sub, sub_eq_zero] at this; exact this
  obtain ⟨h1a, hia, hea⟩ := hptsα (N - 1) (by omega) (by omega)
  have hea' : (N - 1) • Point.some _ _ hT = Point.some _ _ hia := hea.symm
  obtain ⟨h1b, hib, heb⟩ := hptsα (N - 2) (by omega) (by omega)
  have heb' : (N - 2) • Point.some _ _ hT = Point.some _ _ hib := heb.symm
  have hsplit : N • Point.some _ _ hT = (N - 1) • Point.some _ _ hT + Point.some _ _ hT := by
    rw [← succ_nsmul]; congr 1; omega
  have hNP : N • Point.some _ _ hT = 0 := by
    rcases Y_eq_of_X_eq hia.1 hT.1 hxN with hyeq | hyeq
    · exfalso
      have e1 : (N - 1) • Point.some _ _ hT = Point.some _ _ hT := by
        rw [hea']; simp only [Point.some.injEq]; exact ⟨hxN, hyeq⟩
      have e2 : (N - 1) • Point.some _ _ hT = (N - 2) • Point.some _ _ hT + Point.some _ _ hT := by
        rw [← succ_nsmul]; congr 1; omega
      rw [e2, add_eq_right, heb'] at e1
      exact Point.some_ne_zero _ e1
    · have e1 : (N - 1) • Point.some _ _ hT = -Point.some _ _ hT := by
        rw [hea', Point.neg_some]; simp only [Point.some.injEq]; exact ⟨hxN, hyeq⟩
      rw [hsplit, e1, neg_add_cancel]
  have hordT : addOrderOf (Point.some _ _ hT) = N := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨hNP, fun m hm hm0 => ?_⟩
    obtain ⟨h1m, hi, he⟩ := hptsα m hm0 hm
    have he' : m • Point.some _ _ hT = Point.some _ _ hi := he.symm
    rw [he']; exact Point.some_ne_zero _
  have hvelα : ∀ i, α (veluLift O x1 y1 hx hy N i) =
      vel (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) i :=
    veluLift_map O x1 y1 hx hy α N (by omega) hptsα hu3 hu2 huN hul hT hordT
  have hvel0 : ∀ i, α0 (veluLift O x1 y1 hx hy N i) = vel l0 (AddSubgroup.zmultiples (Point.some _ _ h)) i :=
    veluLift_map' O x1 y1 hx hy α0 N (by omega) (hpts L α0) hu3 hu2 huN hul l0 x1 y1 hl0
      (coe_localEval_abscissa O x1 y1 hx hy) (coe_localEval_ordinate O x1 y1 hx hy) h hord
  obtain ⟨D0, hD0⟩ := exists_der_field (E := PowerSeries L) (PowerSeries.derivative (R := L))
    (map_add _) (fun a b => by have h := (PowerSeries.derivative (R := L)).leibniz a b; simp only [smul_eq_mul] at h; exact h)
  obtain ⟨δ, hδ, -⟩ := @IsogenyEstimate.G.G1i_holds ℤ (PowerSeries L) (LaurentSeries L) _ _ _ (Ring.toIntAlgebra _) (Ring.toIntAlgebra _) _
    (by
      refine ⟨fun n a b => ?_⟩
      simp only [Algebra.smul_def]
      rw [map_zsmul, smul_mul_assoc])
    (Submonoid.powers PowerSeries.X) _ D0
  have hδ' : ∀ a : PowerSeries L, δ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.derivative (R := L) a) := by
    intro a; rw [← hD0]; exact hδ a
  have hδ'' := hδ'
  have hαD : ∀ b, α (DA b) = δ (α b) := by
    intro b
    show HahnSeries.ofPowerSeries ℤ L (IsogenyEstimate.G.derivSeries DA α0 (DA b)) =
      δ (HahnSeries.ofPowerSeries ℤ L (IsogenyEstimate.G.derivSeries DA α0 b))
    rw [hδ'', (IsogenyEstimate.G.G3i_holds _ L DA α0).2 b]
  have hαl : α (lA O x1 y1 hx hy) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.C l0 + PowerSeries.X) := by
    show HahnSeries.ofPowerSeries ℤ L (S (lA O x1 y1 hx hy)) = _
    rw [hS, hΦl]
  have hne : ∀ c : L, α (lA O x1 y1 hx hy) ≠ HahnSeries.ofPowerSeries ℤ L (PowerSeries.C c) := by
    intro c hc
    rw [hαl] at hc
    have := congrArg (PowerSeries.coeff 1) (HahnSeries.ofPowerSeries_injective hc)
    simp [PowerSeries.coeff_X] at this
  have hl0ne : α (lA O x1 y1 hx hy) ≠ 0 := by simpa using hne 0
  have hl1ne : α (lA O x1 y1 hx hy) ≠ 1 := by simpa using hne 1
  have hδl : δ (α (lA O x1 y1 hx hy)) = 1 := by
    rw [hαl, hδ'', map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add, map_one]
  haveI : CharZero (LaurentSeries L) :=
    charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective
  haveI : Finite (AddSubgroup.zmultiples (Point.some _ _ hT)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hordT]; omega)
  have hV3 := IsogenyEstimate.V.velu_differential_equation (LaurentSeries L) (α (lA O x1 y1 hx hy)) hl0ne hl1ne
    (AddSubgroup.zmultiples (Point.some _ _ hT)) δ hδl
  let Ψ : MvPolynomial (Fin 5) ℤ →+* PowerSeries L :=
    S.comp (MvPolynomial.aeval (R := ℤ) (veluLift O x1 y1 hx hy N)).toRingHom
  have hΨ : ∀ g, Ψ g = S (MvPolynomial.aeval (veluLift O x1 y1 hx hy N) g) := fun g => rfl
  have hgen : ∀ g ∈ Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ),
      PowerSeries.derivative (R := L) (Ψ g) = Ψ (D ℤ g) := by
    rintro _ ⟨i, rfl⟩
    rw [hΨ, hΨ, MvPolynomial.aeval_X]
    show PowerSeries.derivative (R := L) (IsogenyEstimate.G.derivSeries DA α0 (veluLift O x1 y1 hx hy N i)) = _
    rw [(IsogenyEstimate.G.G3i_holds _ L DA α0).2]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    show α (DA (veluLift O x1 y1 hx hy N i)) = α (MvPolynomial.aeval (veluLift O x1 y1 hx hy N) (D ℤ (MvPolynomial.X i)))
    have hf2 : (fun k => α (veluLift O x1 y1 hx hy N k)) =
        vel (α (lA O x1 y1 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) := funext hvelα
    rw [hαD, hvelα, hV3 i, map_aeval, hf2]
  refine ⟨hΦhh, hΦl, hT, hordT, fun i => hvelα i, fun i => ?_⟩
  have key := IsogenyEstimate.G.ringHomEqTaylorSeries_holds (MvPolynomial (Fin 5) ℤ) L (D ℤ) _ closure_range_X Ψ hgen (MvPolynomial.X i)
  have hΨX : Ψ (MvPolynomial.X i) = Φ (veluLift O x1 y1 hx hy N i) := by
    rw [hΨ, MvPolynomial.aeval_X]; rfl
  rw [← hΨX, key]
  unfold IsogenyEstimate.G.derivSeries
  congr 1
  funext j
  congr 1
  rw [RingHom.comp_apply, hΨ]
  show PowerSeries.constantCoeff (IsogenyEstimate.G.derivSeries DA α0 _) = _
  rw [IsogenyEstimate.G.derivSeries, PowerSeries.constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id, map_aeval]
  have hf : (fun k => α0 (veluLift O x1 y1 hx hy N k)) = vel l0 (AddSubgroup.zmultiples (Point.some _ _ h)) :=
    funext hvel0
  exact congrArg (fun v => MvPolynomial.aeval v ((⇑(D ℤ))^[j] (MvPolynomial.X i))) hf

end

end IsogenyEstimate.L.LiftingRingDerivation

namespace IsogenyEstimate.L

theorem parameterDerivationExists_holds : ParameterDerivationExists := LiftingRingDerivation.parameterDerivationExists_of torsion_lifting invariantDerivationFormulas_holds

end IsogenyEstimate.L
