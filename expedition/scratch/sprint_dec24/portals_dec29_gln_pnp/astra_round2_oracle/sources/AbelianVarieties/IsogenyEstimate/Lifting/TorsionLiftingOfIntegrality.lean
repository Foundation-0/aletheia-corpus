import Mathlib
import AbelianVarieties.IsogenyEstimate.Lifting.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationExtension
import AbelianVarieties.IsogenyEstimate.Lifting.Algebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L.ChordDerivationAlgebra

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem ringHom_inverse {E B : Type} [Field E] [CommRing B] (α : B →+* E) (u : B) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem some_congr {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    {h : W.Nonsingular a b} {h' : W.Nonsingular c d} (e1 : a = c) (e2 : b = d) :
    Point.some a b h = Point.some c d h' := by
  subst e1; subst e2; rfl

theorem exists_some_eq {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    (h' : W.Nonsingular c d) (e1 : a = c) (e2 : b = d) :
    ∃ hi : W.Nonsingular a b, Point.some a b hi = Point.some c d h' := by
  subst e1; subst e2; exact ⟨h', rfl⟩

theorem val_eq_one_of_mul {L : Type} [Field L] (O : ValuationSubring L) (a b : L)
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : O.valuation (a * b) = 1) :
    O.valuation a = 1 ∧ O.valuation b = 1 := by
  rw [map_mul] at h
  have h1 : O.valuation a * O.valuation b ≤ O.valuation a * 1 := mul_le_mul' (le_refl _) hb
  have h2 : O.valuation a * O.valuation b ≤ 1 * O.valuation b := mul_le_mul' ha (le_refl _)
  rw [h, mul_one] at h1
  rw [h, one_mul] at h2
  exact ⟨le_antisymm ha h1, le_antisymm hb h2⟩

section Objects

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1 : L) (hx : x1 ∈ O) (hy : y1 ∈ O)

def alL : AA O x1 y1 hx hy →+* L := (algebraMap O L).comp (al0 O x1 y1 hx hy)

theorem localEval_algebraMap (p : MvPolynomial (Fin 2) O) :
    al0 O x1 y1 hx hy (algebraMap _ (AA O x1 y1 hx hy) p) = evT O x1 y1 hx hy p := by
  unfold al0; exact IsLocalization.lift_eq _ _

theorem localEvalField_abscissa : alL O x1 y1 hx hy (xA O x1 y1 hx hy) = x1 := by
  simp [alL, xA, localEval_algebraMap, evT]

theorem localEvalField_ordinate : alL O x1 y1 hx hy (yA O x1 y1 hx hy) = y1 := by
  simp [alL, yA, localEval_algebraMap, evT]

theorem isUnit_of_isUnit_localEval (a : AA O x1 y1 hx hy) (h : IsUnit (al0 O x1 y1 hx hy a)) : IsUnit a := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (pT O x1 y1 hx hy).primeCompl a
  have hspec := IsLocalization.mk'_spec (AA O x1 y1 hx hy) p s
  have hs : IsUnit (evT O x1 y1 hx hy s) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hp : IsUnit (evT O x1 y1 hx hy p) := by
    have := congrArg (al0 O x1 y1 hx hy) hspec
    rw [map_mul, localEval_algebraMap, localEval_algebraMap] at this
    rw [← this]; exact h.mul hs
  have hpc : p ∈ (pT O x1 y1 hx hy).primeCompl := fun hm => by
    have h0 := RingHom.mem_ker.1 (show p ∈ RingHom.ker _ from hm)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hp h0
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (AA O x1 y1 hx hy) (pT O x1 y1 hx hy) p s).2 hpc

theorem unit_of_val (a : AA O x1 y1 hx hy) (h : O.valuation (alL O x1 y1 hx hy a) = 1) : IsUnit a :=
  isUnit_of_isUnit_localEval O x1 y1 hx hy a ((ValuationSubring.valuation_eq_one_iff O _).2 h)

theorem eqA (hw : IsUnit (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1))) :
    yA O x1 y1 hx hy ^ 2 = xA O x1 y1 hx hy ^ 3 - (1 + lA O x1 y1 hx hy) * xA O x1 y1 hx hy ^ 2 +
      lA O x1 y1 hx hy * xA O x1 y1 hx hy := by
  have h := Ring.mul_inverse_cancel _ hw
  unfold lA
  linear_combination (-(yA O x1 y1 hx hy ^ 2)) * h

theorem legendreDerivEval_eq (u : AA O x1 y1 hx hy) :
    legendreDerivEval O x1 y1 hx hy u = 3 * u ^ 2 - 2 * (1 + lA O x1 y1 hx hy) * u + lA O x1 y1 hx hy := by
  simp [legendreDerivEval, fR]; ring

theorem nonsing_alpha {E : Type} [Field E] (α : AA O x1 y1 hx hy →+* E) (l' : E)
    (hl : α (lA O x1 y1 hx hy) = l') (h2y : IsUnit (2 * yA O x1 y1 hx hy))
    (hw : IsUnit (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1))) :
    (Leg l').toAffine.Nonsingular (α (xA O x1 y1 hx hy)) (α (yA O x1 y1 hx hy)) := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    have := congrArg α (eqA O x1 y1 hx hy hw)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hl] at this
    simp only [Leg, a2]
    linear_combination this
  · have := (h2y.map α).ne_zero
    rw [map_mul, map_ofNat] at this
    simpa [Leg] using this

theorem mul_pt_aux {E : Type} [Field E] [DecidableEq E] (α : AA O x1 y1 hx hy →+* E) (l' : E)
    (hl : α (lA O x1 y1 hx hy) = l') (h2y : IsUnit (2 * yA O x1 y1 hx hy))
    (h1 : (Leg l').toAffine.Nonsingular (α (xA O x1 y1 hx hy)) (α (yA O x1 y1 hx hy))) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((multipleCoordinates₂ O x1 y1 hx hy j).1 - xA O x1 y1 hx hy)) →
      ∃ hi : (Leg l').toAffine.Nonsingular (α (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1)
          (α (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2),
        Point.some _ _ hi = (n + 2) • Point.some _ _ h1 := by
  have hay : α (yA O x1 y1 hx hy) ≠ (Leg l').toAffine.negY (α (xA O x1 y1 hx hy)) (α (yA O x1 y1 hx hy)) := by
    have h0 := (h2y.map α).ne_zero
    rw [map_mul, map_ofNat] at h0
    simp only [negY, Leg]
    intro h; apply h0; linear_combination h
  intro n
  induction n with
  | zero =>
    intro _
    show ∃ hi : (Leg l').toAffine.Nonsingular (α (multipleCoordinates₂ O x1 y1 hx hy 2).1) (α (multipleCoordinates₂ O x1 y1 hx hy 2).2),
        Point.some _ _ hi = 2 • Point.some _ _ h1
    rw [two_nsmul, Point.add_self_of_Y_ne hay]
    have hsl := slope_of_Y_ne (W := (Leg l').toAffine) rfl hay
    apply exists_some_eq
    · show α ((LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addX (xA O x1 y1 hx hy) (xA O x1 y1 hx hy)
        (legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) * Ring.inverse (2 * yA O x1 y1 hx hy))) = _
      rw [hsl, legendreDerivEval_eq]
      simp only [addX, negY, LegendreCurveOverRing, Leg, a2, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, map_zero, ringHom_inverse α _ h2y, hl]
      ring
    · show α ((LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addY (xA O x1 y1 hx hy) (xA O x1 y1 hx hy)
        (yA O x1 y1 hx hy)
        (legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) * Ring.inverse (2 * yA O x1 y1 hx hy))) = _
      rw [hsl, legendreDerivEval_eq]
      simp only [addY, negAddY, addX, negY, LegendreCurveOverRing, Leg, a2, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_ofNat, map_zero, ringHom_inverse α _ h2y, hl]
      ring
  | succ n ih =>
    intro hu
    obtain ⟨hi, hP⟩ := ih (fun j hj hjn => hu j hj (by omega))
    show ∃ hi : (Leg l').toAffine.Nonsingular (α (multipleCoordinates₂ O x1 y1 hx hy (n + 3)).1)
        (α (multipleCoordinates₂ O x1 y1 hx hy (n + 3)).2), Point.some _ _ hi = (n + 2 + 1) • Point.some _ _ h1
    have hu2 := hu (n + 2) (by omega) (by omega)
    have hne : α (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 ≠ α (xA O x1 y1 hx hy) := by
      have h0 := (hu2.map α).ne_zero
      rw [map_sub] at h0
      exact sub_ne_zero.1 h0
    rw [succ_nsmul, ← hP, Point.add_of_X_ne hne]
    have hsl := slope_of_X_ne (W := (Leg l').toAffine) (y₁ := α (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2)
      (y₂ := α (yA O x1 y1 hx hy)) hne
    apply exists_some_eq
    · show α ((LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addX (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 (xA O x1 y1 hx hy)
        (((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 - yA O x1 y1 hx hy) *
          Ring.inverse ((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 - xA O x1 y1 hx hy))) = _
      rw [hsl]
      simp only [addX, LegendreCurveOverRing, Leg, a2, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_zero, ringHom_inverse α _ hu2, hl]
      ring
    · show α ((LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addY (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 (xA O x1 y1 hx hy)
        (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2
        (((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 - yA O x1 y1 hx hy) *
          Ring.inverse ((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 - xA O x1 y1 hx hy))) = _
      rw [hsl]
      simp only [addY, negAddY, addX, negY, LegendreCurveOverRing, Leg, a2, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_zero, ringHom_inverse α _ hu2, hl]
      ring

end Objects

end

end IsogenyEstimate.L.ChordDerivationAlgebra

namespace IsogenyEstimate.L.ChordDerivationAlgebra

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Main

variable {L : Type} [Field L]

theorem val_nat_le (O : ValuationSubring L) (n : ℕ) : O.valuation (n : L) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (natCast_mem O n)

theorem val_two (O : ValuationSubring L) (N : ℕ) (hv2N : O.valuation (2 * (N : L)) = 1) :
    O.valuation (2 : L) = 1 ∧ O.valuation (N : L) = 1 :=
  val_eq_one_of_mul O 2 N (by exact_mod_cast val_nat_le O 2) (val_nat_le O N) hv2N

theorem neg_some_zero {l a : L} (h : (Leg l).toAffine.Nonsingular a 0) :
    -Point.some a 0 h = Point.some a 0 h := by
  rw [Point.neg_some]; exact some_congr rfl (by simp [negY, Leg])

variable [DecidableEq L]

theorem two_torsion {l a : L} (h : (Leg l).toAffine.Nonsingular a 0) (n : ℕ) :
    (2 * n) • Point.some a 0 h = 0 := by
  have h2 : Point.some a 0 h + Point.some a 0 h = 0 := by
    nth_rw 2 [← neg_some_zero h]; exact add_neg_cancel _
  rw [mul_nsmul, two_nsmul, h2, smul_zero]

variable [CharZero L]

theorem torsion_coords_mem_valuationSubring (hint : IsogenyEstimate.C.TorsionCoordinatesIntegral) (l0 x1 y1 : L) (h : (Leg l0).toAffine.Nonsingular x1 y1) (N : ℕ)
    (O : ValuationSubring L) (hN : 5 ≤ N) (hord : addOrderOf (Point.some x1 y1 h) = N)
    (hU : UnitsO O l0 N) : x1 ∈ O ∧ y1 ∈ O := by
  obtain ⟨hv2N, -, hvl, hv1l⟩ := hU
  have hNP : N • Point.some x1 y1 h = 0 := hord ▸ addOrderOf_nsmul_eq_zero _
  have hP0 : Point.some x1 y1 h ≠ 0 := by simp
  obtain ⟨h1, h2⟩ := hint L O l0 N (by omega) hv2N hvl hv1l _ hNP hP0
  exact ⟨(O.valuation_le_one_iff x1).1 h1, (O.valuation_le_one_iff y1).1 h2⟩

theorem L1units (hyu : IsogenyEstimate.C.C4y) (hdiff : IsogenyEstimate.C.C4diff) (l0 x1 y1 : L)
    (h : (Leg l0).toAffine.Nonsingular x1 y1) (N : ℕ) (O : ValuationSubring L) (hN : 5 ≤ N)
    (hord : addOrderOf (Point.some x1 y1 h) = N) (hU : UnitsO O l0 N) (hx : x1 ∈ O) (hy : y1 ∈ O) :
    O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧ O.valuation y1 = 1 ∧
      IsUnit (2 * yA O x1 y1 hx hy) ∧ IsUnit (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1)) ∧
      alL O x1 y1 hx hy (lA O x1 y1 hx hy) = l0 ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((multipleCoordinates₂ O x1 y1 hx hy i).1 - xA O x1 y1 hx hy) := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = Point.some x1 y1 h := ⟨_, rfl⟩
  rw [← hPdef] at hord
  obtain ⟨hv2N, -, hvl, hv1l⟩ := hU
  have hl0 : l0 ≠ 0 := by rintro rfl; simp at hvl
  have hl1 : l0 ≠ 1 := by rintro rfl; simp at hv1l
  have hNpos : 0 < N := by omega
  have hNP : N • P = 0 := hord ▸ addOrderOf_nsmul_eq_zero _
  have hsm : ∀ i, 0 < i → i < N → i • P ≠ 0 := fun i h0 hi =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (hord ▸ hi)
  have hP0 : P ≠ 0 := by simpa using hsm 1 one_pos (by omega)
  obtain ⟨hv2, -⟩ := val_two O N hv2N
  have hyv : O.valuation y1 = 1 := by
    have := hyu L O l0 N hNpos hv2N hvl hv1l P hNP hP0 (hsm 2 (by norm_num) (by omega))
    rw [hPdef] at this; exact this
  have hv4N : O.valuation (2 * (((2 * N : ℕ)) : L)) = 1 := by
    push_cast; rw [map_mul, hv2, hv2N, one_mul]
  have hdiff2 : ∀ (a : L) (ha : (Leg l0).toAffine.Nonsingular a 0), O.valuation (x1 - a) = 1 := by
    intro a ha
    have hQ := two_torsion ha N
    have hQ1 : 2 • Point.some a 0 ha = 0 := by simpa using two_torsion ha 1
    have hne : P ≠ Point.some a 0 ha := fun he => hsm 2 (by norm_num) (by omega) (by rw [he]; exact hQ1)
    have hne' : P ≠ -Point.some a 0 ha := by rw [neg_some_zero]; exact hne
    have hQ0 : Point.some a 0 ha ≠ 0 := by intro h0; cases h0
    have h2NP : (2 * N) • P = 0 := by rw [mul_nsmul', hNP, smul_zero]
    have := hdiff L O l0 (2 * N) (by omega) hv4N hvl hv1l _ _ h2NP hQ hP0 hQ0 hne hne'
    rw [hPdef] at this; exact this
  have hvx : O.valuation x1 = 1 := by simpa using hdiff2 0 (leg_nonsingular_zero hl0)
  have he1 : (Leg l0).toAffine.Nonsingular 1 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simp only [Leg, a2]; ring, Or.inl ?_⟩
    simp only [Leg, a2]
    intro hc; apply hl1; linear_combination hc
  have hvx1 : O.valuation (x1 - 1) = 1 := hdiff2 1 he1
  have h2y : IsUnit (2 * yA O x1 y1 hx hy) := unit_of_val O x1 y1 hx hy _
    (by rw [map_mul, map_ofNat, localEvalField_ordinate, map_mul, hv2, hyv, one_mul])
  have hw : IsUnit (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1)) := unit_of_val O x1 y1 hx hy _
    (by rw [map_mul, map_sub, map_one, localEvalField_abscissa, map_mul, hvx, hvx1, one_mul])
  have hl : alL O x1 y1 hx hy (lA O x1 y1 hx hy) = l0 := by
    have hx0 : x1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have hx10 : x1 - 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx1; exact zero_ne_one hvx1
    have he : y1 ^ 2 = x1 ^ 3 - (1 + l0) * x1 ^ 2 + l0 * x1 := by
      have := (equation_iff x1 y1).1 h.1
      simp only [Leg, a2] at this; linear_combination this
    unfold lA
    rw [map_sub, map_mul, map_pow, ringHom_inverse _ _ hw, map_mul, map_sub, map_one, localEvalField_abscissa, localEvalField_ordinate, he]
    field_simp
    ring
  have h1' := nonsing_alpha O x1 y1 hx hy (alL O x1 y1 hx hy) l0 hl h2y hw
  have hPP : Point.some _ _ h1' = P := by rw [hPdef]; exact some_congr (localEvalField_abscissa ..) (localEvalField_ordinate ..)
  refine ⟨hvx, hvx1, hyv, h2y, hw, hl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hi2 hiN
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hi, hPi⟩ := mul_pt_aux O x1 y1 hx hy (alL O x1 y1 hx hy) l0 hl h2y h1' j
      (fun j' hj' hj'j => IH j' (by omega) hj' (by omega))
    rw [hPP] at hPi
    have hS : xc ((j + 2) • P) = alL O x1 y1 hx hy (multipleCoordinates₂ O x1 y1 hx hy (j + 2)).1 := by
      rw [← hPi]; rfl
    have hNS : N • ((j + 2) • P) = 0 := by rw [smul_comm, hNP, smul_zero]
    have hS0 := hsm (j + 2) (by omega) (by omega)
    have hST : (j + 2) • P ≠ P := fun he => hsm (j + 1) (by omega) (by omega)
      (by rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul] at he; exact add_eq_right.mp he)
    have hSmT : (j + 2) • P ≠ -P := fun he => hsm (j + 3) (by omega) (by omega)
      (by rw [show j + 3 = (j + 2) + 1 from rfl, succ_nsmul, he, neg_add_cancel])
    have hv := hdiff L O l0 N hNpos hv2N hvl hv1l _ _ hNS hNP hS0 hP0 hST hSmT
    rw [hS, hPdef] at hv
    apply unit_of_val
    rw [map_sub, localEvalField_abscissa]; exact hv

end Main

end

end IsogenyEstimate.L.ChordDerivationAlgebra

namespace IsogenyEstimate.L

open WeierstrassCurve.Affine

theorem torsion_lifting_of_integrality (hint : IsogenyEstimate.C.TorsionCoordinatesIntegral) (hyu : IsogenyEstimate.C.C4y) (hdiff : IsogenyEstimate.C.C4diff) : IsogenyEstimate.L.L1i := by
  intro L _ _ _ l0 x1 y1 h N O hN hord hU
  obtain ⟨hx, hy⟩ := ChordDerivationAlgebra.torsion_coords_mem_valuationSubring hint l0 x1 y1 h N O hN hord hU
  obtain ⟨hvx, hvx1, -, h2y, hw, hl, hu⟩ := ChordDerivationAlgebra.L1units hyu hdiff l0 x1 y1 h N O hN hord hU hx hy
  refine ⟨hx, hy, hvx, hvx1, h2y, hu, hw, hl, ?_⟩
  intro E _ _ α i hi0 hiN
  have h1 := ChordDerivationAlgebra.nonsing_alpha O x1 y1 hx hy α _ rfl h2y hw
  refine ⟨h1, ?_⟩
  rcases i with _ | _ | j
  · omega
  · exact ⟨h1, (one_nsmul _).symm⟩
  · exact ChordDerivationAlgebra.mul_pt_aux O x1 y1 hx hy α _ rfl h2y h1 j (fun j' hj' hj'j => hu j' hj' (by omega))

end IsogenyEstimate.L

namespace IsogenyEstimate.L.ChordDerivationAlgebra

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Deriv

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1 : L) (hx : x1 ∈ O) (hy : y1 ∈ O)

theorem exists_der (hw : IsUnit (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1))) :
    ∃ d : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy), VanishesOnValuationSubring (O := O) d ∧
      d (xA O x1 y1 hx hy) = 2 * yA O x1 y1 hx hy ∧
      d (yA O x1 y1 hx hy) = legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) := by
  let W : MvPolynomial (Fin 2) O := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  let D0 : Derivation O (MvPolynomial (Fin 2) O) (MvPolynomial (Fin 2) O) :=
    MvPolynomial.mkDerivation O ![2 * MvPolynomial.X 1 * W,
      W * (3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0) +
        (1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 0 * W - MvPolynomial.X 1 ^ 2)]
  obtain ⟨D', hD', -⟩ := IsogenyEstimate.G.G1i_holds ℤ (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy)
    (pT O x1 y1 hx hy).primeCompl (D0.restrictScalars ℤ)
  have hR : ∀ p, (D0.restrictScalars ℤ) p = D0 p := fun _ => rfl
  have hX0 : algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) (MvPolynomial.X 0) = xA O x1 y1 hx hy := rfl
  have hX1 : algebraMap (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) (MvPolynomial.X 1) = yA O x1 y1 hx hy := rfl
  have h := Ring.mul_inverse_cancel _ hw
  refine ⟨Ring.inverse (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1)) • D', ?_, ?_, ?_⟩
  · intro c
    have : IsScalarTower O (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy) :=
      inferInstanceAs (IsScalarTower O _ (Localization.AtPrime (pT O x1 y1 hx hy)))
    rw [Derivation.smul_apply, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin 2) O) (AA O x1 y1 hx hy), hD',
      hR, Derivation.map_algebraMap, map_zero, smul_zero]
  · rw [Derivation.smul_apply, ← hX0, hD', hR]
    simp only [D0, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, map_mul, map_sub, map_ofNat,
      map_one, hX0, hX1, smul_eq_mul]
    linear_combination (2 * yA O x1 y1 hx hy) * h
  · rw [Derivation.smul_apply, ← hX1, hD', hR]
    simp only [D0, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_ofNat, map_one, map_pow, map_add, hX0, hX1, smul_eq_mul]
    rw [legendreDerivEval_eq]
    unfold lA
    linear_combination (xA O x1 y1 hx hy ^ 2 - xA O x1 y1 hx hy) * h

theorem der_l (d : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy)) (hw : IsUnit (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1)))
    (hdx : d (xA O x1 y1 hx hy) = 2 * yA O x1 y1 hx hy)
    (hdy : d (yA O x1 y1 hx hy) = legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy)) :
    d (lA O x1 y1 hx hy) = 0 := by
  have h := Ring.mul_inverse_cancel _ hw
  have hdw : d (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1)) =
      (2 * xA O x1 y1 hx hy - 1) * (2 * yA O x1 y1 hx hy) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hdx]; simp only [smul_eq_mul]; ring
  have hdu := deriv_inv_of_mul d _ _ h
  rw [hdw] at hdu
  rw [legendreDerivEval_eq] at hdy
  unfold lA at hdy ⊢
  rw [map_sub, Derivation.leibniz, hdu, pow_two, Derivation.leibniz, hdx, hdy]
  simp only [smul_eq_mul]
  linear_combination (-2 * yA O x1 y1 hx hy) * h

theorem legendre_multiples_derivation_formula (d : Derivation ℤ (AA O x1 y1 hx hy) (AA O x1 y1 hx hy)) (h2y : IsUnit (2 * yA O x1 y1 hx hy))
    (hw : IsUnit (xA O x1 y1 hx hy * (xA O x1 y1 hx hy - 1)))
    (hdx : d (xA O x1 y1 hx hy) = 2 * yA O x1 y1 hx hy)
    (hdy : d (yA O x1 y1 hx hy) = 3 * xA O x1 y1 hx hy ^ 2 - 2 * (1 + lA O x1 y1 hx hy) * xA O x1 y1 hx hy +
      lA O x1 y1 hx hy)
    (hdl : d (lA O x1 y1 hx hy) = 0) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((multipleCoordinates₂ O x1 y1 hx hy j).1 - xA O x1 y1 hx hy)) →
      d (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 = 2 * ((n + 2 : ℕ) : AA O x1 y1 hx hy) * (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 ∧
      d (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 = ((n + 2 : ℕ) : AA O x1 y1 hx hy) *
        (3 * (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 ^ 2 - 2 * (1 + lA O x1 y1 hx hy) * (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 +
          lA O x1 y1 hx hy) ∧
      (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 ^ 2 = (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 ^ 3 -
        (1 + lA O x1 y1 hx hy) * (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 ^ 2 +
          lA O x1 y1 hx hy * (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx2 : (multipleCoordinates₂ O x1 y1 hx hy 2).1 =
        (legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) * Ring.inverse (2 * yA O x1 y1 hx hy)) ^ 2 +
          (1 + lA O x1 y1 hx hy) - xA O x1 y1 hx hy - xA O x1 y1 hx hy := by
      show (LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addX (xA O x1 y1 hx hy) (xA O x1 y1 hx hy)
        (legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) * Ring.inverse (2 * yA O x1 y1 hx hy)) = _
      simp only [addX, LegendreCurveOverRing]; ring
    have hy2 : (multipleCoordinates₂ O x1 y1 hx hy 2).2 =
        -((legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) * Ring.inverse (2 * yA O x1 y1 hx hy)) *
          ((multipleCoordinates₂ O x1 y1 hx hy 2).1 - xA O x1 y1 hx hy) + yA O x1 y1 hx hy) := by
      rw [show (multipleCoordinates₂ O x1 y1 hx hy 2).2 = (LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addY (xA O x1 y1 hx hy)
          (xA O x1 y1 hx hy) (yA O x1 y1 hx hy)
          (legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) * Ring.inverse (2 * yA O x1 y1 hx hy)) from rfl,
        show (multipleCoordinates₂ O x1 y1 hx hy 2).1 = (LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addX (xA O x1 y1 hx hy)
          (xA O x1 y1 hx hy)
          (legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy) * Ring.inverse (2 * yA O x1 y1 hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, LegendreCurveOverRing]; ring
    have key := double_step d (xA O x1 y1 hx hy) (yA O x1 y1 hx hy) (lA O x1 y1 hx hy)
      (Ring.inverse (2 * yA O x1 y1 hx hy)) _ _ _ (eqA O x1 y1 hx hy hw)
      (Ring.mul_inverse_cancel _ h2y) hdx hdy hdl (by rw [legendreDerivEval_eq]) hx2 hy2
    show d (multipleCoordinates₂ O x1 y1 hx hy 2).1 = 2 * ((2 : ℕ) : AA O x1 y1 hx hy) * (multipleCoordinates₂ O x1 y1 hx hy 2).2 ∧ _
    push_cast
    exact key
  | succ n ih =>
    intro hu
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj hjn => hu j hj (by omega))
    have ht := Ring.mul_inverse_cancel _ (hu (n + 2) (by omega) (by omega))
    have hx3 : (multipleCoordinates₂ O x1 y1 hx hy (n + 3)).1 =
        (((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 - yA O x1 y1 hx hy) *
          Ring.inverse ((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 - xA O x1 y1 hx hy)) ^ 2 +
          (1 + lA O x1 y1 hx hy) - (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 - xA O x1 y1 hx hy := by
      show (LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addX (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 (xA O x1 y1 hx hy)
        (((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 - yA O x1 y1 hx hy) *
          Ring.inverse ((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 - xA O x1 y1 hx hy)) = _
      simp only [addX, LegendreCurveOverRing]; ring
    have hy3 : (multipleCoordinates₂ O x1 y1 hx hy (n + 3)).2 =
        -((((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 - yA O x1 y1 hx hy) *
          Ring.inverse ((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 - xA O x1 y1 hx hy)) *
          ((multipleCoordinates₂ O x1 y1 hx hy (n + 3)).1 - (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1) + (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2) := by
      rw [show (multipleCoordinates₂ O x1 y1 hx hy (n + 3)).2 = (LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addY
          (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 (xA O x1 y1 hx hy) (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2
          (((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 - yA O x1 y1 hx hy) *
            Ring.inverse ((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 - xA O x1 y1 hx hy)) from rfl,
        show (multipleCoordinates₂ O x1 y1 hx hy (n + 3)).1 = (LegendreCurveOverRing (lA O x1 y1 hx hy)).toAffine.addX
          (multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 (xA O x1 y1 hx hy)
          (((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).2 - yA O x1 y1 hx hy) *
            Ring.inverse ((multipleCoordinates₂ O x1 y1 hx hy (n + 2)).1 - xA O x1 y1 hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, LegendreCurveOverRing]; ring
    have key := chord_step d (xA O x1 y1 hx hy) (yA O x1 y1 hx hy) (lA O x1 y1 hx hy) _ _ _
      ((n + 2 : ℕ) : AA O x1 y1 hx hy) _ _ _ (eqA O x1 y1 hx hy hw) h3 ht hdx hdy hdl h1 h2 rfl hx3 hy3
    have hk : ((n + 1 + 2 : ℕ) : AA O x1 y1 hx hy) = ((n + 2 : ℕ) : AA O x1 y1 hx hy) + 1 := by push_cast; ring
    rw [hk]
    exact key

end Deriv

end

end IsogenyEstimate.L.ChordDerivationAlgebra

namespace IsogenyEstimate.L

open WeierstrassCurve.Affine

theorem invariantDerivationFormulas_of_C4 (hyu : IsogenyEstimate.C.C4y) (hdiff : IsogenyEstimate.C.C4diff) : IsogenyEstimate.L.InvariantDerivationFormulas := by
  intro L _ _ _ l0 x1 y1 h N O hN hord hU hx hy
  obtain ⟨hvx, hvx1, hyv, h2y, hw, hl, hu⟩ :=
    ChordDerivationAlgebra.L1units hyu hdiff l0 x1 y1 h N O hN hord hU hx hy
  obtain ⟨d, hOL, hdx, hdy⟩ := ChordDerivationAlgebra.exists_der O x1 y1 hx hy hw
  have hdl := ChordDerivationAlgebra.der_l O x1 y1 hx hy d hw hdx hdy
  have hdy' := hdy
  rw [ChordDerivationAlgebra.legendreDerivEval_eq] at hdy'
  have hpts := ChordDerivationAlgebra.legendre_multiples_derivation_formula O x1 y1 hx hy d h2y hw hdx hdy' hdl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have h1' := ChordDerivationAlgebra.nonsing_alpha O x1 y1 hx hy (ChordDerivationAlgebra.alL O x1 y1 hx hy) l0 hl h2y hw
  have hPP : Point.some _ _ h1' = Point.some x1 y1 h :=
    ChordDerivationAlgebra.some_congr (ChordDerivationAlgebra.localEvalField_abscissa ..) (ChordDerivationAlgebra.localEvalField_ordinate ..)
  obtain ⟨hi, hPi⟩ := ChordDerivationAlgebra.mul_pt_aux O x1 y1 hx hy (ChordDerivationAlgebra.alL O x1 y1 hx hy) l0 hl h2y h1' m
    (fun j hj hjm => hu j hj (by omega))
  have hNP : (m + 3) • Point.some x1 y1 h = 0 := hord ▸ addOrderOf_nsmul_eq_zero _
  have hneg : (m + 2) • Point.some x1 y1 h = -Point.some x1 y1 h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact hNP
  rw [hPP, hneg, Point.neg_some] at hPi
  obtain ⟨hX, hY⟩ := Point.some.inj hPi
  simp only [negY, Leg, zero_mul, sub_zero] at hY
  have hh : hhA O x1 y1 hx hy (m + 3) = (multipleCoordinates₂ O x1 y1 hx hy (m + 2)).1 - xA O x1 y1 hx hy := rfl
  have hdh : ChordDerivationAlgebra.alL O x1 y1 hx hy (d (hhA O x1 y1 hx hy (m + 3))) = -2 * ((m + 3 : ℕ) : L) * y1 := by
    rw [hh, map_sub, (hpts m (fun j hj hjm => hu j hj (by omega))).1, hdx]
    simp only [map_sub, map_mul, map_ofNat, map_natCast, ChordDerivationAlgebra.localEvalField_ordinate, hY]
    push_cast; ring
  refine ⟨d, hOL, hdx, hdy, hdl, ?_, ?_, ?_, ?_⟩
  · intro i hi0 hiN
    rcases i with _ | _ | j
    · omega
    · show d (xA O x1 y1 hx hy) = 2 * ((1 : ℕ) : AA O x1 y1 hx hy) * yA O x1 y1 hx hy ∧
        d (yA O x1 y1 hx hy) = ((1 : ℕ) : AA O x1 y1 hx hy) * legendreDerivEval O x1 y1 hx hy (xA O x1 y1 hx hy)
      rw [hdx, hdy]; push_cast; ring_nf; exact ⟨trivial, trivial⟩
    · obtain ⟨e1, e2, -⟩ := hpts j (fun j' hj' hj'j => hu j' hj' (by omega))
      rw [ChordDerivationAlgebra.legendreDerivEval_eq]
      exact ⟨e1, e2⟩
  · apply Subtype.ext
    have : ChordDerivationAlgebra.alL O x1 y1 hx hy (hhA O x1 y1 hx hy (m + 3)) = 0 := by
      rw [hh, map_sub, hX, ChordDerivationAlgebra.localEvalField_abscissa, sub_self]
    exact this
  · exact hdh
  · rw [ValuationSubring.valuation_eq_one_iff]
    show O.valuation (ChordDerivationAlgebra.alL O x1 y1 hx hy (d (hhA O x1 y1 hx hy (m + 3)))) = 1
    obtain ⟨hv2, -⟩ := ChordDerivationAlgebra.val_two O (m + 3) hU.1
    rw [hdh, show -2 * ((m + 3 : ℕ) : L) * y1 = -(2 * ((m + 3 : ℕ) : L) * y1) by ring, Valuation.map_neg,
      map_mul, hU.1, hyv, one_mul]

end IsogenyEstimate.L
