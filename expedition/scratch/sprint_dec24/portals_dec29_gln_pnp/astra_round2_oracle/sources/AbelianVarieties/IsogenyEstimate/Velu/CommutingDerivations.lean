import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V.VeluCommutingDerivations

variable {Om : Type} [Field Om] (d e : Derivation ℤ (RatFunc Om) (RatFunc Om))

theorem der_two (D : Derivation ℤ (RatFunc Om) (RatFunc Om)) : D (2 : RatFunc Om) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem der_three (D : Derivation ℤ (RatFunc Om) (RatFunc Om)) : D (3 : RatFunc Om) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem second_order_eq_of_velu_equation (qh rh nh X F F1 : RatFunc Om) (hdF : d F = F1) (hdq : d qh = 0) (hdr : d rh = 0)
    (hdn : d nh = 0) (hV2 : F * d X ^ 2 = nh * (X ^ 3 - 3 * qh * X + 2 * rh)) (hX1 : d X ≠ 0) :
    F1 * d X + 2 * F * d (d X) = 3 * nh * (X ^ 2 - qh) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, der_two, der_three, smul_eq_mul,
    nsmul_eq_mul, hdF, hdq, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem step1 (x lh ph qh rh nh ah k1 k2 Lam X F F1 : RatFunc Om)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d lh = 0) (hel : e lh = 1)
    (hdq : d qh = 0) (heq : e qh = 2 * qh * k1 - 2 * rh * k2)
    (hdr : d rh = 0) (her : e rh = 3 * rh * k1 - 3 * qh ^ 2 * k2)
    (hdn : d nh = 0) (hen : e nh = 0) (hda : d ah = 0) (hdk1 : d k1 = 0) (hdk2 : d k2 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - lh)) (hF1 : F1 = 3 * x ^ 2 - 2 * (1 + lh) * x + lh)
    (hV1 : X = x + ph - (F1 * Lam + 2 * F * d Lam))
    (hV2 : F * d X ^ 2 = nh * (X ^ 3 - 3 * qh * X + 2 * rh))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * ah * lh * (lh - 1) = 1) :
    F1 * ((e X - (k2 * X ^ 2 + k1 * X - 2 * qh * k2) + 2 * ah * x * (x - 1) * d X -
          k2 * F * Lam * d X) / (d X * F)) +
      2 * F * d ((e X - (k2 * X ^ 2 + k1 * X - 2 * qh * k2) + 2 * ah * x * (x - 1) * d X -
          k2 * F * Lam * d X) / (d X * F)) =
      (k1 - k2 * ph - 2 * ah * lh) + (2 * ah - k2) * x := by
  have hdF : d F = F1 := by
    rw [hF, hF1]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, hel]
    ring
  have hMX := second_order_eq_of_velu_equation d qh rh nh X F F1 hdF hdq hdr hdn hV2 hX1
  have he2 := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, der_two, der_three, smul_eq_mul,
    nsmul_eq_mul, heF, heq, her, hen, ← hcomm X] at he2
  obtain ⟨z, hzdef⟩ : ∃ z, z = (e X - (k2 * X ^ 2 + k1 * X - 2 * qh * k2) + 2 * ah * x * (x - 1) * d X -
      k2 * F * Lam * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← hzdef]
  have hz : z * (d X * F) = e X - (k2 * X ^ 2 + k1 * X - 2 * qh * k2) + 2 * ah * x * (x - 1) * d X -
      k2 * F * Lam * d X := by
    rw [hzdef]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have hdz := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, der_two, der_three, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, hdF, hdx, hdq, hda, hdk1, hdk2] at hdz
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * hdz +
    (-z * F * d X + 2 * ah * x * (x - 1) * d X - k2 * F * Lam * d X) * hMX -
    3 * nh * (X ^ 2 - qh) * hz + he2 - (3 * k2 * X + 3 * k1) * hV2 - k2 * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF hF1
  ring1

theorem step2 (x lh ph qh nh ah Lam X F F1 : RatFunc Om)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d lh = 0) (hel : e lh = 1)
    (hdn : d nh = 0) (hdp : d ph = 0) (hda : d ah = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - lh)) (hF1 : F1 = 3 * x ^ 2 - 2 * (1 + lh) * x + lh)
    (hV1 : X = x + ph - (F1 * Lam + 2 * F * d Lam))
    (hMX : F1 * d X + 2 * F * d (d X) = 3 * nh * (X ^ 2 - qh))
    (hη : e X = (2 * ah * X ^ 2 + 2 * ah * (ph + lh) * X - 2 * qh * (2 * ah)) -
      2 * ah * x * (x - 1) * d X + 2 * ah * F * Lam * d X)
    (hn : nh ≠ 0) (ha : 2 * ah * lh * (lh - 1) = 1) :
    F1 * (e Lam + ah * (d X / nh + (X + 3 * x - 2 - ph) * Lam + 2 * x * (x - 1) * d Lam - 1)) +
      2 * F * d (e Lam + ah * (d X / nh + (X + 3 * x - 2 - ph) * Lam + 2 * x * (x - 1) * d Lam - 1)) =
      (e ph - ah * (ph ^ 2 + 2 * lh * ph + lh - qh)) + 0 * x := by
  have hdF : d F = F1 := by
    rw [hF, hF1]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, hel]
    ring
  have hdF1 : d F1 = 6 * x - 2 * (1 + lh) := by
    rw [hF1]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, der_two, der_three,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have heF1 : e F1 = -(2 * x - 1) := by
    rw [hF1]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, der_two, der_three,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, hel]
    ring
  have heV1 := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, der_two, smul_eq_mul, hex, heF, heF1,
    ← hcomm Lam] at heV1
  have hdV1 := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, der_two, smul_eq_mul, hdx, hdp, hdF, hdF1] at hdV1
  have hinv : nh * nh⁻¹ = 1 := mul_inv_cancel₀ hn
  have hMX' : F1 * (d X * nh⁻¹) + 2 * F * (d (d X) * nh⁻¹) = 3 * (X ^ 2 - qh) := by
    linear_combination nh⁻¹ * hMX + 3 * (X ^ 2 - qh) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, der_two,
    der_three, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, hdp, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at hdV1 hMX' hη ⊢
  subst hdV1
  subst hV1
  subst hF hF1
  linear_combination heV1 - hη + ah * hMX' - ((2 * x - 1) * Lam + 2 * x * (x - 1) * d Lam) * ha

end IsogenyEstimate.V.VeluCommutingDerivations
