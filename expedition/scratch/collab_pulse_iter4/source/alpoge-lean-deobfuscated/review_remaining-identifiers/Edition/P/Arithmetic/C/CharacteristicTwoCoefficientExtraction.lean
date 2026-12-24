/- Reading edition
Establishes a characteristic-two expansion, extracts coefficients from bounded splitting
identities, and constructs a ring homomorphism whose kernel satisfies a prescribed size
bound.
-/

import P.Arithmetic.I.IndependentReductionCoefficients

noncomputable section
namespace ArithmeticCore.GaussNorm
open ArithmeticCore.ValuationComplexes

theorem char_two_perturbed_product_expansion {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p m e y k l h w b c G i j x n Q N a d : B}
    (hQ : Q = s * (1 + t) + p * r * t + h * t) (hs : s ^ 2 + t + p ^ 2 * s - (e * Q + k * t ^ 2 + l * 1) = y * G)
    (hr : r ^ 2 = Q + n) (h4 : e ^ 2 + m = y ^ 2 * i) (h5 : k ^ 2 + l ^ 2 + h ^ 4 + m * (k + l) = y ^ 2 * j)
    (hx : m * p ^ 2 + e ^ 3 = y ^ 2 * x) (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r)
    (h0 : h = w + c) (hN : N = (t + m * (a + p ^ 2 * d)) * (1 + m * a)) (g1 : y ^ 2 * p = 0) (reduce_last_normalized_ratio_eq_one : y ^ 2 * k = 0)
    (hWronskian4 : y ^ 2 * l = 0) (hRationalDeriv : y ^ 2 * h = 0) (hLengthReduction : y ^ 2 * y = 0) (hFiniteness7 : m * y = 0) (hmSq : m ^ 2 = 0) (hMulN : m * n = 0)
    (hnSq : n ^ 2 = 0) (hPSqM : (p ^ 2) ^ 2 * m = 0) :
    Q ^ 4 * N = y ^ 2 * (i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * G ^ 2 * t) +
      t ^ 7 * (1 + p ^ 4 * (s ^ 2 + p ^ 2 * r ^ 2 + h ^ 2) + k ^ 2 * t * N + e ^ 2 * (h ^ 2 + s ^ 2) + m * p ^ 2 * Q +
        m * k + m * a + m + m * p ^ 2 * b) +
      (t ^ 3 + p ^ 4 * t * s ^ 2 + l ^ 2 * N + e ^ 2 * (h ^ 2 * t ^ 3 + t * s ^ 2) + m * l * t ^ 3 +
        t ^ 2 * m * (a + p ^ 2 * d) + m * (1 + p ^ 2 * w) * t ^ 3) := by
  have hQSq : Q ^ 2 = s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2 := by
    c2 two, (Q + s * (1 + t) + p * r * t + h * t) * hQ
  have hQPow4 : Q ^ 4 = s ^ 4 * (1 + t) ^ 4 + p ^ 4 * Q ^ 2 * t ^ 4 + h ^ 4 * t ^ 4 := by
    c2 two, (Q ^ 2 + s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2) * hQSq +
      p ^ 4 * t ^ 4 * ((r ^ 2 + Q + n) * hr + hnSq)
  have hSPow4 : s ^ 4 = t ^ 2 + p ^ 4 * s ^ 2 + e ^ 2 * Q ^ 2 + k ^ 2 * t ^ 4 + l ^ 2 + y ^ 2 * G ^ 2 := by
    c2 two, (s ^ 2 + t + p ^ 2 * s + e * Q + k * t ^ 2 + l + y * G) * hs
  have hA : e ^ 2 * s ^ 2 = e ^ 2 * t + m * p ^ 2 * s + m * p ^ 2 * Q + y ^ 2 * x * s * (1 + t) + m * (k * t ^ 2 + l) := by
    c2 two, e ^ 2 * hs + (p ^ 2 * s + k * t ^ 2 + l + y * G) * h4 + i * (p * s * g1 + t ^ 2 * reduce_last_normalized_ratio_eq_one + hWronskian4 + G * hLengthReduction) +
      G * hFiniteness7 + Q * hx + y ^ 2 * x * hQ + x * t * (r * g1 + hRationalDeriv)
  have hB : e ^ 2 * Q ^ 2 = e ^ 2 * s ^ 2 * (1 + t) ^ 2 + m * p ^ 2 * Q * t ^ 2 + e ^ 2 * h ^ 2 * t ^ 2 := by
    c2 two, e ^ 2 * hQSq + p ^ 2 * r ^ 2 * t ^ 2 * h4 + i * p * r ^ 2 * t ^ 2 * g1 + m * p ^ 2 * t ^ 2 * hr +
      p ^ 2 * t ^ 2 * hMulN
  have hC : m * Q ^ 4 = m * (t ^ 2 * (1 + t) ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) := by
    c2 two, m * hQPow4 + m * (1 + t) ^ 4 * hSPow4 + (Q ^ 2 * t ^ 4 + s ^ 2 * (1 + t) ^ 4) * hPSqM + m * Q ^ 2 * (1 + t) ^ 4 * h4 +
      m * t ^ 4 * h5 + (Q ^ 2 * (1 + t) ^ 4 + (k + l) * t ^ 4) * hmSq +
      y * (i * Q ^ 2 * (1 + t) ^ 4 + j * t ^ 4 + G ^ 2 * (1 + t) ^ 4) * hFiniteness7
  have hNEq : N = t + m * (a * (1 + t) + p ^ 2 * d) := by c2 two, hN + a * (a + p ^ 2 * d) * hmSq
  c2 two, (Q ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) * hNEq + (a * (1 + t) + p ^ 2 * d) * hC + t * hQPow4 + t * (1 + t) ^ 4 * hSPow4 +
    p ^ 4 * t ^ 5 * hQSq + t * (1 + t) ^ 4 * hB + t ^ 3 * (1 + t) ^ 2 * hA + t ^ 5 * h5 + t ^ 4 * (1 + t) ^ 2 * h4 +
    m * (t ^ 3 + t ^ 6) * ha + m * p ^ 2 * t ^ 6 * (hd + h0) + m * p ^ 2 * t ^ 5 * hQ

namespace CharTwoValuedField
variable {κ : Type} [Field κ] {G : CharTwoValuedField κ} {t s : κ} (ht : t ∉ G.C) (hsSq3 : s ^ 2 = t)
include ht hsSq3
theorem constant_and_factor_eq_zero {c x : κ} {k : ℕ} (hc : c ∈ G.C) (hx : G.H t k x) (e : c = s * x) : c = 0 ∧ x = 0 := by
  obtain ⟨h1, h2⟩ := zero' ht (pow_mem hc 2) (hx.pow 2) (by rw [e, mul_pow, hsSq3])
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
theorem coeffs_zero_of_cubic_quartic_relation {a b c : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C)
    (e : a * (t * (1 + t) ^ 2) + b * t ^ 4 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 3) (x := a * (1 + t) ^ 2 + b * t ^ 3) ht hc (by hh) (by c2 G.two, e)
  obtain ⟨h3, h4⟩ := zero' (k := 2) (x := a * t + b * t ^ 2) ht ha (by hh) (by c2 G.two, h2)
  rw [h3, zero_mul, zero_add] at h4
  exact ⟨h3, (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (t_ne_zero ht)), h1⟩
theorem square_form_of_coupled_relations {i j x g y y' u u' : κ} (hi : i ∈ G.C) (hj : j ∈ G.C) (hx : x ∈ G.C) (hs : G.H t 1 s) (hg : G.H t 2 g)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e1 : i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * g ^ 2 * t = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') :
    ∃ c ∈ G.C, x = 0 ∧ g ^ 2 = i * (t * (1 + t) ^ 2) + c * t ^ 4 + (c + j) ∧ u = (i + c * t) ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, hgEq⟩ := exists_square_decomposition_of_fourth_pow ht hg hu hu' e2
  rw [hgEq] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * (1 + t) ^ 2 + j * t + a + t * b + t ^ 4 * a + t ^ 3 * y := ⟨_, rfl⟩
  have hZH6 : G.H t 6 z := by rw [hz]; hh
  have h1 := (cancel_mul_bound (G := G) (t := t) (k := 7) (j := 0) (x := x * s * (1 + t) ^ 3 + t * z) (y := y' + t * b) (hAdjoinTop5 3)
    (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz)).toC
  have h2 := (constant_and_factor_eq_zero (k := 7) (x := x * (1 + t) ^ 3 + s * z) ht hsSq3 h1 (by hh) (by linear_combination -z * hsSq3)).2
  obtain ⟨rfl, -⟩ := constant_and_factor_eq_zero (k := 6) (x := z + x * s * (1 + t + t ^ 2)) ht hsSq3 hx (by hh)
    (by c2 two, h2 + x * (1 + t + t ^ 2) * hsSq3)
  obtain ⟨c, hc, hcRatio, hcSpec⟩ := coefficient_bounds2 ht ha hb hi hj hi (eq_zero_of_fourth_pow_mul_eq (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨c, hc, rfl, by rw [hgEq, hcRatio, hcSpec]; c2 two, two, by rw [hcRatio]⟩
omit ht hsSq3 in
theorem valuation_t_sq_eq_one (d : G.D) (h : G.v d (1 + t) < 1) : G.v d (t ^ 2) = 1 := by
  rw [map_pow, show t = 1 + (1 + t) by c2 G.two, G.two, Valuation.map_one_add_of_lt _ h, one_pow]
end CharTwoValuedField

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => tInUnitBall K t
theorem exists_ring_hom_with_bounded_kernel (c : nuUnitBall K t) : ∃ (B : Type) (_ : CommRing B) (φ : nuUnitBall K t →+* B), φ c = 0 ∧ ∀ g, φ g = 0 → unitBallNu g ≤ unitBallNu c :=
  ⟨nuUnitBall K t ⧸ Ideal.span {c}, inferInstance, Ideal.Quotient.mk _,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c), fun g h => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact size_mul_le_left _ _⟩
theorem lt_of_sq_lt {f g : nuUnitBall K t} (h : unitBallNu (f ^ 2) < unitBallNu (g ^ 2)) : unitBallNu f < unitBallNu g := by
  rw [size_pow, size_pow] at h; exact lt_of_pow_lt_pow_left₀ 2 (val_nonneg2 _) h
theorem size_le_of_pow_le {f g : nuUnitBall K t} {n : ℕ} (hn : n ≠ 0) (h : unitBallNu (f ^ n) ≤ unitBallNu (g ^ n)) : unitBallNu f ≤ unitBallNu g := by
  rw [size_pow, size_pow] at h; exact le_of_pow_le_pow_left₀ hn (val_nonneg2 _) h
theorem size_mul_lt_sq_of_lt_of_le {f g c : nuUnitBall K t} (a : unitBallNu f < unitBallNu c) (b : unitBallNu g ≤ unitBallNu c) : unitBallNu (f * g) < unitBallNu (c ^ 2) := by
  rw [size_pow, pow_two]
  exact (size_mul3 f g).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a b (val_nonneg2 _) ((val_nonneg2 _).trans_lt a))
theorem IsConstant.up {c f g : nuUnitBall K t} (h : IsConstant c) (h0 : c ≠ 0) (a : unitBallNu f < unitBallNu g) : unitBallNu (c * f) < unitBallNu (c * g) := by
  rw [h.size_mul3, h.size_mul3]; exact mul_lt_mul_of_pos_left a (size_pos_of_ne_zero h0)
theorem CurveData.exists_constant_sq_eq_one_add_mul [IsAlgClosed K] (C : CurveData K t) {φ : nuUnitBall K t} (h : IsConstant φ) : ∃ b, IsConstant b ∧ b ^ 2 = 1 + φ * b := by
  obtain ⟨y, hyCancel, hy, h1⟩ : ∃ y, IsConstant y ∧ y ^ 2 = φ ^ 2 + 4 ∧ unitBallNu (φ + y) ≤ unitBallNu (2 : nuUnitBall K t) := by
    obtain ⟨y, hyCancel, hy⟩ := (show IsConstant (φ ^ 2 + 4) by cn).root4 two_pos
    by_contra b
    have hTwoLtPos : unitBallNu (2 : nuUnitBall K t) < unitBallNu (φ + y) := lt_of_not_ge fun z => b ⟨y, hyCancel, hy, z⟩
    have hTwoLtNeg : unitBallNu (2 : nuUnitBall K t) < unitBallNu (φ + -y) := lt_of_not_ge fun z => b ⟨-y, hyCancel.neg_mem2, by rw [neg_sq, hy], z⟩
    have := mul_lt_mul'' hTwoLtPos hTwoLtNeg (val_nonneg2 _) (val_nonneg2 _)
    rw [← (IsConstant.ofNat_mem2 2).size_mul3, ← (h.add hyCancel).size_mul3, ← val_neg4,
      show (φ + y) * (φ + -y) = -(2 * 2) by linear_combination -hy] at this
    exact this.false
  obtain ⟨b, hb, hbEq, -⟩ := (IsConstant.ofNat_mem2 2).exists_factor_of_le h1
  exact ⟨b, hbEq (h.add hyCancel), mul_left_cancel₀ (pow_ne_zero 2 C.two_ne_zero2) (by
    linear_combination hy - (y - φ + 2 * b) * hb)⟩

end ArithmeticCore.GaussNorm
