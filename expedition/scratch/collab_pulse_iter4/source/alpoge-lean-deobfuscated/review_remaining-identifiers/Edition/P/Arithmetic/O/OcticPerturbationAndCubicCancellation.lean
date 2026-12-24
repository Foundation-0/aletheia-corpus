/- Reading edition
Expands an eighth-power perturbation and uses coupled quadratic equations and bounded
splittings in characteristic two to force a cubic correction coefficient to vanish.
-/

import P.Arithmetic.G.GradedEighthPowerConstant
import P.Arithmetic.C.CharacteristicTwoCoefficientExtraction

noncomputable section
namespace ArithmeticCore.GaussNorm
open ArithmeticCore.ValuationComplexes

theorem octic_shift_sub_self_expansion {B : Type} [CommRing B] (m s t : B) (h : 2 = m ^ 4 * 1 ^ 8) :
    ∃ W, (t + m * s) ^ 8 - t ^ 8 = m ^ 8 * ((s ^ 2 + s * t) ^ 4 + m ^ 2 * s ^ 2 * t ^ 6 + m ^ 4 * W) :=
  ⟨m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 17 * s ^ 4 * t ^ 4 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
    7 * m ^ 2 * s ^ 6 * t ^ 2 + m ^ 7 * s ^ 7 * t - (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3), by
    linear_combination ((m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
      m ^ 7 * s ^ 7 * t) * (4 + 2 * m ^ 4 + m ^ 8) + (m ^ 2 * s ^ 2 * t ^ 6 + 17 * m ^ 4 * s ^ 4 * t ^ 4 +
      7 * m ^ 6 * s ^ 6 * t ^ 2) * (2 + m ^ 4) + m ^ 4 * s ^ 4 * t ^ 4 -
      m ^ 8 * (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3)) * h⟩
theorem char_two_fourth_power_mul_expansion {B : Type} [CommRing B] (two : (2 : B) = 0) {m s r t k l y G i h n N : B}
    (h1 : s ^ 2 + s = k * t ^ 2 + l + y * G) (h2 : (r ^ 2 + r * t) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * t ^ 3) = m ^ 2 * n)
    (h3 : k ^ 2 + l ^ 2 = y ^ 2 * i) (h4 : m = y ^ 2 * h) (hN : N = (t + m * r) * (1 + m * s)) (g1 : y ^ 2 * m = 0)
    (g2 : m ^ 2 = 0) : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 * N =
      y ^ 2 * (i * t ^ 5 + (1 + t) ^ 4 * G ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5)) +
      t ^ 7 * (r ^ 2 + k ^ 2 * t * N + m * (r ^ 2 * s + r * t)) + (s ^ 2 * t + l ^ 2 * N + m * s ^ 2 * r) := by
  have a1 : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 = s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) +
      k ^ 2 * t ^ 8 + l ^ 2 + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) := by
    c2 two, (1 + t) ^ 4 * (s ^ 2 + s + k * t ^ 2 + l + y * G) * h1 + t ^ 4 * h2 + t ^ 4 * h3 +
      (t ^ 4 * n + m ^ 2 * ((r + s) * s) ^ 4) * g2
  have a2 : N = t + m * (s * t + r) := by linear_combination hN + r * s * g2
  rw [a1]
  linear_combination (s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2)) * a2 +
    (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) * h4 + (s * t + r) * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) * g1 +
    (s * t + r) * t ^ 4 * (s + r * t ^ 3) * g2
theorem CharTwoValuedField.cubic_coeff_zero_and_sq_split {κ : Type} [Field κ] {G : CharTwoValuedField κ} {t s r k i h g y y' u u' : κ} (ht : t ∉ G.C) (hk : k ∈ G.C)
    (hkNeZero6 : k ≠ 0) (hi : i ∈ G.C) (hh' : h ∈ G.C) (hs : G.H t 1 s) (hr : G.H t 1 r) (hg : G.H t 2 g) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u') (hsSq3 : s ^ 2 + s = k * (1 + t) ^ 2)
    (hQuadraticRelation : r ^ 2 + r * t = k * (1 + t) ^ 2)
    (e1 : i * t ^ 5 + (1 + t) ^ 4 * g ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') : ∃ c ∈ G.C, h = 0 ∧ g ^ 2 = c * t ^ 4 + (c + i) ∧ u = c ^ 2 * t ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, hValFactor⟩ := CharTwoValuedField.exists_square_decomposition_of_fourth_pow ht hg hu hu' e2
  rw [hValFactor] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * t + a + t * b + t ^ 4 * a + t ^ 3 * y + h * (s * t + r ^ 3 * t ^ 2) := ⟨_, rfl⟩
  have zRenaming : G.H t 6 z := by rw [hz]; hh
  have h1 := (CharTwoValuedField.cancel_mul_bound (G := G) (t := t) (k := 7) (j := 0) (x := h * k * s + t * z)
    (y := y' + t * b + h * (s * t + k * t + k * t ^ 3 + k * s * t)) (CharTwoValuedField.hAdjoinTop5 3) (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz + h * t * (s + 1) * hsSq3)).toC
  obtain ⟨c, hc⟩ : ∃ c, c = h * k * s + t * z := ⟨_, rfl⟩
  rw [← hc] at h1
  have h2 := (CharTwoValuedField.cancel_mul_bound (G := G) (t := t) (j := 0) (y := c + h * k * s) (CharTwoValuedField.hAdjoinTop5 1) zRenaming (by hh) (by c2 two, hc)).toC
  have hw := mul_mem hh' hk
  obtain ⟨-, hLeOne18, hOneLeNorm4⟩ := CharTwoValuedField.quadratic_coeffs_eq_zero ht (add_mem (add_mem (pow_mem h1 2) (mul_mem hw h1)) (mul_mem (pow_mem hw 2) hk))
    (mul_mem hw h2) (add_mem (pow_mem h2 2) (mul_mem (pow_mem hw 2) hk))
    (by c2 two, (h * k) ^ 2 * hsSq3 + (c + h * k * s + t * z + h * k) * hc)
  obtain rfl : h = 0 := by
    have : h ^ 4 * k ^ 5 = 0 := by linear_combination (h * k) ^ 2 * hOneLeNorm4 - h * k * z * hLeOne18
    exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 5 hkNeZero6))
  obtain ⟨d, hd, hScalarEq4, hScalarRatioEq⟩ := CharTwoValuedField.coefficient_bounds2 ht ha hb hh' hi hh' (CharTwoValuedField.eq_zero_of_fourth_pow_mul_eq (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨d, hd, rfl, by rw [hValFactor, hScalarEq4, hScalarRatioEq]; ring, by rw [hScalarEq4]; ring⟩

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => tInUnitBall K t
theorem NormalForm2.val_sq_add_mul_lt_one {C : CurveData K t} {m s r : nuUnitBall K t} (N : NormalForm2 C m 1 s (r - s)) (hRBound26 : HasLevel 1 r) : unitBallNu (r ^ 2 + r * T) < 1 := by
  by_contra one_le_base_indicator_sub_const
  have hGa := N.ga; have cm := N.hNormSpec4; have := C.xRenaming; have := C.zRenaming; have := C.gp; have := C.hzPrime4; have := C.hPsi2_2
  have m0 := N.hMuPos2
  have hx : C.x = T + m * r := by linear_combination N.hx
  have hm : unitBallNu m < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by
    rw [← size_pow, show m ^ 4 = 2 by linear_combination -N.two, C.nu_two2]; norm_num)
  have hRhoX : ∀ (R : ReductionSystem K t) v, R.ρ v C.x = R.T v := fun R v => by rw [hx, map_add, map_mul, R.z hm, zero_mul, add_zero]
  have hRhoZ : ∀ (R : ReductionSystem K t) v, R.ρ v C.z = 1 := fun R v => by
    rw [N.hz, map_add, map_mul, R.z hm, zero_mul, add_zero, map_one]
  have hRhoP : ∀ (R : ReductionSystem K t) v, R.ρ v C.p = R.T v := fun R v => by
    have := R.z C.speed v
    rwa [map_sub, map_mul, hRhoX, hRhoZ, mul_one, sub_eq_zero] at this
  obtain ⟨W, hW⟩ := octic_shift_sub_self_expansion m s 1 N.two
  obtain ⟨W', hW'⟩ := octic_shift_sub_self_expansion m r T N.two
  rw [← N.hz, one_pow, one_pow, mul_one, mul_one] at hW
  rw [← hx] at hW'
  obtain ⟨n, hn, -⟩ := (cm.pow 2).exists_factor_of_le (g := (r ^ 2 + r * T) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * T ^ 3))
    (size_le_of_pow_le two_ne_zero (by
      obtain ⟨B, _, ψ, g1, hψ⟩ := exists_ring_hom_with_bounded_kernel ((m ^ 2) ^ 2)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ (mul_left_cancel₀ (pow_ne_zero 8 m0) (hW.symm.trans
        ((show C.z ^ 8 - 1 = C.x ^ 8 - T ^ 8 by linear_combination -C.eq).trans hW')))
      refine hψ _ ?_
      generalize r ^ 2 + r * T = x at *
      generalize s ^ 2 + s = y at *
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, a1 + (ψ W + ψ W') * g1))
  have hRhoRel : ∀ (R : ReductionSystem K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v r ^ 2 + R.ρ v r * R.T v := fun R v => by
    have := congrArg (R.ρ v) hn
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z hm] at this
    exact (R.G v).eq_of_sq_eq (by linear_combination -this)
  have hRenaming : HasLevel 3 (0 : nuUnitBall K t) := (HasLevel.of_constant IsConstant.zero18).mono (by decide)
  obtain ⟨k, hKCancel, hk⟩ : ∃ k, IsConstant k ∧ unitBallNu (s ^ 2 + s - k ^ 2 * (1 + T) ^ 2) < 1 := by
    obtain ⟨u, u', hu7, huPrime3, e2⟩ := C.exists_cubic_residues_of_product_approx (s := (s ^ 2 + s) ^ 4 * C.p) (cm.pow 8) hRenaming hRenaming
      ((congrArg unitBallNu (by rw [hW]; ring)).trans_lt ((cm.pow 8).val_mul_lt_of_lt_one (pow_ne_zero 8 m0)
        ((size_mul_le_left m (m * (s ^ 2 + m ^ 2 * W) * C.p)).trans_lt hm)))
    obtain ⟨R, ⟨o, hGrowthT3, hs, hr, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.exists_reduction_of_quartic_approx [(1, s), (1, r), (3, u), (3, u')]
      (s := (s * (1 + T) + 1 * (r - s) * (T + m * s)) ^ 4 * C.p) ⟨hGa, hRBound26, hu7, huPrime3⟩ IsConstant.one2
      (by rw [size_one4, one_pow, one_mul, pow_two]; exact (size_mul_le_left _ _).trans_lt hm) hRenaming hRenaming (by simp [val_zero12, size_one4])
    replace hs : R.Good 1 fun v => R.ρ v s := hs
    replace hu : R.Good 3 fun v => R.ρ v u := hu
    have hGrowthTFun : R.Good 1 fun v => R.T v := hGrowthT3
    choose c hc hValFactor hScalarEq4 using fun v => CharTwoValuedField.exists_const_of_eighth_power_relations (s := R.ρ v s) (s' := R.ρ v r) (u := R.ρ v u) (u' := R.ρ v u') (R.rootAvoids v)
      (hs.1 v) (hr.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (hRhoRel R v) (by
        have := e1 v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rw [R.z hm, hRhoP] at this
        linear_combination this) (by
        have := e2 R v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rwa [hRhoP] at this)
    obtain ⟨d, cd, hd⟩ := ReductionSystem.exists_const_of_shifted_square_growth (j := 3) (k := 8) (y := fun v => R.T v ^ 2) o hGrowthT3 hc 1 1 (by prove_complexity_bound o)
      (fun v d b => CharTwoValuedField.valuation_t_sq_eq_one d b) (hu.congr fun v => (hValFactor v).symm) (ReductionSystem.Good.congr (by prove_complexity_bound o) fun v => (hScalarEq4 v).symm)
    obtain ⟨k, hKCancel, rfl⟩ := cd.root4 four_pos
    refine ⟨k, hKCancel, (R.ker _).2 fun v => ?_⟩
    have := hScalarEq4 v
    rw [hd v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 (ReductionSystem.pow_two_pow_injective (R.G v) 2 _ _ (by linear_combination this))
  have hsSq3 : ∀ (R : ReductionSystem K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v (k ^ 2) * (1 + R.T v) ^ 2 := fun R v => by
    have := R.z hk v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.1 this
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have hk' : unitBallNu (r ^ 2 + r * T - k ^ 2 * (1 + T) ^ 2) < 1 := (R₀.ker _).2 fun v => by
    have := hsSq3 R₀ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    linear_combination this - hRhoRel R₀ v
  have hOOne : unitBallNu k = 1 := le_antisymm (size_le_one _) (le_of_not_gt fun b => one_le_base_indicator_sub_const ((congrArg unitBallNu (by ring)).trans_lt
    (size_add_lt hk' ((size_mul_le_left k (k * (1 + T) ^ 2)).trans_lt b))))
  obtain ⟨j, hJCancel, hj⟩ : ∃ j, IsConstant j ∧ unitBallNu (C.p - j * C.x * C.z) ≤ unitBallNu (m ^ 2) := by
    have hOMul : unitBallNu (m * k) = unitBallNu m := by rw [cm.size_mul3, hOOne, mul_one]
    have hLeOne18 := (C.max_nu_le_nu_seventh_pow_mul_add (y := -(C.z * (T * C.x' - C.x * C.t'))) (y' := C.x * C.z') (by gg) (by gg)).trans
      ((congrArg unitBallNu (by rw [← C.octicDifference, hW]; ring)).trans_le
        (size_mul_le_left (m * m ^ 2) (m ^ 5 * ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p)))
    rw [val_neg4, C.nu_mul_eq_of_residues_ne_zero fun R v => by rw [hRhoZ]; exact one_ne_zero,
      C.nu_mul_eq_of_residues_ne_zero fun R v => by rw [hRhoX]; exact CharTwoValuedField.t_ne_zero (R.rootAvoids v), max_le_iff] at hLeOne18
    have hOneLeNorm4 : ∀ {x y : nuUnitBall K t}, x = m ^ 2 * y → unitBallNu y < 1 → unitBallNu x < unitBallNu (m * k) ^ 2 := fun e h => by
      rw [hOMul, ← size_pow, e]; exact (cm.pow 2).val_mul_lt_of_lt_one (pow_ne_zero 2 m0) h
    obtain ⟨j, hJCancel, hj⟩ := C.exists_p_approximation (cm.mul hKCancel) cm IsConstant.zero18 IsConstant.zero18 (ne_zero_of_size_pos ((size_pos_of_ne_zero m0).trans_eq hOMul.symm)) hOMul.ge (val_nonneg2 _)
      (hOneLeNorm4 (by rw [N.hz]; ring) hk) (hOneLeNorm4 (by rw [hx]; ring) hk') (by simpa using hLeOne18.1) (by simpa using hLeOne18.2)
    rw [hOMul, cm.size_mul3, mul_div_cancel_left₀ _ (size_pos_of_ne_zero m0).ne', add_zero, sub_zero] at hj
    exact ⟨j, hJCancel, hj⟩
  have sep : ∀ (n : ℕ) (R : ReductionSystem K t) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨hLeOne18, hOneLeNorm4⟩ := CharTwoValuedField.zero' (R.rootAvoids w) hy ((CharTwoValuedField.H.constant_mem hx).mul (CharTwoValuedField.H.encoding_of_combined_input.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 hOneLeNorm4).resolve_right (pow_ne_zero n (CharTwoValuedField.t_ne_zero (R.rootAvoids w))), hLeOne18⟩
  obtain ⟨coeffA, coeffB, c1, hCoeffEq, -, -, ho⟩ := C.exists_pair_reduction_coeffs (k := 2) (f := T ^ 2) (f' := 1) (g := s ^ 2 + s) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, map_one, mul_one] at e)) (by gg)
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + s - (coeffA * T ^ 2 + coeffB * 1) = g := ⟨_, rfl⟩
  have hGRenamed : HasLevel 2 g := by rw [← hg]; gg
  obtain ⟨L1, -, e1⟩ := exists_constant_max_size (g ^ 2) (coeffA ^ 2 + coeffB ^ 2)
  obtain ⟨L, hLSpec, eL⟩ := exists_constant_max_size L1 m
  rw [e1] at eL
  obtain ⟨y, hyPos2, rfl⟩ := hLSpec.root4 two_pos
  have hRightLeL := (le_max_right _ _).trans eL.ge
  have p0 := (size_pos_of_ne_zero m0).trans_le hRightLeL
  have hmBound := ne_zero_of_size_pos p0
  have m1 : unitBallNu (m ^ 2) < unitBallNu (y ^ 2) := ((congrArg unitBallNu (pow_two m)).trans_lt (cm.val_mul_lt_of_lt_one m0 hm)).trans_le hRightLeL
  obtain ⟨G, rfl, -, hGSpec⟩ := hyPos2.exists_factor_of_le (size_le_of_pow_le two_ne_zero (((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge))
  replace hGRenamed := hGSpec 2 hGRenamed
  obtain ⟨i, hi, ci, -⟩ := hLSpec.exists_factor_of_le (((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge)
  obtain ⟨h, hh', ch, -⟩ := hLSpec.exists_factor_of_le hRightLeL
  replace ci := ci (by cn)
  replace ch := ch cm
  have hg' : s ^ 2 + s = coeffA * T ^ 2 + coeffB + y * G := by linear_combination hg
  obtain ⟨u, u', hu7, huPrime3, e2⟩ := C.exists_cubic_residues_of_product_approx (π := m ^ 8 * (y ^ 2) ^ 2) (s := G ^ 4 * C.p) (y := m ^ 8 * (coeffA ^ 4 * T * C.p))
    (y' := m ^ 8 * (coeffB ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by cn) (by gg) (by gg)
    ((congrArg unitBallNu (by rw [hW]; ring)).trans_lt (N.up 8 (f := ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p -
      (y ^ 2) ^ 2 * (G ^ 4 * C.p) - T ^ 7 * (coeffA ^ 4 * T * C.p) - (coeffB ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by
      obtain ⟨B, _, ψ, hψ⟩ := exists_quotient_ker_lt (K := K) (t := t) (size_pos_of_ne_zero (pow_ne_zero 2 hmBound))
      have g1 := (hψ _).2 (size_mul_lt_sq_of_lt_of_le m1 m1.le)
      have g2 := (hψ _).2 (size_mul_lt_sq_of_lt_of_le ((cm.val_mul_lt_of_lt_one (g := C.p - T) m0 ((R₀.ker _).2 fun v => by
        rw [map_sub, hRhoP, sub_self])).trans_le hRightLeL) hRightLeL)
      have a0 := congrArg ψ N.two
      rw [← hψ, hg']
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, ψ W * ψ C.p * g1 + ψ s ^ 2 * g2)))
  obtain ⟨R, ⟨o, hGrowthT3, hs, hr, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.exists_reduction_of_quartic_approx [(1, s), (1, r), (2, G), (3, u), (3, u')]
    (s := j * (i * T ^ 5 + (1 + T) ^ 4 * G ^ 2 * T + h * (s ^ 3 * T + r ^ 3 * T ^ 6 + s * T ^ 5)))
    (y₀ := j * (r ^ 2 + coeffA ^ 2 * T * (C.x * C.z) + m * (r ^ 2 * s + r * T)))
    (y₁ := j * (s ^ 2 * T + coeffB ^ 2 * (C.x * C.z) + m * s ^ 2 * r)) ⟨hGa, hRBound26, hGRenamed, hu7, huPrime3⟩ hLSpec
    (by rwa [one_pow, one_mul]) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := exists_quotient_ker_lt (K := K) (t := t) p0
      have g1 := (hψ _).2 (hLSpec.val_mul_lt_of_lt_one hmBound hm)
      have g2 := (hψ _).2 m1
      have hPsiApplied := (hψ _).2 (hj.trans_lt m1)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ hg'
      have a2 := congrArg ψ hn
      have a3 := congrArg ψ hi
      have hMulLeftLe := congrArg ψ hh'
      have hPsiMulEq := congrArg ψ (congrArg₂ (· * ·) hx N.hz)
      rw [← hψ]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 hPsiApplied a0 a1 a2 a3 hMulLeftLe hPsiMulEq ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ m ^ 2 * g2
      have := char_two_fourth_power_mul_expansion two a1 a2 a3 hMulLeftLe hPsiMulEq g1 g2
      generalize (ψ s * (1 + ψ T) + 1 * (ψ r - ψ s) * (ψ T + ψ m * ψ s)) ^ 4 = q at this ⊢
      linear_combination ψ j * this + q * hPsiApplied)
  replace hG : R.Good 2 fun v => R.ρ v G := hG
  replace hu : R.Good 3 fun v => R.ρ v u := hu
  have hGrowthTFun : R.Good 1 fun v => R.T v := hGrowthT3
  choose d hd hValFactor hScalarEq4 hScalarRatioEq using fun v => CharTwoValuedField.cubic_coeff_zero_and_sq_split (s := R.ρ v s) (r := R.ρ v r) (g := R.ρ v G) (u := R.ρ v u)
    (u' := R.ρ v u') (R.rootAvoids v) (ReductionSystem.constant_mem (hKCancel.pow 2) v) (R.nz (hKCancel.pow 2) (by rw [size_pow, hOOne, one_pow]) v) (ReductionSystem.constant_mem ci v)
    (ReductionSystem.constant_mem ch v) (hs.1 v) (hr.1 v) (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (hsSq3 R v)
    ((hRhoRel R v).symm.trans (hsSq3 R v)) (by
      have a1 := R.z ((hj.trans_lt m1).trans_le (size_le_one _)) v
      have a2 := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [hRhoP, hRhoX, hRhoZ] at a1
      rwa [mul_right_cancel₀ (CharTwoValuedField.t_ne_zero (R.rootAvoids v)) (show R.ρ v j * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, hRhoP] at this)
  obtain ⟨d', cd, hd'⟩ := ReductionSystem.exists_const_of_shifted_square_growth (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o hGrowthT3 hd 1 0 (by prove_complexity_bound o)
    (fun v d b => CharTwoValuedField.valuation_t_sq_eq_one d b) (hu.congr fun v => (hScalarRatioEq v).symm)
    (ReductionSystem.Good.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i) (by prove_complexity_bound o) fun v => by c2 (R.G v).two, hScalarEq4 v)
  obtain ⟨d1, hd1Pos, f1⟩ := cd.root4 two_pos
  obtain ⟨d2, hd2Pos, f2⟩ := (cd.add ci).root4 two_pos
  have hOrthBound := ho y G d1 d2 hyPos2 (left_ne_zero_of_mul (pow_two y ▸ hmBound)) hg hd1Pos hd2Pos ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have hMulLeftLe := hScalarEq4 v
    rw [hd' v] at hMulLeftLe
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 hMulLeftLe ⊢
    exact sub_eq_zero.2 ((R.G v).eq_of_sq_eq (by c2 (R.G v).two, hMulLeftLe + R.T v ^ 4 * a1 + a2)))
  have hMulLeftLe := hScalarEq4 R.root
  rw [R.z hOrthBound, zero_pow two_ne_zero] at hMulLeftLe
  obtain ⟨sepWitness, hSepWitness⟩ := sep 3 R _ _ (hd _) _ (add_mem (hd _) (ReductionSystem.constant_mem ci _)) hMulLeftLe.symm
  rw [sepWitness, zero_add] at hSepWitness
  refine (max_lt (max_lt ?_ ?_) ?_).ne eL.symm
  · rw [mul_pow]; exact hLSpec.val_mul_lt_of_lt_one hmBound ((congrArg unitBallNu (pow_two G)).trans_lt ((size_mul_le_left _ _).trans_lt hOrthBound))
  · rw [hi]; exact hLSpec.val_mul_lt_of_lt_one hmBound (R.size_lt_one _ ci _ hSepWitness)
  · exact (congrArg unitBallNu hh').trans_lt (hLSpec.val_mul_lt_of_lt_one hmBound (R.size_lt_one _ ch _ (hValFactor R.root)))

end ArithmeticCore.GaussNorm
