/- Reading edition
Verifies a characteristic two polynomial identity from nilpotent relations, shows a max
case analysis forces e = f, and extracts coefficient estimates for a value context.
-/

import P.Arithmetic.Q.QuadraticResidualCoefficientReduction

noncomputable section
namespace ArithmeticCore.GaussNorm
open ArithmeticCore.ValuationComplexes

theorem char_two_quadratic_identity {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p k l w b c G i h n Q u a d : B}
    (hs : s ^ 2 + t + p ^ 2 * s - (p ^ 2 * (1 + p ^ 2 * h) * Q + k * t ^ 2 + l * 1) = (p ^ 2) ^ 2 * G)
    (hr : r ^ 2 = Q + (p ^ 2) ^ 2 * n) (hu : (1 + p ^ 2 * h) ^ 2 + u = (p ^ 2) ^ 2 * i)
    (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r) (hMulLe33 : (p ^ 2) ^ 8 = 0) :
    (t + (p ^ 2) ^ 2 * u * (a + p ^ 2 * d)) ^ 2 + (1 + ((p ^ 2) ^ 2 * u) ^ 2 * (1 + (p ^ 2) ^ 2 * (k + b ^ 2))) * t ^ 2 -
      ((p ^ 2) ^ 2 * u) ^ 2 * ((1 + p ^ 2 * w) ^ 2 + (p ^ 2) ^ 2 * (l + c ^ 2 + (1 + p ^ 2 * w))) *
        (1 + (p ^ 2) ^ 2 * u * a) = 0 := by
  have hDSq : d ^ 2 = b ^ 2 * t ^ 2 + c ^ 2 + p ^ 2 * r ^ 2 := by c2 two, (d + b * t + c + p * r) * hd
  generalize p ^ 2 = f at *
  c2 two, f ^ 4 * u ^ 2 * ((a + 1 + t + f * (s + w) + f ^ 2) * ha + f ^ 2 * hDSq + f ^ 2 * hs + f ^ 3 * hr + f ^ 2 * a * hu) +
    u ^ 2 * (G + Q * h + a * c ^ 2 * u + a * f * u * w + a * h ^ 2 + a * i + a * l * u + a * u * w ^ 2 + a * u + f * n) * hMulLe33
theorem eq_of_max_case_bound {e f x : ℝ} (e0 : 0 < e) (e1 : e < 1) (hfNonneg4 : 0 < f) (f1 : f < 1)
    (h : x ≤ max ((e ^ 2) ^ 2) (f ^ 2 * e ^ 2)) (h1 : e ^ 3 < e ^ 2 * f → x = e ^ 2 * f)
    (h2 : e ^ 2 * f < e ^ 3 → x = e ^ 3) : e = f := by
  have p : 0 < e ^ 2 := by positivity
  have a : ∀ {u v : ℝ}, u < v → e ^ 2 * u < e ^ 2 * v := fun z => mul_lt_mul_of_pos_left z p
  rcases lt_trichotomy e f with b | b | b
  · rw [h1 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < f by nlinarith)])
      (by linarith [a (show f ^ 2 < f by nlinarith)]))).elim
  · exact b
  · rw [h2 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < e by nlinarith)])
      (by linarith [a (show f ^ 2 < e by nlinarith)]))).elim

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => tInUnitBall K t
theorem SecondOrderData.fin {C : CurveData K t} {μ π a δ s w b c r n Q : nuUnitBall K t} (N : SecondOrderData C μ π a δ s w b c r n Q)
    (sp : ∀ k k' m, IsConstant k → IsConstant k' → IsConstant m → m ≠ 0 → unitBallNu (T * C.x' - C.x * C.t' - k * C.x * T) ≤ unitBallNu (μ * m) →
      unitBallNu (C.z' - k' * C.z) ≤ unitBallNu (μ * m) → ∃ j, IsConstant j ∧ unitBallNu (C.p - j * C.x * C.z) ≤ unitBallNu m) :
    unitBallNu ((π ^ 2) ^ 16) = 1 / 2 ∧ unitBallNu (μ ^ 8 - 2) < 1 / 2 ∧
    (∃ k k', IsConstant k ∧ IsConstant k' ∧ unitBallNu (C.z ^ 8 - k * T ^ 8 - k') ≤ unitBallNu ((π ^ 2) ^ 28)) ∧
    (∃ j, IsConstant j ∧ unitBallNu (C.p - j * C.x * C.z) ≤ unitBallNu ((π ^ 2) ^ 24)) ∧ ∃ k k', IsConstant k ∧ IsConstant k' ∧ unitBallNu (k - 1) < 1 ∧
      unitBallNu (k' ^ 4 - 2) < 1 / 2 ∧ unitBallNu (C.x ^ 2 + k * T ^ 2 - k' * C.z) ≤ unitBallNu ((π ^ 2) ^ 8) := by
  have := N.hPiCancels; have := N.hWCancels; have := N.cc; have := N.hBCancels
  have hNormSpec4 := N.hNormSpec4
  have smulCancels := N.smulCancels
  have hMuPos2 := N.toNormalForm2.hMuPos2
  have phi_ne_zero := N.toNormalForm2.phi_ne_zero
  have hφ : unitBallNu (π ^ 2) < 1 := (congrArg unitBallNu (pow_two π)).trans_lt ((size_mul_le_left _ _).trans_lt N.hπ)
  obtain ⟨hMuProp, h0⟩ := one_add_eighth_scaled_expansion μ _ a N.two
  rw [← N.hz] at h0
  obtain ⟨j, hjAdmissible, hj⟩ : ∃ j, IsConstant j ∧ unitBallNu (C.p - j * C.x * C.z) ≤ unitBallNu (μ ^ 7) := by
    obtain ⟨hLeOne18, hOneLeNorm4⟩ := N.both (m := μ * μ ^ 7) IsConstant.zero18 IsConstant.zero18 IsConstant.zero18 (by
      rw [h0, zero_mul, zero_mul, sub_zero, mul_assoc, ← pow_succ']; exact size_mul_le_left _ _)
    exact sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 7 hMuPos2) hLeOne18 hOneLeNorm4
  obtain ⟨e, k, l, g, L, ce, ck, cl, hg, hL, hLeOne18, hOneLeNorm4, hRel⟩ :=
    N.exists_quadratic_approx_with_error_bounds hjAdmissible (hj.trans ((congrArg unitBallNu (by ring)).trans_le (size_mul_le_left (μ ^ 2) (μ ^ 5))))
  have ne : unitBallNu e ^ 2 = unitBallNu μ := by
    rw [← size_pow, ← val_neg4 μ]
    refine val_eq_of_sub_lt ?_
    rw [sub_neg_eq_add, val_neg4]
    refine (hOneLeNorm4.trans hL).trans_lt (max_lt ((congrArg unitBallNu (pow_two μ)).trans_lt (hNormSpec4.val_mul_lt_of_lt_one hMuPos2 N.hμ)) ?_)
    exact (congrArg unitBallNu (by ring)).trans_lt (hNormSpec4.val_mul_lt_of_lt_one hMuPos2 ((size_mul_le_left _ (π ^ 2)).trans_lt hφ))
  have hNormE : unitBallNu e = unitBallNu (π ^ 2) := by
    have a1 : unitBallNu (μ * π ^ 2) = unitBallNu e ^ 2 * unitBallNu (π ^ 2) := by rw [hNormSpec4.size_mul3, ne]
    refine eq_of_max_case_bound (x := unitBallNu (μ * π ^ 2 + e ^ 3)) (size_pos_of_ne_zero fun z => (size_pos_of_ne_zero hMuPos2).ne' (by rw [← ne, z, val_zero12]; norm_num))
      (lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [ne, one_pow]; exact N.hμ)) (size_pos_of_ne_zero phi_ne_zero) hφ ?_ (fun z => ?_) fun z => ?_
    · rw [ne, ← size_pow, ← size_pow, ← (smulCancels.pow 2).size_mul3]; exact hRel.trans hL
    · rw [← a1] at z ⊢
      exact val_eq_of_sub_lt (by rwa [add_sub_cancel_left, size_pow])
    · rw [← a1, ← size_pow] at z
      rw [← size_pow]; exact val_eq_of_sub_lt (by rwa [add_sub_cancel_right])
  have nm : unitBallNu μ = unitBallNu ((π ^ 2) ^ 2) := by rw [← ne, hNormE, size_pow (π ^ 2)]
  have hMaxLe : max (unitBallNu (μ ^ 2)) (unitBallNu ((π ^ 2) ^ 2 * μ)) ≤ unitBallNu (((π ^ 2) ^ 2) ^ 2) := by
    rw [(smulCancels.pow 2).size_mul3, size_pow μ, size_pow ((π ^ 2) ^ 2), nm, ← pow_two, max_self]
  replace hL := hL.trans hMaxLe
  obtain ⟨η, rfl, hEta, -⟩ := smulCancels.exists_factor_of_le hNormE.le
  replace hEta := hEta ce
  have hEtaNormOne : unitBallNu η = 1 := by
    rw [smulCancels.size_mul3] at hNormE; exact mul_left_cancel₀ (size_pos_of_ne_zero phi_ne_zero).ne' (hNormE.trans (mul_one _).symm)
  obtain ⟨u, rfl, hU, -⟩ := (smulCancels.pow 2).exists_factor_of_le nm.le
  replace hU := hU hNormSpec4
  obtain ⟨G, rfl, -⟩ := (smulCancels.pow 2).exists_factor_of_le (size_le_of_pow_le two_ne_zero (hLeOne18.trans hL))
  obtain ⟨m, rfl, -⟩ := (smulCancels.pow 2).exists_factor_of_le (size_le_of_pow_le two_ne_zero (N.hn.trans hMaxLe))
  obtain ⟨i, h4, -⟩ := ((smulCancels.pow 2).pow 2).exists_factor_of_le (hOneLeNorm4.trans hL)
  obtain ⟨x, hx, -⟩ := ((smulCancels.pow 2).pow 2).exists_factor_of_le (hRel.trans hL)
  replace h4 : η ^ 2 + u = (π ^ 2) ^ 2 * i := mul_left_cancel₀ (pow_ne_zero 2 phi_ne_zero) (by linear_combination h4)
  replace hx : u + η ^ 3 = π ^ 2 * x := mul_left_cancel₀ (pow_ne_zero 3 phi_ne_zero) (by linear_combination hx)
  obtain ⟨h, hη, -⟩ := smulCancels.exists_factor_of_le (g := η - 1) (by
    have := size_mul_le_left (π ^ 2) (x - π ^ 2 * i)
    rwa [show π ^ 2 * (x - π ^ 2 * i) = η ^ 2 * (η - 1) by linear_combination h4 - hx, (hEta.pow 2).size_mul3, size_pow η, hEtaNormOne,
      one_pow, one_mul] at this)
  obtain rfl : η = 1 + π ^ 2 * h := by linear_combination hη
  obtain ⟨R, -⟩ := C.red [] trivial
  have hRhoU : ∀ v, R.ρ v u = 1 := fun v => by
    have := congrArg (R.ρ v) h4
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z N.hπ] at this
    c2 (R.G v).two, this
  have hHalfBound : ∀ {y z : nuUnitBall K t}, y = 2 * z → (∀ v, R.ρ v z = 0) → unitBallNu y < 1 / 2 := fun a1 a2 =>
    ((congrArg unitBallNu a1).trans_lt ((IsConstant.ofNat_mem2 2).val_mul_lt_of_lt_one C.two_ne_zero2 ((R.ker _).2 a2))).trans_eq C.nu_two2
  obtain ⟨coeffA, coeffB, c1, hCoeffB, hβ⟩ : ∃ coeffA coeffB, IsConstant coeffA ∧ IsConstant coeffB ∧ unitBallNu (C.z ^ 8 - ((π ^ 2) ^ 2 * u) ^ 8 * coeffA * T ^ 8 -
      (1 + ((π ^ 2) ^ 2 * u) ^ 8 * coeffB)) ≤ unitBallNu ((π ^ 2) ^ 28) := by
    refine ⟨1 + (π ^ 2) ^ 8 * k ^ 4, (1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4), by cn, by cn, ?_⟩
    obtain ⟨B, _, ψ, g1, hψ⟩ := exists_ring_hom_with_bounded_kernel ((π ^ 2) ^ 12)
    obtain ⟨W, hW, -⟩ := (smulCancels.pow 12).exists_factor_of_le (hψ (a ^ 8 + (π ^ 2) ^ 8 * a ^ 4 - (1 + (π ^ 2) ^ 8 * k ^ 4) * T ^ 8 -
      ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4))) (by
        have a0 := congrArg ψ N.two
        have a1 := congrArg (fun y => ψ y ^ 4) (show s ^ 2 + T + π ^ 2 * s =
          k * T ^ 2 + l + π ^ 2 * ((1 + π ^ 2 * h) * Q + π ^ 2 * G) by linear_combination hg)
        rw [show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
        generalize (1 + π ^ 2 * h) * Q + π ^ 2 * G = y at a1
        generalize 1 + π ^ 2 * w = z
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
        have two : (2 : B) = 0 := by linear_combination a0 + ψ u ^ 4 * ψ π ^ 8 * g1
        c2 two, ψ π ^ 16 * a1 + ψ y ^ 4 * g1))
    exact (congrArg unitBallNu (by linear_combination h0 + ((π ^ 2) ^ 2 * u) ^ 8 * hW)).trans_le
      (size_mul_le_left _ (u ^ 8 * (W + (π ^ 2) ^ 8 * u ^ 2 * hMuProp)))
  have valuation_eq_one3 : unitBallNu u = 1 := le_antisymm (size_le_one _) (le_of_not_gt fun z => one_ne_zero ((hRhoU R.root).symm.trans (R.z z _)))
  refine ⟨?_, hHalfBound (z := u ^ 4 - 1) (by linear_combination -u ^ 4 * N.two) fun v => ?_,
    ⟨_, _, (hNormSpec4.pow 8).mul c1, IsConstant.one2.add ((hNormSpec4.pow 8).mul hCoeffB), hβ⟩, ?_,
    1 + ((π ^ 2) ^ 2 * u) ^ 2 * (1 + (π ^ 2) ^ 2 * (k + b ^ 2)),
    ((π ^ 2) ^ 2 * u) ^ 2 * ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))), by cn, by cn, ?_, ?_, ?_⟩
  · rw [← C.nu_two2, show (2 : nuUnitBall K t) = u ^ 4 * (π ^ 2) ^ 16 by linear_combination N.two, (hU.pow 4).size_mul3, size_pow u, valuation_eq_one3,
      one_pow, one_mul]
  · rw [map_sub, map_pow, hRhoU, map_one, one_pow, sub_self]
  · obtain ⟨W, hW, -⟩ := (smulCancels.pow 28).exists_factor_of_le hβ
    obtain ⟨V, hV, -⟩ := (hNormSpec4.pow 7).exists_factor_of_le hj
    obtain ⟨hLeOne18, hOneLeNorm4⟩ := N.both (m := (π ^ 2) ^ 28) ((hNormSpec4.pow 8).mul c1) ((hNormSpec4.pow 8).mul hCoeffB) hjAdmissible
      ((congrArg unitBallNu (by linear_combination C.p * hW + ((π ^ 2) ^ 2 * u) ^ 8 * (coeffA * T ^ 8 + coeffB) * hV)).trans_le
        (size_mul_le_left _ (W * C.p + (π ^ 2) ^ 2 * u ^ 15 * (coeffA * T ^ 8 + coeffB) * V)))
    have e : unitBallNu ((π ^ 2) ^ 28) = unitBallNu ((π ^ 2) ^ 2 * u * (π ^ 2) ^ 26) := by
      rw [show (π ^ 2) ^ 2 * u * (π ^ 2) ^ 26 = u * (π ^ 2) ^ 28 by ring, hU.size_mul3, valuation_eq_one3, one_mul]
    obtain ⟨j', hjGood, hj'⟩ := sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 26 phi_ne_zero) (hLeOne18.trans e.le) (hOneLeNorm4.trans e.le)
    exact ⟨j', hjGood, hj'.trans ((congrArg unitBallNu (by ring)).trans_le (size_mul_le_left ((π ^ 2) ^ 24) ((π ^ 2) ^ 2)))⟩
  · rw [add_sub_cancel_left, pow_two ((π ^ 2) ^ 2 * u), mul_assoc]; exact (size_mul_le_left _ _).trans_lt N.hμ
  · have a1 : ∀ v, R.ρ v ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))) = 1 := fun v => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z N.hπ]; ring
    generalize (1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w)) = y at a1
    exact hHalfBound (z := u ^ 4 * y ^ 4 - 1) (by linear_combination -u ^ 4 * y ^ 4 * N.two) fun v => by
      rw [map_sub, map_mul, map_pow, map_pow, hRhoU, a1, map_one]; ring
  · obtain ⟨B, _, ψ, g1, hψ⟩ := exists_ring_hom_with_bounded_kernel ((π ^ 2) ^ 8)
    refine hψ _ ?_
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ hg
    have a2 := congrArg ψ N.hr
    have a3 := congrArg ψ h4
    have hPsiA := congrArg ψ N.ha
    have hPsiD := congrArg ψ N.hd
    rw [N.hx, N.hz]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 a2 a3 hPsiA hPsiD ⊢
    exact char_two_quadratic_identity (by rw [a0, g1, mul_zero]) a1 a2 a3 hPsiA hPsiD g1

end ArithmeticCore.GaussNorm
