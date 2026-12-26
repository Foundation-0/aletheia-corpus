/- Reading edition
Introduces a normal form for unit ball elements with dyadic square relations, then
decomposes small remainders into frame-compatible cubic-growth pieces and computes
reductions such as Q² = T(1+T)².
-/

import P.Arithmetic.C.CharacteristicTwoCoefficientExtraction

noncomputable section
namespace ArithmeticCore.GaussNorm
open ArithmeticCore.ValuationComplexes

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => tInUnitBall K t

structure SecondOrderData (C : CurveData K t) (μ π a δ s w b c r n Q : nuUnitBall K t) : Prop extends NormalForm2 C μ (π ^ 2) a δ where
  hμ : unitBallNu μ < 1
  hπ : unitBallNu π < 1
  hPiCancels : IsConstant π
  hWCancels : IsConstant w
  hBCancels : IsConstant b
  cc : IsConstant c
  hSRenaming : HasLevel 1 s
  hRRenaming : HasLevel 1 r
  ha : a = 1 + T + π ^ 2 * (s + w)
  hs : unitBallNu (s ^ 2 - T) < 1
  hd : δ = b * T + c + π * r
  hb : b ^ 2 = 1 + π ^ 2 * b
  hc : c ^ 2 = 1 + π ^ 2 * w
  hQ : Q = s * (1 + T) + π * r * T + (w + c) * T
  hr : r ^ 2 = Q + n
  hn : unitBallNu (n ^ 2) ≤ max (unitBallNu (μ ^ 2)) (unitBallNu ((π ^ 2) ^ 2 * μ))

variable {C : CurveData K t} {μ π a δ s w b c r n Q : nuUnitBall K t}
theorem NormalForm2.exists_next_step (N : NormalForm2 C μ (π ^ 2) a δ) (hμ : unitBallNu μ < 1) (hπ : unitBallNu π < 1) (hPiCancels : IsConstant π) (hWCancels : IsConstant w) (hSRenaming : HasLevel 1 s)
    (ha : a = 1 + T + π ^ 2 * (s + w)) (hs : unitBallNu (s ^ 2 - T) < 1) : ∃ b c r n Q, SecondOrderData C μ π a δ s w b c r n Q := by
  have hMem40 := N.hMem40
  obtain ⟨b, hBCancels, hb⟩ := C.exists_constant_sq_eq_one_add_mul N.smulCancels
  obtain ⟨c, cc, hc⟩ := (show IsConstant (1 + π ^ 2 * w) by cn).root4 two_pos
  obtain ⟨witness, h0⟩ := N.fourth_pow_error_factorization
  obtain ⟨m, hm, -⟩ := N.smulCancels.exists_factor_of_le (size_le_of_pow_le four_ne_zero ((congrArg unitBallNu (h0.trans
    (show _ = (π ^ 2) ^ 4 * ((π ^ 2) ^ 4 * μ ^ 2 * witness) by ring))).trans_le (size_mul_le_left _ _)))
  have h1 : (m ^ 2) ^ 2 = ((π ^ 2) ^ 2 * μ) ^ 2 * witness :=
    mul_left_cancel₀ (pow_ne_zero 4 N.phi_ne_zero) (by rw [hm] at h0; linear_combination h0)
  obtain ⟨z, hz⟩ : ∃ z, (δ - b * T - c) ^ 2 = π ^ 2 * (s * (1 + T) + (δ - b * T - c) * T + (w + c) * T + (μ * z + m)) :=
    ⟨δ * a + μ ^ 3 * (π ^ 2) ^ 7 * (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)), by
      linear_combination hm + (1 + T) * ha - hc - T ^ 2 * hb +
        (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)) * N.two⟩
  obtain ⟨r, hr, -, hRRenaming⟩ := hPiCancels.exists_factor_of_le (size_le_of_pow_le two_ne_zero ((congrArg unitBallNu hz).trans_le (size_mul_le_left _ _)))
  refine ⟨b, c, r, μ * z + m, _, N, hμ, hπ, hPiCancels, hWCancels, hBCancels, cc, hSRenaming, hRRenaming 1 (by gg), ha, hs, by linear_combination hr, hb, hc,
    rfl, mul_left_cancel₀ N.phi_ne_zero (by rw [hr] at hz; linear_combination hz), ?_⟩
  have h2 := size_le_of_pow_le two_ne_zero ((congrArg unitBallNu h1).trans_le (size_mul_le_left _ _))
  rcases le_total (unitBallNu m) (unitBallNu μ) with h | h
  · refine le_max_of_le_left ?_
    rw [size_pow, size_pow]; exact pow_le_pow_left₀ (val_nonneg2 _) (val_add_le2 (size_mul_le_left _ _) h) 2
  · refine le_max_of_le_right (le_trans ?_ h2)
    rw [size_pow, size_pow]; exact pow_le_pow_left₀ (val_nonneg2 _) (val_add_le2 ((size_mul_le_left _ _).trans h) le_rfl) 2

namespace SecondOrderData
variable (N : SecondOrderData C μ π a δ s w b c r n Q)
include N
omit [IsAlgClosed K]
theorem degree_bound_two_Q : HasLevel 2 Q := by
  have := N.hSRenaming; have := N.hRRenaming; have := N.hPiCancels; have := N.hWCancels; have := N.cc
  rw [N.hQ]; gg
theorem hWeightAux4 (L : List (ℕ × nuUnitBall K t)) {l S y₀ y₁ : nuUnitBall K t} (hL : L.Forall fun q => HasLevel q.1 q.2) (cl : IsConstant l)
    (h1 : unitBallNu (μ ^ 2) < unitBallNu l) (g₀ : HasLevel 3 y₀) (g₁ : HasLevel 3 y₁) (h : unitBallNu (Q ^ 4 * C.p - l * S - T ^ 7 * y₀ - y₁) < unitBallNu l) :
    ∃ R : ReductionSystem K t, R.SupportsList L ∧ ∃ y y', R.Good 3 y ∧ R.Good 3 y' ∧ ∀ v, R.ρ v S = R.T v ^ 7 * y v + y' v := by
  have := N.hPiCancels; have := N.hBCancels; have := N.cc; have := C.gp
  have u := fun {f g : nuUnitBall K t} => (N.smulCancels.pow 4).up (f := f) (g := g) (pow_ne_zero 4 N.toNormalForm2.phi_ne_zero)
  refine N.toNormalForm2.exists_reduction_of_quartic_approx L (π := (π ^ 2) ^ 4 * l) (y₀ := (π ^ 2) ^ 4 * y₀ + b ^ 8 * T * C.p)
    (y₁ := (π ^ 2) ^ 4 * y₁ + c ^ 8 * C.p) hL (by cn)
    ((congrArg unitBallNu (by ring)).trans_lt (u ((size_mul_le_right ((π ^ 2) ^ 4) _).trans_lt h1))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := exists_quotient_ker_lt (K := K) (t := t) ((val_nonneg2 _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u h1)
  have reduce_last_normalized_ratio_eq_one := congrArg ψ N.two
  rw [← hψ, show a * (1 + T) + π ^ 2 * δ * (T + μ * a) = c ^ 2 + b ^ 2 * T ^ 2 + 2 * T + π ^ 2 * (Q + μ * (δ * a)) by
    linear_combination (1 + T) * N.ha + π ^ 2 * T * N.hd - N.hc - T ^ 2 * N.hb - π ^ 2 * N.hQ]
  generalize δ * a = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 reduce_last_normalized_ratio_eq_one ⊢
  have two : (2 : B) = 0 := by linear_combination reduce_last_normalized_ratio_eq_one + ψ μ ^ 2 * ψ π ^ 8 * g2
  c2 two, g1 + ψ μ ^ 2 * ψ x ^ 4 * ψ C.p * g2
theorem exists_cubic_split_of_small_remainder {l S y y' : nuUnitBall K t} (cl : IsConstant l) (h1 : unitBallNu (μ ^ 2) < unitBallNu l) (h2 : unitBallNu ((π ^ 2) ^ 2 * μ) < unitBallNu l) (hy : HasLevel 3 y)
    (hy' : HasLevel 3 y') (h : unitBallNu ((s ^ 2 + T + π ^ 2 * s) ^ 4 * C.p - l ^ 2 * S - T ^ 7 * y - y') < unitBallNu (l ^ 2)) :
    ∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.ρ v S = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.hPiCancels; have := N.hWCancels; have := C.gp
  have u := fun {f g : nuUnitBall K t} => (N.smulCancels.pow 8).up (f := f) (g := g) (pow_ne_zero 8 N.toNormalForm2.phi_ne_zero)
  refine N.toNormalForm2.exists_cubic_residues_of_product_approx (π := (π ^ 2) ^ 8 * l ^ 2) (y := (π ^ 2) ^ 8 * y + T * C.p)
    (y' := (π ^ 2) ^ 8 * y' + ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * (1 + π ^ 2 * w) ^ 4) * C.p) (by cn)
    ((congrArg unitBallNu (by ring)).trans_lt (u ((size_mul_le_right ((π ^ 2) ^ 4) _).trans_lt (size_mul_lt_sq_of_lt_of_le h2 h2.le)))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := exists_quotient_ker_lt (K := K) (t := t) ((val_nonneg2 _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u (size_mul_lt_sq_of_lt_of_le h1 h1.le))
  have reduce_last_normalized_ratio_eq_one := congrArg ψ N.two
  rw [← hψ, show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
  generalize 1 + π ^ 2 * w = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 reduce_last_normalized_ratio_eq_one ⊢
  have two : (2 : B) = 0 := by linear_combination reduce_last_normalized_ratio_eq_one + g2
  c2 two, g1
theorem residue_x_eq_T (R : ReductionSystem K t) (v : R.V) : R.ρ v C.x = R.T v := by
  rw [N.hx, map_add, map_mul, R.z N.hμ, zero_mul, add_zero]
theorem residue_z_eq_one (R : ReductionSystem K t) (v : R.V) : R.ρ v C.z = 1 := by
  rw [N.hz, map_add, map_mul, R.z N.hμ, zero_mul, add_zero, map_one]
theorem rho_p_eq_t (R : ReductionSystem K t) (v : R.V) : R.ρ v C.p = R.T v := by
  have := R.z C.speed v
  rwa [map_sub, map_mul, N.residue_x_eq_T, N.residue_z_eq_one, mul_one, sub_eq_zero] at this
theorem residue3 (R : ReductionSystem K t) (v : R.V) : R.ρ v s ^ 2 = R.T v := by
  have := R.z N.hs v
  rwa [map_sub, map_pow, sub_eq_zero] at this
theorem small : unitBallNu (w + c) < 1 := by
  have z : HasLevel 3 (0 : nuUnitBall K t) := (HasLevel.of_constant IsConstant.zero18).mono (by decide)
  obtain ⟨R, -, y, y', hy, hy', e⟩ := N.hWeightAux4 [] (S := Q ^ 4 * C.p) trivial IsConstant.one2
    (by rw [size_one4, pow_two]; exact (size_mul_le_left _ _).trans_lt N.hμ) z z (by simp [val_zero12, size_one4])
  refine (R.ker _).2 fun v => ?_
  have e1 := e v
  have h0 := ReductionSystem.constant_mem (R := R) (N.hWCancels.add N.cc) v
  have h1 := hy.1 v
  have h2 := hy'.1 v
  rw [N.hQ] at e1
  generalize w + c = h at *
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e1
  rw [R.z N.hπ, N.rho_p_eq_t] at e1
  have := CharTwoValuedField.eq_zero_of_fourth_pow_mul_eq (x := R.ρ v h ^ 4 * R.T v) (y := y v + 1) (y' := y' v + R.T v ^ 3) (R.rootAvoids v) (by hh) (by hh) (by hh)
    (by c2 (R.G v).two, e1 + (R.ρ v s ^ 2 + R.T v) * (1 + R.T v) ^ 4 * R.T v * N.residue3 R v)
  exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (CharTwoValuedField.t_ne_zero (R.rootAvoids v)))
theorem reduction_Q_sq_eq (R : ReductionSystem K t) (v : R.V) : R.ρ v Q ^ 2 = R.T v * (1 + R.T v) ^ 2 := by
  rw [N.hQ, map_add, map_add, map_mul, map_mul, map_mul, map_mul, R.z N.hπ, R.z N.small, map_add, map_one]
  linear_combination (1 + R.T v) ^ 2 * N.residue3 R v
theorem both {k k' j m : nuUnitBall K t} (hKCancels : IsConstant k) (hKPrimeCancels : IsConstant k') (hJCancels : IsConstant j)
    (h : unitBallNu ((C.z ^ 8 - 1) * C.p - j * (k * T ^ 8 + k') * (C.x * C.z)) ≤ unitBallNu m) :
    unitBallNu (T * C.x' - C.x * C.t' - -(j * k) * C.x * T) ≤ unitBallNu m ∧ unitBallNu (C.z' - j * k' * C.z) ≤ unitBallNu m := by
  have := C.xRenaming; have := C.zRenaming; have := C.hzPrime4; have := C.hPsi2_2
  have h1 := (C.max_nu_le_nu_seventh_pow_mul_add (y := -(C.z * (T * C.x' - C.x * C.t' - -(j * k) * C.x * T))) (y' := C.x * (C.z' - j * k' * C.z))
    (by gg) (by gg)).trans ((congrArg unitBallNu (by rw [C.octicDifference]; ring)).trans_le h)
  rwa [val_neg4, C.nu_mul_eq_of_residues_ne_zero fun R v => by rw [N.residue_z_eq_one]; exact one_ne_zero,
    C.nu_mul_eq_of_residues_ne_zero fun R v => by rw [N.residue_x_eq_T]; exact CharTwoValuedField.t_ne_zero (R.rootAvoids v), max_le_iff] at h1
end SecondOrderData

end ArithmeticCore.GaussNorm
