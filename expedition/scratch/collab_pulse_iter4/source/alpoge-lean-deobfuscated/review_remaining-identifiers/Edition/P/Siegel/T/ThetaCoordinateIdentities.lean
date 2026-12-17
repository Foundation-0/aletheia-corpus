/- Reading edition
Proves coordinate identities for theta series, including additivity of period coordinates,
a shift formula for summands, a quartic Riemann-type identity, and vanishing of character
sums at odd indices.
-/

import P.Siegel.D.DyadicThetaDependenceHypotheses
import P.Siegel.R.RiemannThetaSeriesConvergence

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds
open Matrix Complex Siegel2.GaloisActionOnDomainPoints
variable {g : ℕ}

theorem thetaFunction_eq (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : realOrder τ y = complexEquality τ (realPeriodCoords y) := by
  unfold realOrder complexEquality term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, intVecToComplex_apply, realPeriodCoords, sub_eq_add_neg, neg_div]

theorem symplectic_form_coords (x y : SymplecticIndex g → ℝ) : (ThetaMatrixArithmetic.logDeriv2 (-J (Fin g) ℤ) x y : ℂ) = -logDeriv2 (J (Fin g) ℤ) (realPeriodCoords x) (realPeriodCoords y) := by
  simp [ThetaMatrixArithmetic.logDeriv2, logDeriv2, dotProduct, mulVec, intToComplex_apply, realPeriodCoords, -Fintype.sum_sum_type]

theorem periodCoords_add (x y : SymplecticIndex g → ℝ) : realPeriodCoords (x + y) = realPeriodCoords x + realPeriodCoords y := funext fun _ => ofReal_add _ _

theorem chosenPoint_eq (τ : CoordinateFamily g) (q p : SymplecticIndex g → ℝ) : ThetaMatrixArithmetic.twistedTranslate (-J (Fin g) ℤ) q (realOrder τ) p =
    ex (-logDeriv2 (J (Fin g) ℤ) (realPeriodCoords q) (realPeriodCoords p) / 2) * complexEquality τ (realPeriodCoords p + realPeriodCoords q) := by
  rw [ThetaMatrixArithmetic.twistedTranslate, thetaFunction_eq, periodCoords_add, ← symplectic_form_coords, ThetaMatrixArithmetic.hIdem4, ex, ofReal_div, ofReal_ofNat]

theorem dist2 (l1 : coefficientNorm2) : ThetaHolomorphicAtIdentity := by
  refine fun g τ h => ⟨?_, fun q w => ?_⟩
  · rw [funext (thetaFunction_eq τ)]
    exact (lineHolomorphic_theta h).1.comp (by unfold realPeriodCoords; fun_prop)
  have sq : ∀ v, local_rules (hcLe2 τ) *ᵥ local_rules (hcLe2 τ) *ᵥ v = -v := fun v => by
    rw [mulVec_mulVec, ← map_mul, ((l1 g).1 τ h).1, map_neg, map_one, neg_mulVec, one_mulVec]
  have e1 : (ThetaMatrixArithmetic.normSq2 (-J (Fin g) ℤ) (-hcLe2 τ) w : ℂ) = logDeriv2 (J (Fin g) ℤ) (local_rules (hcLe2 τ) *ᵥ realPeriodCoords w) (realPeriodCoords w) := by
    rw [ThetaMatrixArithmetic.normSq2, symplectic_form_coords, ← realToComplex_mulVec_cast, map_neg, neg_mulVec, ← neg_one_smul ℂ, ← neg_one_smul ℂ (_ *ᵥ _), form_smul_left]
    simp
  have e2 : ∀ t : ℂ, realPeriodCoords (ThetaMatrixArithmetic.degreeBlock (-hcLe2 τ) t w) = t • ((1 / 2 : ℂ) • realPeriodCoords w + (I / 2) • local_rules (hcLe2 τ) *ᵥ realPeriodCoords w) +
      (starRingEnd ℂ t) • ((1 / 2 : ℂ) • realPeriodCoords w + (-I / 2) • local_rules (hcLe2 τ) *ᵥ realPeriodCoords w) := fun t => by
    rw [realToComplex_mulVec_cast, ThetaMatrixArithmetic.degreeBlock, neg_mulVec]
    ext i
    apply Complex.ext <;> simp [realPeriodCoords] <;> ring
  have hScaledPeriodCondition : ∀ s : ℂ, GaloisActionOnDomainPoints.Invariant2 (J (Fin g) ℤ) (complexEquality τ) (s • ((1 / 2 : ℂ) • realPeriodCoords w + (-I / 2) • local_rules (hcLe2 τ) *ᵥ realPeriodCoords w)) := by
    intro s
    obtain ⟨v, hVSpec⟩ := (eigen_iff_exists_tau_vector l1 h (s • ((1 / 2 : ℂ) • realPeriodCoords w + (-I / 2) • local_rules (hcLe2 τ) *ᵥ realPeriodCoords w))).1 (by
      simp only [mulVec_smul, mulVec_add, sq]
      match_scalars
      · linear_combination s / 2 * I_mul_I
      · ring)
    exact hVSpec ▸ theta_fixedByStabilizer h.1 v
  generalize local_rules (hcLe2 τ) *ᵥ realPeriodCoords w = v at e1 e2 hScaledPeriodCondition
  convert (show Differentiable ℂ fun t : ℂ => ex (t * (-logDeriv2 (J (Fin g) ℤ) (realPeriodCoords q) ((1 / 2 : ℂ) • realPeriodCoords w + (I / 2) • v) / 2))
    by fun_prop).mul ((lineHolomorphic_theta h).2 (realPeriodCoords q) ((1 / 2 : ℂ) • realPeriodCoords w + (I / 2) • v)) using 2
  rename_i t
  rw [chosenPoint_eq, e2, add_comm _ (realPeriodCoords q), ← add_assoc, hScaledPeriodCondition, ← mul_assoc, mul_right_comm, Pi.mul_apply, ex, ex, ex, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, e1, ← mul_conj']
  have a := standard_J_symplecticForm.mul_eq_smul_one_of_reverse v v
  have b := standard_J_symplecticForm.mul_eq_smul_one_of_reverse (realPeriodCoords w) (realPeriodCoords w)
  have c := standard_J_symplecticForm.mul_eq_smul_one_of_reverse v (realPeriodCoords w)
  linear_combination -(Real.pi * t * starRingEnd ℂ t) * (I / 8 * b - I ^ 3 / 8 * a + I ^ 2 / 4 * c -
    logDeriv2 (J (Fin g) ℤ) v (realPeriodCoords w) / 2 * I_mul_I) - Real.pi * I * starRingEnd ℂ t / 2 *
    (standard_J_symplecticForm.mul_eq_smul_one_of_reverse (realPeriodCoords q) (realPeriodCoords w) - I * standard_J_symplecticForm.mul_eq_smul_one_of_reverse (realPeriodCoords q) v)

theorem exp_half_int_eq_pm_one (n : ℤ) : ex (n / 2) = 1 ∨ ex (n / 2) = -1 :=
  mul_self_eq_one_iff.1 (by rw [← ex_add, add_halves, ex_intCast])

theorem theta_standard_rational (l1 : coefficientNorm2) (base : ThetaBaseExistence) (d1 : ThetaHolomorphicAtIdentity) : ThetaStandardAndRational := by
  refine fun g => ⟨⟨by simp [J_squared], ?_⟩, fun τ h => ?_⟩
  · rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have val : ∀ y : SymplecticIndex g → ℚ, realOrder τ (fun i => (y i : ℝ)) = exceptionRateNNReal τ y := fun y => by simp [realOrder, exceptionRateNNReal]
  obtain ⟨sq, sp, p, -⟩ := (l1 g).1 τ h
  have e : ∀ x y, ThetaMatrixArithmetic.logDeriv2 (-J (Fin g) ℤ) ((-hcLe2 τ) *ᵥ x) y = x ⬝ᵥ extendModuli τ *ᵥ y := fun x y => by
    rw [extendModuli, ← eq_neg_of_add_eq_zero_left sp, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, ThetaMatrixArithmetic.logDeriv2,
      show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = realSquareMatrix (-J (Fin g) ℤ) from rfl, map_neg, realCast_J, neg_mulVec, neg_mulVec,
      neg_dotProduct_neg]
  refine ⟨⟨⟨by simp, isUnit_det_of_left_inverse (B := J _ ℤ) (by simp [J_squared]), by simpa using sq, fun x y => ?_,
    fun x hx => (p.dotProduct_mulVec_pos hx).trans_eq (e x x).symm⟩, d1 g τ h, fun a => ?_, fun x => ?_, fun h0 => ?_⟩, val⟩
  · rw [e, e, dotProduct_mulVec, ← mulVec_transpose, show (extendModuli τ)ᵀ = extendModuli τ from p.1, dotProduct_comm]
  · have : ThetaMatrixArithmetic.twistedTranslate (-J (Fin g) ℤ) (ThetaMatrixArithmetic.augmentedCoords a) (realOrder τ) = ratIndicator a • realOrder τ := funext fun p => by
      rw [chosenPoint_eq, show realPeriodCoords (ThetaMatrixArithmetic.augmentedCoords a) = matrixCentralizer a from funext fun i => ofReal_intCast _, theta_add_lattice_shift2, ← mul_assoc,
        mul_left_comm, ← ex_add, neg_div, neg_add_cancel, ex_zero, mul_one, Pi.smul_apply, thetaFunction_eq, smul_eq_mul]
    rw [this, ratIndicator, intCast_dotProduct]
    exact (exp_half_int_eq_pm_one _).imp (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · rw [thetaFunction_eq, thetaFunction_eq, complexEquality, complexEquality, ← (Equiv.neg _).tsum_eq, show realPeriodCoords (-x) = -realPeriodCoords x from funext fun _ => ofReal_neg _]
    congr 1; ext n
    simp only [term, Equiv.neg_apply, map_neg, Pi.neg_comp, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
  · obtain ⟨M, M0, b⟩ := base g 1 one_pos
    obtain ⟨-, 𝒯, B⟩ := b M M0 dvd_rfl
    obtain ⟨T, hT, hTAux⟩ := B.ratIndicator τ h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
    exact Finset.prod_ne_zero_iff.1 hTAux c hc ((val _).symm.trans (congrFun h0 _))

def twistTerm (τ : CoordinateFamily g) (y : SymplecticIndex g → ℂ) (m : Fin g → ℂ) : ℂ :=
  ex ((m - y ∘ .inr) ⬝ᵥ τ *ᵥ (m - y ∘ .inr) / 2 + (m - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)

theorem term_shift_formula (τ : CoordinateFamily g) (y : SymplecticIndex g → ℂ) (a b : Fin g → ℂ) (k : Fin g → ℤ) :
    ex (-logDeriv2 (J (Fin g) ℤ) (Sum.elim b a) y / 2) * term τ (y + Sum.elim b a) k =
      ex (b ⬝ᵥ matrixCentralizer k - b ⬝ᵥ a / 2) * twistTerm τ y (matrixCentralizer k - a) := by
  have e1 : (y + Sum.elim b a) ∘ .inl = y ∘ .inl + b := rfl
  have e2 : (y + Sum.elim b a) ∘ .inr = a + y ∘ .inr := add_comm (y ∘ .inr) a
  simp only [term, twistTerm, ← ex_add, e1, e2, pairing_J_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring

theorem teich_scale_quartic_identity (τ : CoordinateFamily g) (x y z w : SymplecticIndex g → ℂ) (a b c d : Fin g → ℂ) :
    twistTerm τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (a + b + c + d)) *
      twistTerm τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (twistTerm τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (a - b + c - d)) *
      twistTerm τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (a - b - c + d))) =
    twistTerm τ x a * twistTerm τ y b * (twistTerm τ z c * twistTerm τ w d) := by
  simp only [twistTerm, ← ex_add]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Pi.smul_comp, Pi.add_comp, Pi.sub_comp, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem hasSum_prod_four_tsum {κ : Type} {a b c d : κ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    HasSum (fun n : (κ × κ) × κ × κ => a n.1.1 * b n.1.2 * (c n.2.1 * d n.2.2))
      ((∑' n, a n) * (∑' n, b n) * (∑' n, c n) * ∑' n, d n) := by
  have h1 := ha.mul_norm hb
  have h2 := hc.mul_norm hd
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm ha hb, tsum_mul_tsum_of_summable_norm hc hd,
    tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

def coordinateVector2 (c : Fin g → Fin 2) : Fin g → ℤ := fun i => (c i : ℕ)

abbrev hb (c : Fin g → Fin 2) : Fin g → ℂ := (1 / 2 : ℂ) • matrixCentralizer (coordinateVector2 c)

theorem character_sum_vanishes_of_odd (m : Fin g → ℤ) {j : Fin g} (h : Odd (m j)) :
    ∑ β : Fin g → Fin 2, ex (hb β ⬝ᵥ matrixCentralizer m) = 0 := by
  obtain ⟨k, hk⟩ := h
  have := Fintype.prod_sum (fun i (b : Fin 2) => ex (1 / 2 * (b : ℕ) * m i))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [Fin.sum_univ_two, ex_add_int2 (a := _ * (_ : Fin 2).1 * _) (b := 0) 0 (by simp), ex_zero,
      ex_add_int2 (b := 1 / 2) k (by simp [hk]; ring), ex, show 2 * Real.pi * I * (1 / 2) = Real.pi * I by ring,
      exp_pi_mul_I, add_neg_cancel])] at this
  rw [this]
  simp [ex, dotProduct, Finset.mul_sum, exp_sum, intVecToComplex_apply, coordinateVector2]

theorem two_pow_d_le_D : ThetaSymplecticStatement := by
  intro g τ h
  refine ⟨fun c => ex ((coordinateVector2 (c ∘ .inl) ⬝ᵥ coordinateVector2 (c ∘ .inr) : ℤ) / 2), fun c => exp_half_int_eq_pm_one _, fun x y z w => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - coordinateVector2 p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, coordinateVector2, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, coordinateVector2, ← forall_and] using h
  have S := summable_norm_term2 h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((hasSum_prod_four_tsum (S (realPeriodCoords x)) (S (realPeriodCoords y)) (S (realPeriodCoords z)) (S (realPeriodCoords w))).mul_left (2 ^ g))
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [thetaFunction_eq]
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have c1 : ∀ v : SymplecticIndex g → ℝ, realPeriodCoords ((1 / 2 : ℝ) • v) = (1 / 2 : ℂ) • realPeriodCoords v := fun v => funext fun i => by simp [realPeriodCoords]
  have c2 : ∀ u v : SymplecticIndex g → ℝ, realPeriodCoords (u - v) = realPeriodCoords u - realPeriodCoords v := fun u v => funext fun _ => ofReal_sub _ _
  have hPeriodTransformEq : ∀ β p, ThetaMatrixArithmetic.twistedTranslate (-J (Fin g) ℤ) (ThetaMatrixArithmetic.cellsFromWires ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) (realOrder τ) p =
      ∑' k, ex (hb β ⬝ᵥ matrixCentralizer k - hb β ⬝ᵥ hb α / 2) * twistTerm τ (realPeriodCoords p) (matrixCentralizer k - hb α) := fun β p => by
    rw [chosenPoint_eq, show realPeriodCoords (ThetaMatrixArithmetic.cellsFromWires ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) = Sum.elim (hb β) (hb α) by
      ext (i | i) <;> simp [realPeriodCoords, ThetaMatrixArithmetic.cellsFromWires, coordinateVector2, intVecToComplex_apply, div_eq_inv_mul], complexEquality, ← tsum_mul_left]
    simp only [term_shift_formula]
  have S' : ∀ β y, Summable fun k => ‖ex (hb β ⬝ᵥ matrixCentralizer k - hb β ⬝ᵥ hb α / 2) * twistTerm τ y (matrixCentralizer k - hb α)‖ := fun β y => by
    simp only [← term_shift_formula]
    simpa only [norm_mul] using (S _).mul_left _
  have hPhaseIdentity : ∀ β (a b c d : Fin g → ℤ) (A B C D : ℂ), ex ((coordinateVector2 β ⬝ᵥ coordinateVector2 α : ℤ) / 2) *
      (ex (hb β ⬝ᵥ matrixCentralizer a - hb β ⬝ᵥ hb α / 2) * A * (ex (hb β ⬝ᵥ matrixCentralizer b - hb β ⬝ᵥ hb α / 2) * B) *
      (ex (hb β ⬝ᵥ matrixCentralizer c - hb β ⬝ᵥ hb α / 2) * C * (ex (hb β ⬝ᵥ matrixCentralizer d - hb β ⬝ᵥ hb α / 2) * D))) =
      ex (hb β ⬝ᵥ matrixCentralizer (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc, ← intCast_dotProduct]
    simp only [← ex_add, map_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 2
    ring
  simp only [hPeriodTransformEq, c1, c2, periodCoords_add]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (hasSum_prod_four_tsum (S' β _) (S' β _) (S' β _) (S' β _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => hPhaseIdentity β _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, character_sum_vanishes_of_odd _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => hPhaseIdentity β _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (ex_add_int2 (b := 0) (coordinateVector2 β ⬝ᵥ a) (by
      simp only [ψ, ← intCast_dotProduct, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans ex_zero]
    refine congrArg₂ _ (by simp) ((teich_scale_quartic_identity τ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

end Siegel2.ThetaAndLieBounds
