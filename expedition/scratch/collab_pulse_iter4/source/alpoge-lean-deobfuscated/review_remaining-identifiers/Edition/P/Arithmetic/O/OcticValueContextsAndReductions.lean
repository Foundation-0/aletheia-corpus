/- Reading edition
Constructs a value context from locally realizable octic data and derives reduction
formulas using the eighth-power equation and its differentiated relation.
-/

import P.Arithmetic.V.ValuationUnitBallAndCoefficientBounds

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem dyadic_scale_pow_of_mul_eq (q : ℝ) (n m : ℕ) (h : q * n = m) : twoPowNeg q ^ n = (1 / 2) ^ m := by
  rw [twoPowNeg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem twoPowNeg_pos (q : ℝ) : 0 < twoPowNeg q := Real.rpow_pos_of_pos two_pos _

section
variable {t : F} [HasAttainedConstantBound K t]
local notation "A" => nuUnitBall K t
local notation "T" => tInUnitBall K t
def ReductionSystem.SupportsList (R : ReductionSystem K t) (L : List (ℕ × A)) : Prop :=
  R.Good 1 (fun _ => 1) ∧ R.Good 1 R.T ∧ L.Forall fun q => R.Good q.1 fun x => R.ρ x q.2
def quarticPolynomial (x z : A) : A := (x ^ 4 + 1 - T ^ 4 - z ^ 4) * (z ^ 4 - 1) + (x ^ 4 - T ^ 4) * T ^ 4 - (z ^ 4 - 1)
variable (K t) in
structure CurveData where
  (x z x' t' z' p : A)
  hp : p = z * x' - x * z'
  xRenaming : HasLevel 1 x
  zRenaming : HasLevel 1 z
  gxPrime : HasLevel 2 x'
  gt' : HasLevel 2 t'
  hzPrime4 : HasLevel 2 z'
  gp : HasLevel 2 p
  hPsi2_2 : HasLevel 2 (T * x' - x * t')
  hPair23Estimate : HasLevel 2 (z * t' - T * z')
  eq : x ^ 8 + 1 = T ^ 8 + z ^ 8
  derivEq : x ^ 7 * x' = T ^ 7 * t' + z ^ 7 * z'
  speed : unitBallNu (p - x * z) < 1
  h2 : ‖(2 : K)‖ = 1 / 2
  spec : Spec K t
  red : ∀ L : List (ℕ × A), (L.Forall fun q => HasLevel q.1 q.2) → ∃ R : ReductionSystem K t, R.SupportsList L
  list_bound : ∀ (L : List (ℕ × A)) (μ π s y₀ y₁ : A), (L.Forall fun q => HasLevel q.1 q.2) → IsConstant π → unitBallNu (2 : A) ≤ unitBallNu (μ ^ 4) →
    unitBallNu (z - 1) ≤ unitBallNu μ → unitBallNu (x - T) ≤ unitBallNu μ → unitBallNu (2 * μ ^ 2) < unitBallNu π → HasLevel 3 y₀ → HasLevel 3 y₁ →
    unitBallNu (quarticPolynomial x z * p - π * s - T ^ 7 * y₀ - y₁) < unitBallNu π → ∃ R : ReductionSystem K t, R.SupportsList L ∧ ∃ y y', R.Good 3 y ∧ R.Good 3 y' ∧
      ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v

variable {D : Derivation K F F}
def frameTestSet (L : List (ℕ × A)) : Set (ℕ × F) := {(1, 1), (1, t)} ∪ (fun q : ℕ × A => (q.1, (q.2 : F))) '' {q | q ∈ L}
theorem frame_test_set_finite (L : List (ℕ × A)) : (frameTestSet L).Finite := (Set.toFinite _).union ((List.finite_toSet L).image _)
theorem Frame.exists_supports_of_adapted {Φ : Frame D t} {L : List (ℕ × A)} (h : Φ.IsAdapted3 (frameTestSet L)) (hL : L.Forall fun q => HasLevel q.1 q.2) :
    ∃ o, (Φ.reduction6 o).SupportsList L := by
  have o : Φ.Good 1 fun _ => 1 := h (1, 1) (Or.inl (Or.inl rfl)) (degreeBounded.mono degreeBounded.one2 zero_le_one) (le_of_nu_le nu_one2.le)
  refine ⟨o, (Frame.Good.reduction6 o o).congr fun x => residue_one3.symm,
    Frame.Good.reduction6 o (h (1, t) (Or.inl (Or.inr rfl)) degreeBounded.encoding_of_combined_input (le_of_nu_le nu_t_le_one)), ?_⟩
  rw [List.forall_iff_forall_mem] at hL ⊢
  exact fun q hq => Frame.Good.reduction6 o (h _ (Or.inr ⟨q, hq, rfl⟩) (hL q hq) (le_of_nu_le q.2.2))

namespace CurveData
variable (C : CurveData K t)
include C
theorem nu_two2 : unitBallNu (2 : A) = 1 / 2 := size_two_eq_norm.trans C.h2
theorem two_ne_zero2 : (2 : A) ≠ 0 := ne_zero_of_size_pos (by rw [C.nu_two2]; norm_num)
theorem octicDifference : (C.z ^ 8 - 1) * C.p = T ^ 7 * -(C.z * (T * C.x' - C.x * C.t')) + C.x * C.z' := by
  rw [C.hp]; linear_combination -C.z * C.x' * C.eq + C.z * C.x * C.derivEq
theorem max_nu_le_nu_seventh_pow_mul_add {y y' : A} (hy : HasLevel 3 y) (hy' : HasLevel 3 y') : max (unitBallNu y) (unitBallNu y') ≤ unitBallNu (T ^ 7 * y + y') := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨c, hc, e⟩ := exists_constant_max_size y y'
  have c0 : c ≠ 0 := ne_zero_of_size_pos (((val_nonneg2 _).trans_lt h).trans_eq e.symm)
  obtain ⟨u, rfl, -, hu7⟩ := hc.exists_factor_of_le ((le_max_left _ _).trans_eq e.symm)
  obtain ⟨u', rfl, -, huPrime3⟩ := hc.exists_factor_of_le ((le_max_right _ _).trans_eq e.symm)
  obtain ⟨R, -, -, h1, h2⟩ := C.red [(3, u), (3, u')] ⟨hu7 _ hy, huPrime3 _ hy'⟩
  have h3 : unitBallNu (T ^ 7 * u + u') < 1 := hc.hSteps (((congrArg unitBallNu (by ring)).trans_lt h).trans_eq e.symm)
  have h4 : ∀ v, R.ρ v u = 0 ∧ R.ρ v u' = 0 := fun v => by
    have := R.z h3 v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    have b : R.ρ v u = 0 := CharTwoValuedField.zero18 (j := 3) (y := R.ρ v u') (R.rootAvoids v) (CharTwoValuedField.hAdjoinTop5 7) (h1.1 v) (h2.1 v)
      (by c2 (R.G v).two, this) (by decide)
    exact ⟨b, by simpa [b] using this⟩
  exact (max_lt (hc.val_mul_lt_of_lt_one c0 ((R.ker _).2 fun v => (h4 v).1)) (hc.val_mul_lt_of_lt_one c0 ((R.ker _).2 fun v => (h4 v).2))).ne e.symm
theorem exists_cubic_residue_decomposition {π s y y' : A} (hπ : IsConstant π) (hy : HasLevel 3 y) (hy' : HasLevel 3 y') (h : unitBallNu (π * s - (T ^ 7 * y + y')) < unitBallNu π) :
    ∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have h1 := (C.max_nu_le_nu_seventh_pow_mul_add hy hy').trans ((congrArg unitBallNu (by ring)).trans_le (size_sub_le2 (size_mul_le_left π s) h.le))
  obtain ⟨u, rfl, -, hu7⟩ := hπ.exists_factor_of_le ((le_max_left _ _).trans h1)
  obtain ⟨u', rfl, -, huPrime3⟩ := hπ.exists_factor_of_le ((le_max_right _ _).trans h1)
  refine ⟨u, u', hu7 _ hy, huPrime3 _ hy', fun R v => ?_⟩
  have := R.z (hπ.hSteps (g := s - (T ^ 7 * u + u')) ((congrArg unitBallNu (by ring)).trans_lt h)) v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  exact sub_eq_zero.1 this
theorem exists_cubic_residues_of_product_approx {π s y y' : A} (hπ : IsConstant π) (hy : HasLevel 3 y) (hy' : HasLevel 3 y')
    (h : unitBallNu ((C.z ^ 8 - 1) * C.p - π * s - T ^ 7 * y - y') < unitBallNu π) :
    ∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  refine C.exists_cubic_residue_decomposition (y := -(C.z * (T * C.x' - C.x * C.t')) - y) (y' := C.x * C.z' - y') hπ
    (((C.zRenaming.mul C.hPsi2_2).neg_mem2).sub2 hy) ((C.xRenaming.mul C.hzPrime4).sub2 hy') ?_
  rw [← val_neg4]; exact (congrArg unitBallNu (by rw [C.octicDifference]; ring)).trans_lt h
theorem nu_mul_eq_of_residues_ne_zero {u g : A} (h : ∀ (R : ReductionSystem K t) v, R.ρ v u ≠ 0) : unitBallNu (u * g) = unitBallNu g := by
  refine le_antisymm (size_mul_le_right u g) (le_of_not_gt fun a => ?_)
  obtain ⟨c, hc, e⟩ := exists_constant_same_size g
  have c0 : c ≠ 0 := ne_zero_of_size_pos (((val_nonneg2 _).trans_lt a).trans_eq e.symm)
  obtain ⟨r, rfl, -⟩ := hc.exists_factor_of_le e.ge
  obtain ⟨R, -⟩ := C.red [] trivial
  have h3 : unitBallNu (u * r) < 1 := hc.hSteps (((congrArg unitBallNu (by ring)).trans_lt a).trans_eq e.symm)
  refine (hc.val_mul_lt_of_lt_one c0 ((R.ker r).2 fun v => ?_)).ne e.symm
  have := R.z h3 v
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (h R v)
end CurveData
end

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}
theorem BaseHypotheses.mem_level_one2 (h : BaseHypotheses D a la) (i : Fin 4) : a i ∈ degreeBounded K (a 1) 1 := fun u hu => by
  have := h.balanced u hu 3 1 (by decide)
  rw [h.one, map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)
theorem BaseHypotheses.normalizedDigitCombo_mem_level_two (h : BaseHypotheses D a la) (i j : Fin 4) : normalizedDigitCombo D a la i j ∈ degreeBounded K (a 1) 2 := degreeBounded.div_const2 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.matched3.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using h.mem_level_one2 i u hu
  have e : derivativeBracket D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [derivativeBracket, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la
theorem FullHypotheses.exists_adapted_frame (h : FullHypotheses D a la) (G : Set (ℕ × F)) (hG : G.Finite) : ∃ Φ : Frame D (a 1), Φ.IsAdapted3 G := by
  have l : ∀ i j, Le K (a 1) (a i - a j) 1 := fun i j w hw c hc =>
    w.map_sub_le ((h.1.le i i).1 w hw c hc) ((h.1.le j j).1 w hw c hc)
  have z : (0 : F) ∈ degreeBounded K (a 1) 3 := fun u _ => by simp
  obtain ⟨Φ, h1, -⟩ := h.2.2 G 1 0 1 0 0 hG (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)) le_rfl
    (by have := l 2 3; rwa [h.1.one] at this) (l 0 1) (by simp) z z (fun w _ c _ => by simp)
  exact ⟨Φ, h1⟩
theorem FullHypotheses.residue_structure (h : FullHypotheses D a la) : HasAttainedConstantBound K (a 1) := (h.exists_adapted_frame ∅ Set.finite_empty).choose.residue_structure
theorem FullHypotheses.exists_curveData [IsAlgClosed K] [CharZero K] (h2 : ‖(2 : K)‖ = 1 / 2) (h : FullHypotheses D a la) [HasAttainedConstantBound K (a 1)] :
    ∃ C : CurveData K (a 1), (C.x : F) = a 0 ∧ (C.z : F) = a 2 ∧ (C.p : F) = normalizedDigitCombo D a la 0 2 ∧ (C.z' : F) = normalizedDigitCombo D a la 2 3 ∧
      ((tInUnitBall K (a 1) * C.x' - C.x * C.t' : nuUnitBall K (a 1)) : F) = normalizedDigitCombo D a la 0 1 := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hs := h.1
  have q : ∀ i j, a j * normalizedDigitCombo D a la i 3 - a i * normalizedDigitCombo D a la j 3 = normalizedDigitCombo D a la i j := fun i j => by
    simp only [normalizedDigitCombo, derivativeBracket, hs.one, Derivation.map_one_eq_zero]; ring
  have hEq8 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.matched3.eq
  let X : Fin 4 → nuUnitBall K (a 1) := fun i => ⟨a i, (hs.le i i).1.chartBound5⟩
  let P : Fin 4 → Fin 4 → nuUnitBall K (a 1) := fun i j => ⟨normalizedDigitCombo D a la i j, (hs.le i j).2.chartBound5⟩
  refine ⟨⟨X 0, X 2, P 0 3, P 1 3, P 2 3, P 0 2, Subtype.ext (q 0 2).symm, hs.mem_level_one2 0, hs.mem_level_one2 2, hs.normalizedDigitCombo_mem_level_two 0 3, hs.normalizedDigitCombo_mem_level_two 1 3,
    hs.normalizedDigitCombo_mem_level_two 2 3, hs.normalizedDigitCombo_mem_level_two 0 2, ?_, ?_, Subtype.ext hEq8, Subtype.ext ?_, hs.speed.nu2 h2 one_pos, h2, h.2.1, fun L hL => ?_,
    ?_⟩, rfl, rfl, rfl, rfl, q 0 1⟩
  · have := hs.normalizedDigitCombo_mem_level_two 0 1
    rw [← q 0 1] at this; exact this
  · have := hs.normalizedDigitCombo_mem_level_two 1 2
    rw [← q 1 2] at this; exact this
  · show a 0 ^ 7 * normalizedDigitCombo D a la 0 3 = a 1 ^ 7 * normalizedDigitCombo D a la 1 3 + a 2 ^ 7 * normalizedDigitCombo D a la 2 3
    have := congrArg D hEq8
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    simp only [normalizedDigitCombo, derivativeBracket, hs.one, Derivation.map_one_eq_zero]
    linear_combination (1 / 8 * (ι la)⁻¹) * this
  · obtain ⟨Φ, hΦ⟩ := h.exists_adapted_frame _ (frame_test_set_finite L)
    obtain ⟨o, b⟩ := Frame.exists_supports_of_adapted hΦ hL
    exact ⟨_, b⟩
  · rintro L μ π s y₀ y₁ hL ⟨c, hc⟩ m1 hRhoInv hHeight hMul g1 g2 hStep
    have hNormPi : unitBallNu π = ‖c‖ := by rw [unitBallNu, hc, nu_algebra_map]
    have p0 : 0 < ‖c‖ := ((val_nonneg2 _).trans_lt hStep).trans_eq hNormPi
    have c0 : ι c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
    have e : ι (-1) * quarticRelation a ^ 2 * normalizedDigitCombo D a la 0 2 / 2 - a 1 ^ 7 * y₀ - y₁ =
        (quarticPolynomial (X 0) (X 2) * P 0 2 - π * s - tInUnitBall K (a 1) ^ 7 * y₀ - y₁ : nuUnitBall K (a 1)) + ι c * s := by
      show _ = ((a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4) * (a 2 ^ 4 - 1) + (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4 - (a 2 ^ 4 - 1)) *
        normalizedDigitCombo D a la 0 2 - π * s - a 1 ^ 7 * y₀ - y₁ + _
      rw [hc, map_neg, map_one, quarticRelation]
      linear_combination (-normalizedDigitCombo D a la 0 2 / 2) * hEq8
    rw [size_pow, size_two_eq_norm, h2] at m1
    rw [(IsConstant.ofNat_mem2 2).size_mul3, size_pow, size_two_eq_norm, hNormPi] at hMul
    obtain ⟨Φ, hΦ, y, y', h3, h4, h5⟩ := h.2.2 (frameTestSet L) (unitBallNu μ) (-1) c y₀ y₁ (frame_test_set_finite L)
      (le_of_pow_le_pow_left₀ four_ne_zero (val_nonneg2 _) (by rw [dyadic_scale_pow_of_mul_eq _ 4 1 (by norm_num), pow_one]; exact m1))
      (size_le_one _) (le_of_nu_le hRhoInv) (le_of_nu_le hHeight) (by rwa [mul_neg_one, norm_neg]) g1 g2
      (le_of_nu_le (by rw [e, ← hNormPi, ← hc]; exact ad hStep.le (size_mul_le_left π s)))
    obtain ⟨o, b⟩ := Frame.exists_supports_of_adapted hΦ hL
    refine ⟨_, b, _, _, Frame.Good.reduction6 o h3, Frame.Good.reduction6 o h4, fun v => ?_⟩
    have hPhiLe := Φ.le v (tInUnitBall K (a 1) ^ 7)
    rw [ReductionSystem.T, ← map_pow]
    refine ((residue_eq_iff_sub_lt_one (Φ.le v s) (Valuation.map_add_le _ (base_indicator_mul_le_one hPhiLe (h3.le v)) (h4.le v))).2 ?_).trans
      ((residue_add5 (base_indicator_mul_le_one hPhiLe (h3.le v)) (h4.le v)).trans (congrArg (· + _) (residue_mul5 hPhiLe (h3.le v))))
    have hBoundLt := nu_lt_one_iff.1 (show nu2 K (a 1) (_ / ι c) < 1 by rw [nu_div_const, div_lt_one p0, ← hNormPi]; exact hStep) _ (Φ.ultrametric2 v)
    have hSubLt := Valuation.map_sub_lt _ (h5 v) hBoundLt
    rw [e, add_div, mul_div_cancel_left₀ _ c0] at hSubLt
    convert hSubLt using 2
    show (s : F) - (a 1 ^ 7 * y v + y' v) = _
    ring

end ArithmeticCore.GaussNorm
