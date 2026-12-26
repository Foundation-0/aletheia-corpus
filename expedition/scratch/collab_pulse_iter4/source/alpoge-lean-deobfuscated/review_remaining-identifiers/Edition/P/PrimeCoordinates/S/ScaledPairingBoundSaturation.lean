/- Reading edition
Defines scaled pairing bounds and saturated pairs of equivariant filtration pairs. It
combines extremal witness estimates to push the admissible scale θ upward until the full
order relation between the pair holds.
-/

module

public import P.PrimeCoordinates.S.SharpDegreeWitnessExistence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {G P Q R Y : EquivariantFiltrationPair a}
theorem exists_nnrat_between {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast x.2.trans h₁.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [show (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) from
      map_nnratCast NNReal.toRealHom _, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]
  refine ⟨q.toNNRat, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, e] <;> assumption
def ScaledPairingBound (P R : EquivariantFiltrationPair a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : EquivariantFiltrationPair a) (c : ℝ≥0), Le G (c • R) → Compatible3 P G → θ * pairing4 P G ≤ σ * pairing4 R G
theorem ScaledPairingBound.mono {θ σ θ' σ' : ℝ≥0} (h : ScaledPairingBound P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') :
    ScaledPairingBound P R θ' σ' := by
  intro G c hG hPG
  nlinarith [h G c hG hPG, hPG.compat_pairing_nonneg, (compatible_of_le_smul hG).symm.compat_pairing_nonneg,
    NNReal.coe_le_coe.2 hθ, NNReal.coe_le_coe.2 hσ]
def IsSaturated2 (P R : EquivariantFiltrationPair a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : EquivariantFiltrationPair a,
    IsCompatibleSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ IsExtremalWitness Y Q ∧ Compatible3 P Q ∧ Compatible3 R Q
variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM
theorem scaled_pairing_bound_of_extremals (hR : R.IsExtremal) (hP : P.IsExtremal) (h : Compatible3 P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : ScaledPairingBound P R θ σ := by
  intro G c hG hPG
  have hGSymm := (compatible_of_le_smul hG).symm
  have ha := pairing_le_scaled_cross_pairing hM hR hP h hG
  have hT := cross_pairing_triangle (A := (θ * 2) • P) (B := (2 : ℝ≥0) • R) (C := (θ * ((p : ℝ≥0) + 1)) • R)
    (h.smul _ _) (R.compatible_refl.smul _ _) (h.smul _ _) G
  have e : crossPairing (θ • (2 : ℝ≥0) • P) ((2 : ℝ≥0) • R) G = 2 * crossPairing (θ • P) R G := by
    rw [EquivariantFiltrationPair.smul_smul2, mul_comm, ← EquivariantFiltrationPair.smul_smul2, cross_pairing_smul_both]; norm_num
  rw [← EquivariantFiltrationPair.smul_smul2 θ, ← EquivariantFiltrationPair.smul_smul2 θ, cross_pairing_smul_both, e, crossPairing_comm (θ • P),
    cross_pairing_eq_of_le hle (compatible_smul_left hPG θ) hGSymm, pairing_smul_left,
    EquivariantFiltrationPair.smul_smul2 θ, cross_pairing_same_ray hGSymm] at hT
  have hThetaSigmaNonneg : (θ : ℝ) ≤ σ := h₁
  have h2 : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
  have hmul := mul_le_mul_of_nonneg_left ha θ.2
  push_cast at hT hmul
  rcases le_total (2 : ℝ) (θ * (p + 1)) with hk | hk
  · rw [abs_of_nonpos (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right hThetaSigmaNonneg hGSymm.compat_pairing_nonneg, hPG.compat_pairing_nonneg]
  · rw [abs_of_nonneg (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h2 hGSymm.compat_pairing_nonneg, hPG.compat_pairing_nonneg]
theorem witness_pairing_difference_le {ε θ σ t : ℝ≥0} (h : Compatible3 P R) (hle : Le (θ • P) R) (hd : ScaledPairingBound P R θ σ)
    (hY : IsCompatibleSum ((ε * θ) • P) (t • R) Y) (hQ : IsExtremalWitness Y Q) (hPQ : Compatible3 P Q) (hAnalytic23 : Compatible3 R Q) :
    θ * (pairing4 Q P - pairing4 Y P) ≤ σ * (pairing4 Q R - pairing4 Y R) := by
  have hCompat30 := add_le_two_pow hY (is_sum_smul_add R ε t) (by rw [← EquivariantFiltrationPair.smul_smul2]; exact hle.smul ε)
  have hCompatible6 := hY.realizations_compatible (compatible_smul_left P.compatible_refl _) (compatible_smul_left h.symm _)
  have hCompatible := compatible_of_le_smul hCompat30
  obtain ⟨⟨G, hG⟩, hLe⟩ := IsExtremalWitness.le hM hQ
  have hCompatRight := hG.compatible_right_of_sum hCompatible hAnalytic23.symm
  have hCompatPrime := hG.compatible_right_of_sum hCompatible6 hPQ.symm
  have hGLeScaled : Le G (((p : ℝ≥0) * (ε + t)) • R) := by
    rw [← EquivariantFiltrationPair.smul_smul2]
    exact ((left_le_sum hG.symm).trans hLe (compatible_smul_right hG.1.symm _)).trans (hCompat30.smul _)
      (compatible_smul_right (compatible_smul_right hCompatRight _) _)
  have hD := hd G _ hGLeScaled hCompatPrime.symm
  rw [hG.pairing4 hCompatible6 hCompatPrime, hG.pairing4 hCompatible hCompatRight, pairing_comm2 G P, pairing_comm2 G R]
  simpa using hD
theorem cross_pairing_le_with_error {ε θ σ t : ℝ≥0} (hR : R.IsExtremal) (h : Compatible3 P R) (hle : Le (θ • P) R)
    (hd : ScaledPairingBound P R θ σ) (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : IsCompatibleSum ((ε * θ) • P) (t • R) Y)
    (hQ : IsExtremalWitness Y Q) (hPQ : Compatible3 P Q) (hAnalytic23 : Compatible3 R Q) :
    2 * (p - 1) * crossPairing (θ • P) (σ • R) R ≤ (p - 1) * (σ * pairing4 R R - θ * pairing4 P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * pairing4 R R - 2 * σ * θ * pairing4 P R + θ ^ 2 * pairing4 P P)) := by
  have hSmulCompatible := compatible_smul_left h (ε * θ)
  have hCompatRSmul := compatible_smul_left R.compatible_refl t
  have hPP' := compatible_smul_left P.compatible_refl (ε * θ)
  have hCompatSymmSmul := compatible_smul_left h.symm t
  have hCompat30 := hY.realizations_compatible hSmulCompatible hCompatRSmul
  have hCompatible6 := hY.realizations_compatible hPP' hCompatSymmSmul
  have iR := hY.pairing4 hSmulCompatible hCompatRSmul
  have hPairing := hY.pairing4 hPP' hCompatSymmSmul
  have hPairingQ := hY.pairing4 (compatible_smul_left hPQ _) (compatible_smul_left hAnalytic23 _)
  have iY := hY.pairing4 (compatible_smul_left hCompatible6.symm _) (compatible_smul_left hCompat30.symm _)
  simp only [pairing_smul_left] at iR hPairing hPairingQ iY
  rw [pairing_comm2 R P] at hPairing
  rw [pairing_comm2 P Q, pairing_comm2 R Q] at hPairingQ
  rw [pairing_comm2 P Y, hPairing, pairing_comm2 R Y, iR] at iY
  have hD := witness_pairing_difference_le hM h hle hd hY hQ hPQ hAnalytic23
  have hb := norm_sq_le_of_extremal hR hCompat30
  rw [mul_pow, dist_coordinate_sq_eq_pairing hCompat30, hQ.eq, scaled_coordinate_dist_sq hQ.compat] at hb
  have hRS : R.S ^ 2 ≤ scaledInftyDist R Q ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) (S_le_scaled_coordinate_dist hM R hQ.hPreservesExtremal2) 2
  rw [scaled_coordinate_dist_sq hAnalytic23, pairing_comm2 R Q] at hRS
  simp only [← pairing_self] at hb hRS
  have hSplitR : IsCompatibleSum ((ε * σ) • R) (t • R) R := by
    simpa only [ht, EquivariantFiltrationPair.one_smul3] using is_sum_smul_add R (ε * σ) t
  have hN : crossPairing Y R R = ε * crossPairing (θ • P) (σ • R) R := by
    rw [crossPairing_sumCertificate hY hSplitR (h.smul _ _), ← EquivariantFiltrationPair.smul_smul2, ← EquivariantFiltrationPair.smul_smul2, cross_pairing_smul_both]
  rw [hN] at hb
  have ht' : (t : ℝ) = 1 - ε * σ := by rw [← NNReal.coe_one, ← ht]; push_cast; ring
  push_cast at iR hPairing hPairingQ iY hD hb
  rw [ht'] at iR hPairing hPairingQ iY
  rw [iR, hPairing] at hD
  rw [iR, hPairingQ, iY] at hb
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (p + 1) * ε)
  nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (p + 1) * ε), hb, hRS]
theorem smul_le_smul_of_rational_bound {θ σ : ℚ≥0} (hR : R.IsExtremal) (h : Compatible3 P R) (sat : IsSaturated2 P R)
    (hle : Le ((θ : ℝ≥0) • P) R) (hd : ScaledPairingBound P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  set C : ℝ := (2 + (p + 1) / 2) * ((σ : ℝ≥0) ^ 2 * pairing4 R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * pairing4 P R +
    (θ : ℝ≥0) ^ 2 * pairing4 P P)
  have key : ∀ ε : ℚ≥0, 0 < ε → ε * σ ≤ 1 → 2 * (p - 1) * crossPairing ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * pairing4 R R - (θ : ℝ≥0) * pairing4 P R) + (ε : ℝ≥0) * C := by
    intro ε hε hEpsBound
    obtain ⟨Y, Q, hY, hQ, hPQ, hAnalytic23⟩ := sat (ε * θ) (1 - ε * σ)
    rw [NNRat.cast_mul] at hY
    refine cross_pairing_le_with_error hM hR h hle hd (by exact_mod_cast hε) ?_ hY hQ hPQ hAnalytic23
    rw [← NNRat.cast_mul, ← NNRat.cast_add, add_tsub_cancel_of_le hEpsBound, NNRat.cast_one]
  have hp : (1 : ℝ) ≤ p - 1 := by
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le]
  have hlim : 2 * (p - 1) * crossPairing ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * pairing4 R R - (θ : ℝ≥0) * pairing4 P R) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (σ : ℝ) (|C| / δ))
    have hSigmaLtN : (σ : ℝ) < n := (le_max_left _ _).trans_lt hn
    have hNPos : (0 : ℝ) < n := (σ.cast_nonneg).trans_lt hSigmaLtN
    have hk := key (1 / n) (one_div_pos.2 (by exact_mod_cast hNPos)) (by
      rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast hNPos), mul_one]; exact_mod_cast hSigmaLtN.le)
    have hInvMulLe : (((1 / n : ℚ≥0) : ℝ≥0) : ℝ) * C ≤ |C| / n := by
      push_cast; rw [one_div_mul_eq_div]; gcongr; exact le_abs_self C
    have h3 : |C| / n < δ := by
      rw [div_lt_iff₀ hNPos]; linarith [(div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)]
    linarith
  refine le_of_cross_pairing_bound_at_upper hle (h.smul _ _) (compatible_smul_left R.compatible_refl _) ?_
  rw [crossPairing_comm, pairing_smul_left, pairing_smul_left]
  nlinarith
theorem exists_improved_parameters (hR : R.IsExtremal) (hP : P.IsExtremal) (h : Compatible3 P R) (sat : IsSaturated2 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hThetaCondition : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h2 : 2 - p * θ < 1 := by
    rcases le_total ((p : ℝ≥0) * θ) 2 with h' | h'
    · rw [tsub_lt_iff_right h', show (2 : ℝ≥0) = 1 + 1 by norm_num]; exact add_lt_add_right hθ 1
    · rw [tsub_eq_zero_of_le h']; exact zero_lt_one
  obtain ⟨σ, hMaxLtSigma, hSigmaLt⟩ := exists_nnrat_between (max_lt hThetaCondition h2)
  have hThetaPos : 0 < θ := pos_of_ne_zero fun h0 => by simp [h0] at hθ
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_nnrat_between (mul_lt_of_lt_one_left hThetaPos hSigmaLt : (σ : ℝ≥0) * θ < θ)
  have hThetaSigmaNonneg : θ ≤ σ := (le_max_left _ _).trans hMaxLtSigma.le
  have hd := (scaled_pairing_bound_of_extremals hM hR hP h hle hThetaSigmaNonneg
    (tsub_le_iff_right.1 ((le_max_right _ _).trans hMaxLtSigma.le))).mono hτ₂.le le_rfl
  have hMain := smul_le_smul_of_rational_bound hM hR h sat ((le_smul P hτ₂.le).trans hle (compatible_smul_left h _)) hd
  have hSigmaNeZero : (σ : ℝ≥0) ≠ 0 := (hThetaPos.trans_le hThetaSigmaNonneg).ne'
  refine ⟨(σ : ℝ≥0)⁻¹ * τ, ?_, ?_⟩
  · rwa [gt_iff_lt, lt_inv_mul_iff₀ (pos_iff_ne_zero.2 hSigmaNeZero)]
  · simpa only [EquivariantFiltrationPair.smul_smul2, inv_smul_smul2 hSigmaNeZero] using hMain.smul (σ : ℝ≥0)⁻¹
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem smul_le_of_tendsto (h : Compatible3 P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R :=
  Le.of_tendsto hle (fun _ _ => P.compatible_refl.smul _ _) (fun _ _ => compatible_smul_left h _)
    (fun _ _ => R.compatible_refl)
    ⟨(MetricCone.continuous_smul2.tendsto (θ, P.f 0)).comp (hu.prodMk_nhds tendsto_const_nhds),
      (MetricCone.continuous_smul2.tendsto (θ, P.h 0)).comp (hu.prodMk_nhds tendsto_const_nhds)⟩
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem le_of_smul_le_of_saturated_extremals (hR : R.IsExtremal) (hP : P.IsExtremal) (h : Compatible3 P R) (sat : IsSaturated2 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (by simpa only [EquivariantFiltrationPair.one_smul3] using le_smul P h1 : Le P (θ • P)).trans hle h
  set S : Set ℝ≥0 := {x | θ ≤ x ∧ x ≤ 1 ∧ Le (x • P) R}
  have hS : IsClosed S := IsSeqClosed.isClosed fun {u x} hu hx =>
    ⟨ge_of_tendsto' hx fun n => (hu n).1, le_of_tendsto' hx fun n => (hu n).2.1,
      smul_le_of_tendsto h hx fun n => (hu n).2.2⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
  obtain ⟨hT₁, hT₂, hT₃⟩ := hS.csSup_mem ⟨θ, le_rfl, h1.le, hle⟩ hbdd
  rcases hT₂.lt_or_eq with hT | hT
  · obtain ⟨θ', hThetaCondition, hle'⟩ := exists_improved_parameters hM hR hP h sat (hθ.trans_le (by gcongr)) hT hT₃
    exact absurd (le_csSup hbdd ⟨le_min (hT₁.trans hThetaCondition.le) h1.le, min_le_right _ _,
      (le_smul P (min_le_left _ _)).trans hle' (compatible_smul_left h _)⟩) (lt_min hThetaCondition hT).not_ge
  · simpa only [hT, EquivariantFiltrationPair.one_smul3] using hT₃

end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
