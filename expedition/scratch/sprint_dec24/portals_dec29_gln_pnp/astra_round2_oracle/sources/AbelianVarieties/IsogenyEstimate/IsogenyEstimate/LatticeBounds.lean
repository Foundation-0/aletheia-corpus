import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeSizes
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.StripPhragmenLindelof
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

open IsogenyEstimate.TranscendenceArgument

def TorsionAbscissaComplexBound : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (Leg l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖xc T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

lemma det_ne {l : ℂ} (Λ : Lat l) : Λ.M.det ≠ 0 := by
  intro hd
  rw [Matrix.det_fin_two] at hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ)) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hM0, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₁ * this
  have e2 : ((-(Λ.M 1 0 : ℝ)) : ℂ) * Λ.L1.ω₁ + ((Λ.M 0 0 : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hM0, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₂ * this
  have i1 := LinearIndependent.pair_iff.mp Λ.L1.indep (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ))
    (by simpa [Complex.real_smul] using e1)
  have i2 := LinearIndependent.pair_iff.mp Λ.L1.indep (-(Λ.M 1 0 : ℝ)) (Λ.M 0 0 : ℝ)
    (by simpa [Complex.real_smul] using e2)
  have h00 : Λ.M 0 0 = 0 := by exact_mod_cast i2.2
  have h01 : Λ.M 0 1 = 0 := by have := i1.2; simp at this; exact_mod_cast this
  have hω := omega_one_ne_zero Λ.L1
  apply hω
  rw [Λ.hM0, h00, h01]
  simp

lemma N_pos {l : ℂ} (Λ : Lat l) : 0 < Λ.N := Int.natAbs_pos.mpr (det_ne Λ)

lemma N_real {l : ℂ} (Λ : Lat l) : (Λ.N : ℝ) = |(Λ.M.det : ℝ)| := by
  rw [Lat.N, Nat.cast_natAbs, Int.cast_abs]

lemma norm_omega_one_le_N_mul {l : ℂ} (Λ : Lat l) : ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖ := by
  have hmem : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ∈ Λ.L1.lattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨Λ.M 1 1, -Λ.M 0 1, ?_⟩
    rw [Λ.hM0, Λ.hM1, Matrix.det_fin_two]
    push_cast
    ring
  have hne : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast det_ne Λ) (omega_one_ne_zero Λ.L2)
  have := (A2a_holds Λ.L1 Λ.red1).2 _ hmem hne
  rw [norm_mul, Complex.norm_intCast, ← N_real] at this
  exact this

lemma not_mem_div (L : PeriodPair) (k : ℕ) (hk : 2 ≤ k) : L.ω₁ / k ∉ L.lattice := by
  intro h
  have h' : ((1 / k : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
    convert h using 1; push_cast; ring
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
  have hk' : ((1 / k : ℚ)).den = k := by
    rw [one_div, Rat.inv_natCast_den]; simp; omega
  omega

end IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

namespace IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

open IsogenyEstimate.TranscendenceArgument

lemma nonsingular_xL_yL_of_notMem_lattice (hU2 : U.U2) {l : ℂ} (Λ : Lat l) (z : ℂ) (hz : z ∉ Λ.L1.lattice) :
    (Leg l).toAffine.Nonsingular (U.xL Λ.L1 (a2 l) z) (U.yL Λ.L1 z) := by
  have hne : U.weierstrassParametrisation Λ.L1 (a2 l) (U.LatticeCubicCurve Λ.L1 (a2 l)) z ≠ 0 :=
    fun h => hz (((hU2 Λ.L1 (a2 l)).2.1 z).mp h)
  rw [← U.latticeCubicCurve_eq_leg Λ.L1 l Λ.legendre]
  unfold U.weierstrassParametrisation at hne
  split_ifs at hne with h
  · exact h.2
  · exact absurd rfl hne

lemma l_ne (hU2 : U.U2) (hU2d : U.U2d) {l : ℂ} (Λ : Lat l) : l ≠ 0 ∧ l ≠ 1 := by
  constructor
  · intro hl
    obtain ⟨z, hz, hzv⟩ := hU2d Λ.L1 (a2 l / 3)
    have h := nonsingular_xL_yL_of_notMem_lattice hU2 Λ z hz
    have hx : U.xL Λ.L1 (a2 l) z = 0 := by simp [U.xL, hzv]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [Leg, a2] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.yL Λ.L1 z ^ 2 = 0 := by linear_combination he
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro hl
    obtain ⟨z, hz, hzv⟩ := hU2d Λ.L1 (a2 l / 3 + 1)
    have h := nonsingular_xL_yL_of_notMem_lattice hU2 Λ z hz
    have hx : U.xL Λ.L1 (a2 l) z = 1 := by simp [U.xL, hzv]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [Leg, a2] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.yL Λ.L1 z ^ 2 = 0 := by linear_combination he
    have hy0 := pow_eq_zero_iff two_ne_zero |>.mp this
    rcases hy with hy | hy
    · norm_num at hy
    · exact hy hy0

end IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

namespace IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

open IsogenyEstimate.TranscendenceArgument

lemma tenth_closest (L : PeriodPair) (hL : Reduced L) :
    ∀ w ∈ L.lattice, ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
  intro w hw
  by_cases h0 : w = 0
  · simp [h0]
  · have hs := (A2a_holds L hL).2 w hw h0
    have h1 : ‖w‖ - ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le w _
    have h2 : ‖L.ω₁ / 10‖ = ‖L.ω₁‖ / 10 := by simp
    rw [h2] at h1 ⊢
    linarith [norm_nonneg L.ω₁]

lemma inv_norm_omega_one_sq_le (hC3 : TorsionAbscissaComplexBound) (hU2 : U.U2) (hU2d : U.U2d) {l : ℂ} (Λ : Lat l) :
    ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ := by
  obtain ⟨hl0, hl1⟩ := l_ne hU2 hU2d Λ
  set L := Λ.L1 with hLdef
  set z : ℂ := L.ω₁ / ((10 : ℕ) : ℂ) with hz
  have hzL : z ∉ L.lattice := not_mem_div L 10 (by norm_num)
  set P := U.weierstrassParametrisation L (a2 l) (U.LatticeCubicCurve L (a2 l)) z with hP
  have hker := (hU2 L (a2 l)).2.1
  have hP0 : P ≠ 0 := fun h => hzL ((hker z).mp h)
  have h10 : (10 : ℕ) • P = 0 := by
    let φ : ℂ →+ (U.LatticeCubicCurve L (a2 l)).toAffine.Point :=
      AddMonoidHom.mk' (U.weierstrassParametrisation L (a2 l) (U.LatticeCubicCurve L (a2 l))) (hU2 L (a2 l)).1
    have e : (10 : ℕ) • P = φ ((10 : ℕ) • z) := by rw [map_nsmul]; rfl
    rw [e]
    have ez : (10 : ℕ) • z = L.ω₁ := by
      rw [nsmul_eq_mul, hz]; field_simp
    rw [ez]
    exact (hker L.ω₁).mpr L.ω₁_mem_lattice
  have hxP : xc P = U.xL L (a2 l) z := by
    have hP0' := hP0
    simp only [hP, U.weierstrassParametrisation] at hP0' ⊢
    split_ifs at hP0' ⊢ with h
    · rfl
    · exact absurd rfl hP0'
  have hC3' : ∀ (T : (U.LatticeCubicCurve L (a2 l)).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖xc T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ := by
    rw [U.latticeCubicCurve_eq_leg L l Λ.legendre]; exact hC3 l hl0 hl1
  have hx := hC3' P 10 (by norm_num) h10 hP0
  rw [hxP] at hx
  have hz10 : z = L.ω₁ / 10 := by rw [hz]; norm_num
  have hA := (A2c_holds L Λ.red1 z (by rw [hz10]; exact div_ne_zero (omega_one_ne_zero L) (by norm_num))
    (by rw [hz10]; exact tenth_closest L Λ.red1)).2.2
  have ha : ‖z / L.ω₁‖ = 1 / 10 := by
    have e : L.ω₁ / 10 / L.ω₁ = 1 / 10 := by field_simp [omega_one_ne_zero L]
    rw [hz10, e]; norm_num
  rw [ha] at hA
  have hmax : max (1 / 10 : ℝ) ((1 / 10) ^ 2) = 1 / 10 := by norm_num
  rw [hmax] at hA
  have hω0 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (omega_one_ne_zero L)
  set q := ‖L.ω₁‖⁻¹ ^ 2 with hq
  have hinv : ‖1 / z ^ 2‖ = 100 * q := by
    rw [hz10, hq, norm_div, norm_one, norm_pow, norm_div]
    simp only [Complex.norm_ofNat]
    field_simp
    norm_num
  have hwp : PeriodPair.weierstrassP L z = U.xL L (a2 l) z + a2 l / 3 := by
    simp [U.xL]
  have ha2 : ‖a2 l / 3‖ ≤ (1 + ‖l‖) / 3 := by
    rw [norm_div, Complex.norm_ofNat, a2, norm_neg]
    gcongr
    exact (norm_add_le _ _).trans (by simp)
  have tri : ‖1 / z ^ 2‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖PeriodPair.weierstrassP L z‖ := by
    have := norm_sub_le (PeriodPair.weierstrassP L z) (PeriodPair.weierstrassP L z - 1 / z ^ 2)
    rw [sub_sub_cancel] at this
    linarith
  have hwpn : ‖PeriodPair.weierstrassP L z‖ ≤ ‖U.xL L (a2 l) z‖ + ‖a2 l / 3‖ := by
    rw [hwp]; exact norm_add_le _ _
  have hm1 : 1 ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  rw [hinv] at tri
  have hq0 : 0 ≤ q := by positivity
  norm_num at hx
  nlinarith

end IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

theorem PeriodLatticeBounds.A2d_core (hC3 : TorsionAbscissaComplexBound) (hU2 : U.U2) (hU2d : U.U2d) : IsogenyEstimate.TranscendenceArgument.A.PeriodLowerBound := fun _ Λ =>
  ⟨inv_norm_omega_one_sq_le hC3 hU2 hU2d Λ, norm_omega_one_le_N_mul Λ⟩

end IsogenyEstimate.TranscendenceArgument

namespace IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

open IsogenyEstimate.TranscendenceArgument NumberField

lemma max_le_exp_posLog (t : ℝ) : max 1 t ≤ Real.exp t.posLog := by
  rcases le_or_gt t 1 with h | h
  · rw [max_eq_left h]; exact Real.one_le_exp Real.posLog_nonneg
  · rw [max_eq_right h.le]
    have h1 : Real.log t ≤ t.posLog := by simp [Real.posLog_def]
    calc t = Real.exp (Real.log t) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp t.posLog := Real.exp_le_exp.mpr h1

lemma max_le_exp_ht {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (x : K) :
    max 1 ‖ι x‖ ≤ Real.exp (Height.logHeight₁ x) := by
  refine (max_le_exp_posLog _).trans (Real.exp_le_exp.mpr ?_)
  rw [NumberField.logHeight₁_eq]
  set v := InfinitePlace.mk ι
  have hv : v x = ‖ι x‖ := InfinitePlace.apply ι x
  have h1 : (v.mult : ℝ) * (v x).posLog ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w x).posLog :=
    Finset.single_le_sum (f := fun w : InfinitePlace K => (w.mult : ℝ) * (w x).posLog)
      (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have h2 : 0 ≤ ∑ᶠ w : FinitePlace K, (w x).posLog := finsum_nonneg fun _ => Real.posLog_nonneg
  have h3 : (v x).posLog ≤ (v.mult : ℝ) * (v x).posLog :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  rw [← hv]
  linarith

lemma le_exp_of_sq (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ Real.exp (2 * t)) : a ≤ Real.exp t := by
  have e : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e] at h
  exact (pow_le_pow_iff_left₀ ha (Real.exp_pos t).le two_ne_zero).mp h

end IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

theorem PeriodLatticeBounds.A2e_core (hC3 : TorsionAbscissaComplexBound) (hU2 : U.U2) (hU2d : U.U2d) : IsogenyEstimate.TranscendenceArgument.A.A2e := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  obtain ⟨hl, _, _, hd, h46⟩ := H
  have hdpos : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hd1 : (1 : ℝ) ≤ Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := IsogenyEstimate.G.htBridge_hb1 K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast N_pos Λ
  have hlog6 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hh0 : h0 l1 Λ.N = 3 * hgt l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast h46
  have hm : max 1 ‖l‖ ≤ Real.exp (ℓ / 3000) := by
    rw [← hl]
    refine (max_le_exp_ht ι l1).trans (Real.exp_le_exp.mpr ?_)
    rw [hb]
    have hg0 : 0 ≤ hgt l1 := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith
  have hNle : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    have h6 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by
      have hg0 : 0 ≤ hgt l1 := by
        by_contra hc; push Not at hc; nlinarith
      nlinarith
    calc (Λ.N : ℝ) ≤ 6 * Λ.N := by linarith
      _ = Real.exp (Real.log (6 * (Λ.N : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (ℓ / 26000) := Real.exp_le_exp.mpr h6
  have hA := inv_norm_omega_one_sq_le hC3 hU2 hU2d Λ
  have hω0 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (omega_one_ne_zero Λ.L1)
  have hω0' : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (omega_one_ne_zero Λ.L2)
  have h21 : (21 : ℝ) ≤ Real.exp (ℓ / 100) := by
    have := Real.add_one_le_exp (ℓ / 100); linarith
  have hq1 : ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 100) * Real.exp (ℓ / 3000) :=
    hA.trans (mul_le_mul h21 hm (by positivity) (by positivity))
  have hN := norm_omega_one_le_N_mul Λ
  have hinv : ‖Λ.L2.ω₁‖⁻¹ ≤ Λ.N * ‖Λ.L1.ω₁‖⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hω0', mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hω0]
    linarith
  refine ⟨le_exp_of_sq _ _ (by positivity) ?_, le_exp_of_sq _ _ (by positivity) ?_⟩
  · refine hq1.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · have hs : ‖Λ.L2.ω₁‖⁻¹ ^ 2 ≤ (Λ.N : ℝ) ^ 2 * ‖Λ.L1.ω₁‖⁻¹ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
    have hN2 : (Λ.N : ℝ) ^ 2 ≤ Real.exp (ℓ / 26000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hNle 2
    refine hs.trans ((mul_le_mul hN2 hq1 (by positivity) (by positivity)).trans ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

end IsogenyEstimate.TranscendenceArgument

namespace IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

open IsogenyEstimate.TranscendenceArgument NumberField

lemma closest (L : PeriodPair) (z : ℂ) :
    ∃ w0 ∈ L.lattice, ∀ w ∈ L.lattice, ‖z - w0‖ ≤ ‖z - w‖ := by
  obtain ⟨y, hy, hd⟩ := L.isClosed_lattice.exists_infDist_eq_dist
    ⟨0, L.lattice.zero_mem⟩ z
  refine ⟨y, hy, fun w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
  exact Metric.infDist_le_dist_of_mem hw

lemma wp_bound (L : PeriodPair) (hL : Reduced L) (z : ℂ)
    (hR : ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖z - w‖) :
    ‖PeriodPair.weierstrassP L z‖ ≤ (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 := by
  obtain ⟨w0, hw0, hmin⟩ := closest L z
  have hω0 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (omega_one_ne_zero L)
  set z' := z - w0
  have hper : PeriodPair.weierstrassP L z = PeriodPair.weierstrassP L z' :=
    (L.weierstrassP_sub_coe z ⟨w0, hw0⟩).symm
  have hz'n : ‖L.ω₁‖ ≤ ‖z'‖ := hR w0 hw0
  have hz' : z' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hω0 hz'n)
  have hcl : ∀ w ∈ L.lattice, ‖z'‖ ≤ ‖z' - w‖ := by
    intro w hw
    have := hmin (w0 + w) (L.lattice.add_mem hw0 hw)
    rw [show z - (w0 + w) = z' - w by simp [z']; ring] at this
    exact this
  obtain ⟨_, ha, hwp⟩ := A2c_holds L hL z' hz' hcl
  have hT : 1 ≤ ‖L.ω₂ / L.ω₁‖ := hL.2.2
  set a := ‖z' / L.ω₁‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hmax : max a (a ^ 2) ≤ ‖L.ω₂ / L.ω₁‖ ^ 2 := by
    apply max_le
    · nlinarith
    · exact pow_le_pow_left₀ ha0 ha 2
  have hinv : ‖1 / z' ^ 2‖ ≤ ‖L.ω₁‖⁻¹ ^ 2 := by
    rw [norm_div, norm_one, norm_pow, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hω0 hz'n) 2
  have hq : 0 ≤ ‖L.ω₁‖⁻¹ ^ 2 := by positivity
  have tri : ‖PeriodPair.weierstrassP L z'‖ ≤
      ‖PeriodPair.weierstrassP L z' - 1 / z' ^ 2‖ + ‖1 / z' ^ 2‖ := by
    have := norm_add_le (PeriodPair.weierstrassP L z' - 1 / z' ^ 2) (1 / z' ^ 2)
    rwa [sub_add_cancel] at this
  rw [hper]
  have h252 : 252 * max a (a ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 ≤
      252 * ‖L.ω₂ / L.ω₁‖ ^ 2 * ‖L.ω₁‖⁻¹ ^ 2 := by gcongr
  nlinarith

lemma half_int (n : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - n| := by
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith

lemma strip_dist (L : PeriodPair) (t : ℂ)
    (ht : |t.im| ≤ (L.ω₂ / L.ω₁).im / 4) (hy : 0 ≤ (L.ω₂ / L.ω₁).im) :
    ∀ w ∈ L.lattice, ‖L.ω₁‖ * ((L.ω₂ / L.ω₁).im / 4) ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ := by
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  have hω := omega_one_ne_zero L
  set τ := L.ω₂ / L.ω₁
  have e : L.ω₂ / 2 + t * L.ω₁ - (m * L.ω₁ + n * L.ω₂) =
      L.ω₁ * (t - m + (1 / 2 - n) * τ) := by
    simp only [τ]; field_simp; ring
  rw [e, norm_mul]
  gcongr
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have him : (t - m + (1 / 2 - n) * τ).im = t.im + ((1 / 2 : ℝ) - n) * τ.im := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [him]
  have h1 := half_int n
  have h2 : (1 / 2 : ℝ) * τ.im ≤ |((1 / 2 : ℝ) - n) * τ.im| := by
    rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul_of_nonneg_right h1 hy
  have h3 := abs_sub_abs_le_abs_sub (((1 / 2 : ℝ) - n) * τ.im) (-t.im)
  rw [abs_neg, sub_neg_eq_add, add_comm] at h3
  linarith

end IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

namespace IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

open IsogenyEstimate.TranscendenceArgument NumberField

lemma strip_half (L : PeriodPair) (hL : Reduced L) (hy : 4 ≤ (L.ω₂ / L.ω₁).im) :
    ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)‖ *
      Real.sinh (Real.pi * ((L.ω₂ / L.ω₁).im / 4)) ≤
      12 * (2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := by
  set y := (L.ω₂ / L.ω₁).im
  set M := 2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)
  set φ : ℂ → ℂ := fun t =>
    PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)
  have hω0 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (omega_one_ne_zero L)
  have hy0 : 0 ≤ y := by linarith
  have hfar : ∀ t : ℂ, |t.im| ≤ y / 4 → ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ :=
    fun t ht w hw => le_trans (by nlinarith) (strip_dist L t ht hy0 w hw)
  have hnot : ∀ t : ℂ, |t.im| ≤ y / 4 → L.ω₂ / 2 + t * L.ω₁ ∉ L.lattice := by
    intro t ht hmem
    have := hfar t ht _ hmem
    rw [sub_self, norm_zero] at this
    linarith
  have hbd : ∀ t : ℂ, |t.im| ≤ y / 4 →
      ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁)‖ ≤
        (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 :=
    fun t ht => wp_bound L hL _ (hfar t ht)
  have h0 : |(0 : ℂ).im| ≤ y / 4 := by simp; linarith
  have hdiff : DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ y / 4} := by
    intro t ht
    have hz := hnot t ht
    have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) (L.ω₂ / 2 + t * L.ω₁) :=
      (L.differentiableOn_weierstrassP _ hz).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have hc : DifferentiableAt ℂ (fun t : ℂ => L.ω₂ / 2 + t * L.ω₁) t := by fun_prop
    exact ((hd.comp t hc).sub (differentiableAt_const _)).differentiableWithinAt
  have hper : ∀ t : ℂ, |t.im| ≤ y / 4 → φ (t + 1) = φ t := by
    intro t _
    simp only [φ]
    have := L.weierstrassP_add_coe (L.ω₂ / 2 + t * L.ω₁) ⟨L.ω₁, L.ω₁_mem_lattice⟩
    rw [show L.ω₂ / 2 + (t + 1) * L.ω₁ = L.ω₂ / 2 + t * L.ω₁ + L.ω₁ by ring]
    rw [this]
  have hM : ∀ t : ℂ, |t.im| ≤ y / 4 → ‖φ t‖ ≤ M := by
    intro t ht
    simp only [φ, M]
    have h1 := hbd t ht
    have h2 := hbd 0 h0
    rw [zero_mul, add_zero] at h2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have hgrid : ∀ j : ℕ, j < 1 → ‖φ ((j : ℂ) / ((1 : ℕ) : ℂ))‖ ≤ 0 := by
    intro j hj
    have : j = 0 := by omega
    subst this
    simp [φ]
  have hmain := IsogenyEstimate.TranscendenceArgument.A1strip_holds φ (y / 4) M 0 1 odd_one (by norm_num; linarith) le_rfl
    (by simpa using hdiff) (by simpa using hper) (by simpa using hM) hgrid (1 / 2)
    (by simp)
  have hs : 0 < Real.sinh (Real.pi * (y / 4)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  simp only [Nat.cast_one, mul_one, mul_zero, zero_mul, add_zero, zero_add] at hmain
  rw [le_div_iff₀ hs] at hmain
  exact hmain

lemma half_root (L : PeriodPair) (c h : ℂ) (h2 : 2 * h ∈ L.lattice) (hh : h ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L h = 0 ∧
      Polynomial.eval (PeriodPair.weierstrassP L h - c / 3) (shiftedWeierstrassCubic L c) = 0 := by
  have hd : PeriodPair.derivWeierstrassP L h = 0 := by
    have e1 := L.derivWeierstrassP_neg h
    have e2 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
    rw [show h - 2 * h = -h by ring] at e2
    rw [e2] at e1
    linear_combination e1 / 2
  refine ⟨hd, ?_⟩
  have hsq := L.derivWeierstrassP_sq h hh
  rw [hd] at hsq
  simp only [shiftedWeierstrassCubic, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * hsq

lemma root_of_prod (ρ : Fin 3 → ℂ) (x : ℂ)
    (h : Polynomial.eval x (∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) = 0) :
    ∃ i, x = ρ i := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, hi⟩

lemma diff_root (L : PeriodPair) (c : ℂ) (hU2a : U.U2a) (ρ : Fin 3 → ℂ)
    (hcub : shiftedWeierstrassCubic L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) :
    ∃ i j, PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) -
      PeriodPair.weierstrassP L (L.ω₂ / 2) = ρ j - ρ i ∧ ρ j ≠ ρ i := by
  have hn2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hn3 : L.ω₂ / 2 + 1 / 2 * L.ω₁ ∉ L.lattice := by
    intro h
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert h using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this
  have hm2 : 2 * (L.ω₂ / 2) ∈ L.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
  have hm3 : 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) ∈ L.lattice := by
    rw [show 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) = L.ω₁ + L.ω₂ by ring]
    exact L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  obtain ⟨d2, r2⟩ := half_root L c _ hm2 hn2
  obtain ⟨d3, r3⟩ := half_root L c _ hm3 hn3
  rw [hcub] at r2 r3
  obtain ⟨i, hi⟩ := root_of_prod ρ _ r2
  obtain ⟨j, hj⟩ := root_of_prod ρ _ r3
  refine ⟨i, j, ?_, ?_⟩
  · rw [← hi, ← hj]; ring
  · intro hij
    have heq : PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) =
        PeriodPair.weierstrassP L (L.ω₂ / 2) := by
      have := hj.trans (hij.trans hi.symm)
      linear_combination this
    have := hU2a L _ _ hn3 hn2 heq (d3.trans d2.symm)
    rw [add_sub_cancel_left] at this
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert this using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this

lemma norm_ge_exp {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (δ : K) (hδ : δ ≠ 0) :
    Real.exp (-Height.logHeight₁ δ) ≤ ‖ι δ‖ := by
  have h := max_le_exp_ht ι δ⁻¹
  rw [Height.logHeight₁_inv, map_inv₀, norm_inv] at h
  have hpos : 0 < ‖ι δ‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hδ)
  have h2 : ‖ι δ‖⁻¹ ≤ Real.exp (Height.logHeight₁ δ) := (le_max_right _ _).trans h
  rw [Real.exp_neg]
  rw [inv_le_comm₀ hpos (Real.exp_pos _)] at h2
  exact h2

lemma big (y ℓ : ℝ) (hℓ : 46000 ≤ ℓ) (hy : ℓ - 1 ≤ y) :
    6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) < Real.sinh (Real.pi * (y / 4)) := by
  have hpi := Real.pi_gt_three
  have hy0 : 45999 ≤ y := by linarith
  set E := Real.exp (ℓ / 40)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith)
  have hF := Real.pow_div_factorial_le_exp (7 / 10 * y) (by linarith) 4
  norm_num [Nat.factorial] at hF
  have hx : ℓ / 40 + 7 / 10 * y ≤ Real.pi * (y / 4) := by nlinarith
  have hexp : E * Real.exp (7 / 10 * y) ≤ Real.exp (Real.pi * (y / 4)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hx
  have hneg : Real.exp (-(Real.pi * (y / 4))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ Real.pi * (y / 4) := by positivity
    linarith)
  rw [Real.sinh_eq]
  set P := (7 / 10 * y) ^ 4 / 24
  have hP : 12200 * (1 + y ^ 2) + 2 ≤ P := by
    simp only [P]
    have hy2 : 45999 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy0 2
    nlinarith
  have hEP : E * P ≤ E * Real.exp (7 / 10 * y) :=
    mul_le_mul_of_nonneg_left (by simpa [P] using hF) (by linarith)
  have hE2 := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ E)
  nlinarith

end IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

namespace IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

open IsogenyEstimate.TranscendenceArgument NumberField

lemma tau_le (L : PeriodPair) (hL : Reduced L) (hU2a : U.U2a) (c : ℂ) {K1 : Type} [Field K1]
    [NumberField K1] (ι : K1 →+* ℂ) (R : Fin 3 → K1) (B ℓ : ℝ)
    (hB : ∀ i, Height.logHeight₁ (R i) ≤ B)
    (hcub : shiftedWeierstrassCubic L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (R i))))
    (hℓ : 46000 ≤ ℓ) (hq : ‖L.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100))
    (hB' : 2 * B + (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 400) :
    ‖L.ω₂ / L.ω₁‖ ≤ ℓ := by
  by_contra hc
  push Not at hc
  obtain ⟨hy0, hre, hT⟩ := hL
  set τ := L.ω₂ / L.ω₁ with hτ
  set y := τ.im
  have hn2 : ‖τ‖ ^ 2 = τ.re ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre2 : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp hre).1 (abs_le.mp hre).2
    linarith
  have hl2 : ℓ ^ 2 < ‖τ‖ ^ 2 := pow_lt_pow_left₀ hc (by linarith) two_ne_zero
  have hyl : ℓ - 1 ≤ y := by
    have h : (ℓ - 1) ^ 2 ≤ y ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by linarith) hy0.le two_ne_zero).mp h
  have hy4 : 4 ≤ y := by linarith
  have hS := strip_half L ⟨hy0, hre, hT⟩ hy4
  obtain ⟨i, j, hd, hne⟩ := diff_root L c hU2a (fun k => ι (R k)) hcub
  rw [hd] at hS
  have hδ : R j - R i ≠ 0 := by
    intro h; apply hne; rw [sub_eq_zero.mp h]
  have hδn : ι (R j) - ι (R i) = ι (R j - R i) := by rw [map_sub]
  have hlow := norm_ge_exp ι _ hδ
  have hht : Height.logHeight₁ (R j - R i) ≤ ℓ / 400 := by
    have := Height.logHeight₁_sub_le (R j) (R i)
    rw [NumberField.totalWeight_eq_finrank] at this
    linarith [hB i, hB j]
  have hlow' : Real.exp (-(ℓ / 400)) ≤ ‖ι (R j) - ι (R i)‖ := by
    rw [hδn]; exact (Real.exp_le_exp.mpr (by linarith)).trans hlow
  set s := Real.sinh (Real.pi * (y / 4))
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have hq2 : ‖L.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 50) := by
    have e : Real.exp (ℓ / 50) = Real.exp (ℓ / 100) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) hq 2
  have hτ2 : ‖τ‖ ^ 2 ≤ 1 / 4 + y ^ 2 := by linarith
  have h1 : Real.exp (-(ℓ / 400)) * s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by
    calc Real.exp (-(ℓ / 400)) * s ≤ ‖ι (R j) - ι (R i)‖ * s :=
          mul_le_mul_of_nonneg_right hlow' hs.le
      _ ≤ 12 * (2 * ((1 + 252 * ‖τ‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := hS
      _ ≤ 12 * (2 * ((1 + 252 * (1 / 4 + y ^ 2)) * Real.exp (ℓ / 50))) := by gcongr
      _ = 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by ring
  have h2 : s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) * Real.exp (ℓ / 400) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ℓ / 400)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  have h3 : Real.exp (ℓ / 50) * Real.exp (ℓ / 400) ≤ Real.exp (ℓ / 40) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : s ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
    have hE := Real.exp_pos (ℓ / 40)
    calc s ≤ 24 * (64 + 252 * y ^ 2) * (Real.exp (ℓ / 50) * Real.exp (ℓ / 400)) := by linarith
      _ ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 40) := by gcongr
      _ ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
        have : 24 * (64 + 252 * y ^ 2) ≤ 6100 * (1 + y ^ 2) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hE.le
  have := big y ℓ hℓ hyl
  linarith

lemma logHeight_hvec_apply_le {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (k : Fin 9) :
    Height.logHeight₁ (hvec l1 r k) ≤ Height.logHeight (hvec l1 r) := by
  rw [Height.logHeight₁_eq_logHeight]
  have h := Height.logHeight_comp_le (![k, 0] : Fin 2 → Fin 9) (hvec l1 r)
  convert h using 2
  funext j
  fin_cases j <;> rfl

lemma r_le {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (i : Fin 3) :
    Height.logHeight₁ (r i) ≤ Height.logHeight (hvec l1 r) := by
  fin_cases i
  · exact logHeight_hvec_apply_le l1 r 6
  · exact logHeight_hvec_apply_le l1 r 7
  · exact logHeight_hvec_apply_le l1 r 8

end IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds NumberField

theorem PeriodLatticeBounds.A2f_core (hC3 : TorsionAbscissaComplexBound) (hU2 : U.U2) (hU2d : U.U2d) (hU2a : U.U2a) : IsogenyEstimate.TranscendenceArgument.A.A2f := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have he := PeriodLatticeBounds.A2e_core hC3 hU2 hU2d l Λ ℓ K1 ι l1 r H
  obtain ⟨hl, hg, hh, hd, h46⟩ := H
  have hdpos : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := IsogenyEstimate.G.htBridge_hb1 K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hg0 : 0 ≤ hgt l1 := by
    by_contra hc; push Not at hc; nlinarith
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast N_pos Λ
  have hlog6 : 1 ≤ Real.log (6 * (Λ.N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hh0 : h0 l1 Λ.N = 3 * hgt l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast h46
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hd1 : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 26000 := by
    have : 26 * (Module.finrank ℚ K1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N := by
      rw [hh0]; nlinarith
    have h' : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ Module.finrank ℚ K1 :=
      mul_le_of_le_one_right hdpos.le hlog2
    nlinarith
  constructor
  ·
    refine tau_le Λ.L1 Λ.red1 hU2a (a2 l) ι ![0, 1, l1] (Height.logHeight₁ l1) ℓ ?_ ?_ hℓ he.1 ?_
    · intro i
      fin_cases i <;> simp [Height.logHeight₁_zero, Height.logHeight₁_one, hlh]
    · rw [Λ.legendre]
      simp [Fin.prod_univ_three, f, hl, mul_assoc]
    · rw [hb]
      have : (Module.finrank ℚ K1 : ℝ) * hgt l1 ≤ (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N / 3 := by
        rw [hh0]; nlinarith
      nlinarith
  ·
    have hc2 : shiftedWeierstrassCubic Λ.L2 (a2 l) = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) := by
      rw [← hg]; simp [Lat.fc, Lat.blk]
    refine tau_le Λ.L2 Λ.red2 hU2a (a2 l) ι r (Height.logHeight (hvec l1 r)) ℓ (r_le l1 r) hc2
      hℓ he.2 ?_
    have hv : Height.logHeight (hvec l1 r) ≤ (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N := by
      rw [div_le_iff₀ hdpos] at hh; linarith
    nlinarith

theorem PeriodLatticeBounds.A2g_from (hf : IsogenyEstimate.TranscendenceArgument.A.A2f) : IsogenyEstimate.TranscendenceArgument.A.A2g := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have hτ := (hf l Λ ℓ K1 ι l1 r H).1
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h46
  have hN := norm_omega_one_le_N_mul Λ
  have hN0 : (0 : ℝ) ≤ Λ.N := Nat.cast_nonneg _
  have hω0' : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (omega_one_ne_zero Λ.L2)
  have hω0 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (omega_one_ne_zero Λ.L1)
  have hA := (A2a_holds Λ.L2 Λ.red2).1
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    linarith
  have hω2 : ‖Λ.L1.ω₂‖ ≤ ℓ * (Λ.N * ‖Λ.L2.ω₁‖) := by
    have e : Λ.L1.ω₂ = Λ.L1.ω₁ * (Λ.L1.ω₂ / Λ.L1.ω₁) := by field_simp [omega_one_ne_zero Λ.L1]
    rw [e, norm_mul]
    nlinarith [norm_nonneg (Λ.L1.ω₂ / Λ.L1.ω₁)]
  have row : ∀ (a b : ℤ) (Bd : ℝ), ‖(a : ℂ) * Λ.L2.ω₁ + (b : ℂ) * Λ.L2.ω₂‖ ≤ Bd * ‖Λ.L2.ω₁‖ →
      Bd ≤ Λ.N * ℓ → |(a : ℝ)| ≤ 2 * Λ.N * ℓ ∧ |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
    intro a b Bd h hB
    have h1 := (hA a b).trans h
    have h2 : Real.sqrt 3 / 2 * max |(a : ℝ)| |(b : ℝ)| ≤ Bd :=
      le_of_mul_le_mul_right h1 hω0'
    have h3 : max |(a : ℝ)| |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
      have hm : 0 ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_left (abs_nonneg _)
      nlinarith
    exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩
  have r0 := row (Λ.M 0 0) (Λ.M 0 1) Λ.N (by rw [← Λ.hM0]; exact hN) (by nlinarith)
  have r1 := row (Λ.M 1 0) (Λ.M 1 1) (ℓ * Λ.N) (by rw [← Λ.hM1]; linarith)
    (by rw [mul_comm])
  intro i j
  fin_cases i <;> fin_cases j
  · exact r0.1
  · exact r0.2
  · exact r1.1
  · exact r1.2

end IsogenyEstimate.TranscendenceArgument

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

theorem A2d_of (hC3 : TorsionAbscissaComplexBound) : IsogenyEstimate.TranscendenceArgument.A.PeriodLowerBound := A2d_core hC3 U2_holds weierstrassP_surjective_off_lattice

theorem A2e_of (hC3 : TorsionAbscissaComplexBound) : IsogenyEstimate.TranscendenceArgument.A.A2e := A2e_core hC3 U2_holds weierstrassP_surjective_off_lattice

theorem A2f_of (hC3 : TorsionAbscissaComplexBound) : IsogenyEstimate.TranscendenceArgument.A.A2f := A2f_core hC3 U2_holds weierstrassP_surjective_off_lattice sub_mem_lattice_of_weierstrassP_eq

theorem A2g_of (hC3 : TorsionAbscissaComplexBound) : IsogenyEstimate.TranscendenceArgument.A.A2g := A2g_from (A2f_of hC3)

end IsogenyEstimate.TranscendenceArgument
