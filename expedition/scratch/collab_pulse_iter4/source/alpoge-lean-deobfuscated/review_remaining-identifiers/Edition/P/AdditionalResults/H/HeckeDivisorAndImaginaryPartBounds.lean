/- Reading edition
Proves divisor-count bounds N^ε, imaginary-part and norm bounds for points related by
bounded integer matrices under Möbius action, and counts divisor pairs to bound weighted
sums over coordinate covers.
-/

import Mathlib
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.U.UltrafilterPointFamilyFramework
import P.AdditionalResults.T.TowerArgumentStatementInterfaces
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit
import P.AdditionalResults.H.HeckeIncidenceCountingFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.GL.HeckeDivisorBounds

noncomputable section

open Filter Topology ModularFiniteness.F ModularFiniteness.GL

def GaloisTransferData (ε : ℝ) : ℝ := 1 / (ε * Real.log 2) + 1

theorem one_le_reductionConst (ε : ℝ) (hε : 0 < ε) : 1 ≤ GaloisTransferData ε := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr (mul_pos hε hL)
  unfold GaloisTransferData
  linarith

theorem succ_le_const_mul_rpow_pow (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ GaloisTransferData ε * ((p : ℝ) ^ ε) ^ k := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEpsLogPos : 0 < ε * Real.log 2 := mul_pos hε hL
  have h2 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  have h3 : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
    have e : Real.log 2 * ε = ε * Real.log 2 := mul_comm _ _
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), e]
    linarith [Real.add_one_le_exp (ε * Real.log 2)]
  have h4 : (1 + ε * Real.log 2) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
    pow_le_pow_left₀ (by linarith) (h3.trans h2) k
  have h5 : 1 + (k : ℝ) * (ε * Real.log 2) ≤ (1 + ε * Real.log 2) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have h6 : (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = k := by
    field_simp
  have hB : 0 ≤ GaloisTransferData ε := (zero_le_one.trans (one_le_reductionConst ε hε))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h7 : 0 ≤ (k : ℝ) * (ε * Real.log 2) := mul_nonneg hk hEpsLogPos.le
  have hPowLe53 : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr hEpsLogPos
  calc ((k : ℝ) + 1) ≤ GaloisTransferData ε * (1 + (k : ℝ) * (ε * Real.log 2)) := by
        have e : GaloisTransferData ε * (1 + (k : ℝ) * (ε * Real.log 2)) =
            1 / (ε * Real.log 2) + (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) + 1 +
              (k : ℝ) * (ε * Real.log 2) := by
          unfold GaloisTransferData; ring
        rw [e, h6]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans h4) hB

theorem succ_le_ite_const_mul_rpow_pow (ε : ℝ) (hε : 0 < ε) (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ (if p < M then GaloisTransferData ε else 1) * ((p : ℝ) ^ ε) ^ k := by
  split_ifs with h
  · exact succ_le_const_mul_rpow_pow ε hε p hp k
  · rw [one_mul]
    have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (hM p (not_lt.mp h)) k)

theorem two_le_rpow_of_ceil_le (ε : ℝ) (hε : 0 < ε) :
    ∀ p : ℕ, ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  intro p hp
  have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hε.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  exact h2

theorem divisorBound_holds : ModularFiniteness.GL.DivisorBound := by
  intro ε hε
  refine ⟨GaloisTransferData ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊, fun N hN => ?_⟩
  have hM := two_le_rpow_of_ceil_le ε hε
  have hNNeZero2 : N ≠ 0 := by omega
  have hPrimeProd : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
    have h := Nat.prod_factorization_pow_eq_self hNNeZero2
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    exact h
  have hRpowProd : (N : ℝ) ^ ε = ∏ p ∈ N.primeFactors, (((p : ℝ) ^ ε) ^ (N.factorization p)) := by
    have e : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
      exact_mod_cast hPrimeProd.symm
    rw [e, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [Nat.card_divisors hNNeZero2, hRpowProd]
  push_cast
  calc ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ N.primeFactors,
          ((if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then GaloisTransferData ε else 1) * ((p : ℝ) ^ ε) ^ (N.factorization p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => succ_le_ite_const_mul_rpow_pow ε hε _ hM p (Nat.prime_of_mem_primeFactors hp).two_le _)
    _ = (∏ p ∈ N.primeFactors, (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then GaloisTransferData ε else 1)) *
          ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := Finset.prod_mul_distrib
    _ ≤ GaloisTransferData ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊ * ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => by positivity)
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply pow_le_pow_right₀ (one_le_reductionConst ε hε)
        calc (N.primeFactors.filter (fun p => p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
            ≤ (Finset.range ⌈(2 : ℝ) ^ (1 / ε)⌉₊).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := Finset.card_range _

open Classical in
def imThresholdSubdatum (D : GaussianFiltrationData) (T : ℕ → ℝ) (S : SetSequence D.n 0) (Ti : Finset (Fin D.n)) : SetSequence D.n 0 :=
  fun m => (S m).filter (fun x => ∀ i ∈ nonCentralizerFixedIndices D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

open Classical in
theorem heightPartition_holds : ModularFiniteness.GL.ExistsHeightPartition := by
  intro hP D T N S g hTGrowth hBase24 hSpecialLinear2
  obtain ⟨Ti, S', hsub, hImLarge2, hF⟩ := hP (X D.n 0) T hTGrowth.1 S (Finset (Fin D.n))
    (fun Ti => imThresholdSubdatum D T S Ti) hSpecialLinear2
    (Filter.Eventually.of_forall fun m x hx =>
      ⟨(nonCentralizerFixedIndices D).filter (fun i => 3 * T m ^ 2 < (x.1 i).im),
        Finset.mem_filter.mpr ⟨hx, fun i hi =>
          ⟨fun h => Finset.mem_filter.mpr ⟨hi, h⟩, fun h => (Finset.mem_filter.mp h).2⟩⟩⟩)
  refine ⟨S', Ti ∩ nonCentralizerFixedIndices D, hsub, hImLarge2, Finset.inter_subset_right,
    Filter.Eventually.of_forall fun m x hx i hi => ?_⟩
  have h0 : x ∈ imThresholdSubdatum D T S Ti m := hF m hx
  have h := (Finset.mem_filter.mp h0).2 i hi
  rw [h, Finset.mem_inter]
  exact ⟨fun h' => ⟨h', hi⟩, fun h' => h'.1⟩

theorem toR_apply {n : ℕ} (g : MatrixTuple n) (i : Fin n) (r s : Fin 2) :
    toR g i r s = ((g i r s : ℤ) : ℝ) := rfl

theorem det_toR {n : ℕ} (g : MatrixTuple n) (i : Fin n) : (toR g i).det = (((g i).det : ℤ) : ℝ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, toR_apply, toR_apply, toR_apply, toR_apply]
  push_cast
  ring

theorem im_mul_eq_det_mul_im {a b c d : ℝ} {z z' : ℂ}
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) :
    z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) = (a * d - b * c) * z'.im := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im] at h1 h2
  linear_combination (c * z'.im) * h1 - (c * z'.re + d) * h2

theorem four_fifths_le_im_of_fundamental {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : 4 / 5 ≤ z.im := by
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hn : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr : z.re * z.re ≤ 1 / 4 := by
    have h0 := abs_nonneg z.re
    have e2 : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self z.re
    nlinarith
  nlinarith

theorem sub_mul_le_two_sq {a b c d T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) :
    a * d - b * c ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg a).trans ha
  have h1 : a * d ≤ T * T :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hT)
  have h2 : -(b * c) ≤ T * T :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) hT)
  nlinarith

theorem int_cast_zero_or_one_le_sq (k : ℤ) : (k : ℝ) = 0 ∨ 1 ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with h | h
  · left
    simp [h]
  · right
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs h
    have h2 : (1 : ℤ) ≤ k ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
    exact_mod_cast h2

theorem lower_left_zero_of_large_im {a b c d T : ℝ} {z z' : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (hReLe5 : |z.re| ≤ 1 / 2)
    (hz2 : 1 ≤ ‖z‖) (hz3 : 0 < z.im) (hz' : 3 * T ^ 2 < z'.im)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : c = 0 := by
  rcases hci with h0 | h1
  · exact h0
  exfalso
  have hk := im_mul_eq_det_mul_im h
  have hy := four_fifths_le_im_of_fundamental hReLe5 hz2 hz3
  have hΔ := sub_mul_le_two_sq ha hb hc hd
  have hOneLeSq2 : 1 ≤ T ^ 2 := by nlinarith
  have hImPos9 : 0 < z'.im := by linarith
  have hWitness : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
  have h3 : z.im * z'.im ^ 2 ≤ 2 * T ^ 2 * z'.im := by
    have h4 : z.im * z'.im ^ 2 ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
    rw [hk] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hΔ hImPos9.le)
  have h4 : z.im * z'.im ≤ 2 * T ^ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hy hImPos9.le]

theorem im_le_of_fixed_point {a b c d T : ℝ} {z : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hc1 : 1 ≤ c ^ 2) (hz3 : 0 < z.im)
    (h : (a : ℂ) * z + (b : ℂ) = z * ((c : ℂ) * z + (d : ℂ))) : z.im ≤ 3 * T ^ 2 := by
  have hk := im_mul_eq_det_mul_im h
  have hΔ := sub_mul_le_two_sq ha hb hc hd
  rw [mul_comm (a * d - b * c)] at hk
  have h1 : (c * z.re + d) ^ 2 + (c * z.im) ^ 2 = a * d - b * c := mul_left_cancel₀ hz3.ne' hk
  have h2 : z.im ^ 2 ≤ (c * z.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z.im]
  have h3 : z.im ^ 2 ≤ 2 * T ^ 2 := by nlinarith [sq_nonneg (c * z.re + d)]
  have hOneLeSq2 : 1 ≤ T ^ 2 := by nlinarith
  nlinarith

theorem norm_le_pow_six_of_bounded_im {a b c d T : ℝ} {z z' : ℂ} (hT : 3 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (hdi : d = 0 ∨ 1 ≤ d ^ 2)
    (hDetPos5 : 0 < a * d - b * c) (hReLe5 : |z.re| ≤ 1 / 2) (hz3 : 0 < z.im) (hImLower : 4 / 5 ≤ z'.im)
    (hz' : z'.im ≤ 3 * T ^ 2)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : ‖z‖ ≤ T ^ 6 := by
  have hk := im_mul_eq_det_mul_im h
  have hΔ := sub_mul_le_two_sq ha hb hc hd
  have hOneLeSq2 : 1 ≤ T ^ 2 := by nlinarith
  have hy : z.im ≤ 6 * T ^ 4 := by
    rcases hci with h0 | h1
    · subst h0
      have hOneLeDSq : 1 ≤ d ^ 2 := by
        rcases hdi with h' | h'
        · subst h'
          simp at hDetPos5
        · exact h'
      have e : z.im * d ^ 2 = (a * d - b * 0) * z'.im := by rw [← hk]; ring
      have ha' : z.im ≤ z.im * d ^ 2 := by nlinarith
      have hb' : (a * d - b * 0) * z'.im ≤ 2 * T ^ 2 * z'.im :=
        mul_le_mul_of_nonneg_right hΔ (by linarith)
      have hc' : 2 * T ^ 2 * z'.im ≤ 2 * T ^ 2 * (3 * T ^ 2) :=
        mul_le_mul_of_nonneg_left hz' (by positivity)
      nlinarith
    · have hImPos9 : 0 < z'.im := by linarith
      have hWitness : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
      have h3 : z.im * z'.im ^ 2 ≤    2 * T ^ 2 * z'.im := by
        have h4 : z.im * z'.im ^ 2    ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
          mul_le_mul_of_nonneg_left   (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
        rw [hk] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right hΔ hImPos9.le)
      have h4 : z.im * z'.im ≤ 2 *    T ^ 2 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      have h5 : z.im * (4 / 5) ≤ z.im * z'.im := mul_le_mul_of_nonneg_left hImLower hz3.le
      nlinarith
  have hOneLeTFour : 1 ≤ T ^ 4 := by nlinarith
  have h6 : 9 * T ^ 4 ≤ T ^ 6 := by
    have e : T ^ 6 = T ^ 2 * T ^ 4 := by ring
    rw [e]
    have hNineLeTSq : 9 ≤ T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hNineLeTSq (by positivity : (0 : ℝ) ≤ T ^ 4)]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 / 2 + 6 * T ^ 4 := by rw [abs_of_pos hz3]; linarith
    _ ≤ T ^ 6 := by linarith

theorem triangularization_holds : ModularFiniteness.GL.TriangularizationStatement := by
  intro D T N S g Ti hTGrowth hTendsto17 hTi hOEventually
  filter_upwards [hTendsto17, hOEventually, hTGrowth.1.eventually_ge_atTop 3] with m hR hO h3 x hx i
  obtain ⟨⟨hb, hDetPos5, hBoundAux⟩, -⟩ := hR x hx
  have hOneLeTm : (1 : ℝ) ≤ T m := by linarith
  obtain ⟨hTailBound, hnm, hMapAux, hDeg, heq, -⟩ := hBoundAux.2 i
  obtain ⟨hContRestrict, hnm', hMapRestrict, -, heq', hAnalytic⟩ := hBoundAux.2 (D.a i)
  have hEntryBound : ∀ j r s, |toR (g m x) j r s| ≤ T m := by
    intro j r s
    rw [toR_apply]
    exact hb j r s
  have ci : ∀ j r s, toR (g m x) j r s = 0 ∨ 1 ≤ (toR (g m x) j r s) ^ 2 :=
    fun j r s => int_cast_zero_or_one_le_sq _
  rw [Matrix.det_fin_two] at hDeg
  constructor
  · intro hj
    have hj0 := hTi hj
    have hImLarge2 : 3 * T m ^ 2 < (x.1 (D.a i)).im := (hO x hx (D.a i) hj0).mpr hj
    have hc0 : toR (g m x) i 1 0 = 0 :=
      lower_left_zero_of_large_im hOneLeTm (hEntryBound i 0 0) (hEntryBound i 0 1) (hEntryBound i 1 0) (hEntryBound i 1 1) (ci i 1 0) hTailBound hnm hMapAux hImLarge2 heq
    have hEntryZero : g m x i 1 0 = 0 := by
      rw [toR_apply] at hc0
      exact_mod_cast hc0
    refine ⟨hEntryZero, ?_⟩
    have hd := hDetPos5 i
    rw [Matrix.det_fin_two, hEntryZero, mul_zero, sub_zero] at hd
    exact hd
  · intro hj
    have hle : (x.1 (D.a i)).im ≤ 3 * T m ^ 2 := by
      by_cases hj0 : D.a i ∈ nonCentralizerFixedIndices D
      · exact not_lt.mp (fun h => hj ((hO x hx (D.a i) hj0).mp h))
      · have hMem : D.a i ∈ D.fiberTranslationCentralizer := by
          by_contra hn
          exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.hIdem9 i, hn⟩)
        obtain ⟨hIdem9, hc⟩ := hAnalytic hMem
        rw [hIdem9] at heq'
        have hc1 : 1 ≤ (toR (g m x) (D.a i) 1 0) ^ 2 := (ci _ 1 0).resolve_left hc
        exact im_le_of_fixed_point hOneLeTm (hEntryBound _ 0 0) (hEntryBound _ 0 1) (hEntryBound _ 1 0) (hEntryBound _ 1 1) hc1 hMapRestrict heq'
    exact norm_le_pow_six_of_bounded_im h3 (hEntryBound i 0 0) (hEntryBound i 0 1) (hEntryBound i 1 0) (hEntryBound i 1 1) (ci i 1 0) (ci i 1 1)
      hDeg hTailBound hMapAux (four_fifths_le_im_of_fundamental hContRestrict hnm' hMapRestrict) hle heq

def signedDivisors (N : ℕ) : Finset ℤ :=
  N.divisors.image (fun d : ℕ => (d : ℤ)) ∪ N.divisors.image (fun d : ℕ => -(d : ℤ))

theorem card_signedDivisors_le (N : ℕ) : (signedDivisors N).card ≤ 2 * N.divisors.card := by
  unfold signedDivisors
  calc _ ≤ (N.divisors.image (fun d : ℕ => (d : ℤ))).card +
        (N.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
    _ ≤ N.divisors.card + N.divisors.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * N.divisors.card := by ring

theorem mem_signedDivisors_of_mul_eq {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : a ∈ signedDivisors N := by
  have hd : a.natAbs ∈ N.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hN⟩
    have h1 : a ∣ (N : ℤ) := ⟨b, h.symm⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h2
  unfold signedDivisors
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases Int.natAbs_eq a with e | e
  · exact Or.inl ⟨a.natAbs, hd, e.symm⟩
  · exact Or.inr ⟨a.natAbs, hd, e.symm⟩

def ProductDatumExists (N : ℕ) : Finset (ℤ × ℤ) := (signedDivisors N).image (fun a => (a, (N : ℤ) / a))

theorem card_divisorPairs_le (N : ℕ) : (ProductDatumExists N).card ≤ 2 * N.divisors.card :=
  Finset.card_image_le.trans (card_signedDivisors_le N)

theorem mem_divisorPairs_of_mul_eq {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : (a, b) ∈ ProductDatumExists N := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact hN (by exact_mod_cast h.symm)
  refine Finset.mem_image.mpr ⟨a, mem_signedDivisors_of_mul_eq hN h, ?_⟩
  rw [Int.eq_ediv_of_mul_eq_right ha h]

theorem card_divisor_box_le {n : ℕ} (heightBound18 η ε C' : ℝ) (hT : 2 ≤ heightBound18) (hEpsMulLe3 : ε * n ≤ η / 8) (hε : 0 ≤ ε)
    (hC' : 1 ≤ C') (hPowLe53 : (2 * C') ^ n ≤ heightBound18 ^ (η / 8)) (entries3 : Fin n → ℕ)
    (hEntryLe2 : ∀ i, (entries3 i : ℝ) ≤ 2 * heightBound18 ^ 2)
    (hτ : ∀ i, ((entries3 i).divisors.card : ℝ) ≤ C' * (entries3 i : ℝ) ^ ε) (I : Finset (Fin n)) :
    ((Fintype.piFinset (fun i => if i ∈ I then ProductDatumExists (entries3 i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ)
      ≤ heightBound18 ^ (η / 2) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have hSeqNonneg : (0 : ℝ) ≤ heightBound18 := by linarith
  have hOneLeRpow : 1 ≤ heightBound18 ^ (3 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hfac : ∀ i, (((if i ∈ I then ProductDatumExists (entries3 i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ 2 * C' * heightBound18 ^ (3 * ε) := by
    intro i
    split_ifs with hi
    · have h1 : (entries3 i : ℝ) ≤ heightBound18 ^ 3 := by
        nlinarith [hEntryLe2 i, sq_nonneg heightBound18, mul_nonneg (sq_nonneg heightBound18) (sub_nonneg.2 hT)]
      have h2 : (entries3 i : ℝ) ^ ε ≤ (heightBound18 ^ 3) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hε
      have h3 : (heightBound18 ^ 3 : ℝ) ^ ε = heightBound18 ^ (3 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hSeqNonneg]
        norm_num
      have h4 : C' * (entries3 i : ℝ) ^ ε ≤ C' * heightBound18 ^ (3 * ε) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by linarith)
      have h5 : ((ProductDatumExists (entries3 i)).card : ℝ) ≤ 2 * ((entries3 i).divisors.card : ℝ) := by
        exact_mod_cast card_divisorPairs_le (entries3 i)
      linarith [hτ i]
    · rw [Finset.card_singleton, Nat.cast_one]
      nlinarith
  calc ∏ i, (((if i ∈ I then ProductDatumExists (entries3 i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ ∏ _i : Fin n, (2 * C' * heightBound18 ^ (3 * ε)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfac i)
    _ = (2 * C' * heightBound18 ^ (3 * ε)) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 * C') ^ n * heightBound18 ^ (3 * ε * n) := by rw [mul_pow, ← Real.rpow_mul_natCast hSeqNonneg]
    _ ≤ heightBound18 ^ (η / 8) * heightBound18 ^ (3 * η / 8) := by
        apply mul_le_mul hPowLe53 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (Real.rpow_nonneg hSeqNonneg _) (Real.rpow_nonneg hSeqNonneg _)
    _ = heightBound18 ^ (η / 2) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring

open Classical in
theorem diagonal_entries_eventually_fixed_holds : ModularFiniteness.GL.diagonalEntriesStabilize := by
  intro hP6 hPc hConstSpec D T N S g I hTGrowth hTendsto17 hSpecialLinear2 hI
  obtain ⟨η, hη, hcard⟩ := hSpecialLinear2
  have hε : 0 < η / (8 * ((D.n : ℝ) + 1)) := by positivity
  obtain ⟨C, hC⟩ := hConstSpec _ hε
  have hEpsMulLe3 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / 8 := by
    have e : η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) = η / 8 := by
      rw [← div_div, div_mul_cancel₀ _ (by positivity : ((D.n : ℝ) + 1) ≠ 0)]
    have h1 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  have hOneLeMaxC : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  let φ : ℕ → X D.n 0 → Fin D.n → ℤ × ℤ :=
    fun m x i => if i ∈ I then (g m x i 0 0, g m x i 1 1) else (0, 0)
  let fibreClasses : ℕ → Finset (Finset (X D.n 0)) :=
    fun m => ((S m).image (φ m)).image (fun v => (S m).filter (fun x => φ m x = v))
  have hcov : ∀ᶠ m in PointCountHypotheses, ((fibreClasses m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ fibreClasses m, x ∈ B := by
    have hOneLeSq2 := hTGrowth.1.eventually_ge_atTop 2
    have hRpowEventually := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < η / 8)).comp hTGrowth.1).eventually_ge_atTop
      ((2 * max C 1) ^ D.n)
    filter_upwards [hTendsto17, hI, hOneLeSq2, hRpowEventually] with m hR hIm h2 hEightEq
    refine ⟨?_, fun x hx => ⟨(S m).filter (fun y => φ m y = φ m x),
      Finset.mem_image.mpr ⟨φ m x, Finset.mem_image_of_mem _ hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
    by_cases hNonzero : (S m).Nonempty
    · obtain ⟨x0, hx0⟩ := hNonzero
      obtain ⟨⟨hBaseCoordNeZero, hDetAux, hZPos⟩, -⟩ := hR x0 hx0
      have hNNeZero : ∀ i, N m i ≠ 0 := by
        intro i h0
        have hp := (hZPos.2 i).2.2.2.1
        rw [det_toR, hDetAux i, h0] at hp
        simp at hp
      have hEntryLe2 : ∀ i, (N m i : ℝ) ≤ 2 * T m ^ 2 := by
        intro i
        have e : (N m i : ℝ) = (g m x0 i 0 0 : ℝ) * (g m x0 i 1 1 : ℝ) -
            (g m x0 i 0 1 : ℝ) * (g m x0 i 1 0 : ℝ) := by
          have hd := hDetAux i
          rw [Matrix.det_fin_two] at hd
          exact_mod_cast hd.symm
        rw [e]
        exact sub_mul_le_two_sq (hBaseCoordNeZero i 0 0) (hBaseCoordNeZero i 0 1) (hBaseCoordNeZero i 1 0) (hBaseCoordNeZero i 1 1)
      have hτ : ∀ i, ((N m i).divisors.card : ℝ) ≤ max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) := by
        intro i
        have h1 := hC (N m i) (Nat.one_le_iff_ne_zero.mpr (hNNeZero i))
        have h3 : C * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) ≤
            max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      have hsub : (S m).image (φ m) ⊆
          Fintype.piFinset (fun i => if i ∈ I then ProductDatumExists (N m i) else {((0 : ℤ), (0 : ℤ))}) := by
        intro v hWitness
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hWitness
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ I
        · simp only [φ, if_pos hi]
          exact mem_divisorPairs_of_mul_eq (hNNeZero i) (hIm x hx i hi).2
        · simp only [φ, if_neg hi]
          exact Finset.mem_singleton_self _
      have hEstimate := card_divisor_box_le (T m) η _ (max C 1) h2 hEpsMulLe3 hε.le hOneLeMaxC hEightEq (N m) hEntryLe2 hτ I
      have hc1 : (fibreClasses m).card ≤ ((S m).image (φ m)).card := Finset.card_image_le
      have hCardLe := Finset.card_le_card hsub
      have hc3 : ((fibreClasses m).card : ℝ) ≤
          ((Fintype.piFinset (fun i => if i ∈ I then ProductDatumExists (N m i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ) := by
        exact_mod_cast hc1.trans hCardLe
      exact hc3.trans hEstimate
    · have hS0 : S m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNonzero
      have hEmpty : fibreClasses m = ∅ := by simp [fibreClasses, hS0]
      rw [hEmpty, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (by linarith) _
  obtain ⟨S', hsub, hImLarge2, hSubCard⟩ := hPc (X D.n 0) T hTGrowth.1 S η hη hcard fibreClasses hcov
  let lowerUnit : ℕ → Fin D.n → ℤ × ℤ := fun m =>
    if h : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) then h.choose else fun _ => (0, 0)
  refine ⟨S', fun m i => (lowerUnit m i).1, fun m i => (lowerUnit m i).2, hsub, hImLarge2, ?_⟩
  filter_upwards [hSubCard] with m hm x hx i hi
  obtain ⟨B, hB, hSB⟩ := hm
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hB
  have hex : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) := ⟨v, hSB⟩
  have hLowerUnitEq : lowerUnit m = hex.choose := by
    simp only [lowerUnit]
    rw [dif_pos hex]
  have hx' := (Finset.mem_filter.mp (hex.choose_spec hx)).2
  rw [← hLowerUnitEq] at hx'
  have hxi := congrFun hx' i
  simp only [φ, if_pos hi] at hxi
  show g m x i 0 0 = (lowerUnit m i).1 ∧ g m x i 1 1 = (lowerUnit m i).2
  rw [← hxi]
  exact ⟨rfl, rfl⟩

end

end ModularFiniteness.GL.HeckeDivisorBounds
