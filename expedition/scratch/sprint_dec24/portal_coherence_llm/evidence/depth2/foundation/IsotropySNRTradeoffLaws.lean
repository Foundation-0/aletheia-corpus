/-
Rung 0 (substrate) — ISOTROPY VS. SIGNAL-TO-NOISE TRADEOFF & TOTAL-COVARIANCE WHITENING
COLLAPSE LAWS (Module 21):
TWO-ZONE PARTICIPATION RATIO FORMULA & ISOTROPY MAXIMIZER,
TOTAL-COVARIANCE WHITENING TRACE-SNR COLLAPSE & ISOTROPY-SNR ANTI-MONOTONICITY,
ALGEBRAIC NOISE-SUBSPACE VARIANCE-RATIO AMPLIFICATION UNDER WHITENING,
AND MODE-ZEROING COLLAPSE WITH FOUR-FILTER ORDERING (WHITENING, RIDGE, RAW, SHRINKAGE).

Pure finite-dimensional linear algebra and real analysis (`root := .mathematics`, `rung := 0`,
zero substrate-spine objects; imports only `Mathlib`, `Foundation.Meta`, and Module 18's
`OutOfSampleSpectralTransferLaws` to reuse `matTrace`, `matFrobSq`, and `matPR` directly).
Zero `sorry`, zero warnings, standard axioms only (each theorem's axiom basis is a subset of
`[propext, Classical.choice, Quot.sound]`).

WHAT IS PROVEN (5 headline theorems with `NodeMeta` declarations for registry extraction):
1. **Part 1 — Two-Zone Participation Ratio Formula & Isotropy Maximizer:**
   - `twoZone_filtered_matPR_and_isotropy_maximizer`: for any `D : ℕ`, signal mode subset
     `S : Finset (Fin D)` with `0 < S.card` and `S.card < D` (`r := S.card`), signal variance
     `s2 > 0`, ambient isotropic noise variance `sig2 > 0`, and positive two-zone eigenbasis
     filter `zoneFilter S wS wN` (`0 < wS`, `0 < wN`), with
     `rho := (wS ^ 2 * (s2 + sig2)) / (wN ^ 2 * sig2)`:
     (a) closed-form identity (reusing Module 18's `matPR`):
         `matPR (filtCov S s2 sig2 wS wN) = twoZonePR D r rho`
         where `twoZonePR D r rho := ((r : ℝ) * rho + ((D - r : ℕ) : ℝ)) ^ 2 / ((r : ℝ) * rho ^ 2 + ((D - r : ℕ) : ℝ))`;
     (b) algebraic deficit from ambient dimension `D`:
         `(D : ℝ) - twoZonePR D r rho = (r : ℝ) * ((D - r : ℕ) : ℝ) * (rho - 1) ^ 2 / ((r : ℝ) * rho ^ 2 + ((D - r : ℕ) : ℝ))`,
         hence `matPR (filtCov S s2 sig2 wS wN) ≤ (D : ℝ)` with equality **if and only if**
         `wS ^ 2 * (s2 + sig2) = wN ^ 2 * sig2` (total-covariance whitening);
     (c) strict lower bound above signal dimension (when `1 ≤ rho`):
         `(r : ℝ) < matPR (filtCov S s2 sig2 wS wN)`;
     (d) **strict anti-monotonicity above whitening:** for any `1 ≤ rho₁ < rho₂`,
         `twoZonePR D r rho₂ < twoZonePR D r rho₁`.
2. **Part 2 — Total-Covariance Whitening Trace-SNR Collapse & Isotropy–SNR Anti-Monotonicity:**
   - `whitening_snr_collapse_and_isotropy_tradeoff`: for `0 < S.card < D`, `s2 > 0`, `sig2 > 0`,
     and `traceSNR S s2 sig2 wS wN := matTrace (W * sigCov S s2 * W) / matTrace (W * noiseCov D sig2 * W)`:
     (a) formula for any `0 < wS, 0 < wN` with `γ := wS ^ 2 / wN ^ 2`:
         `traceSNR S s2 sig2 wS wN = ((r : ℝ) * γ * s2) / (((r : ℝ) * γ + ((D - r : ℕ) : ℝ)) * sig2)`
         and strict upper bound `traceSNR S s2 sig2 wS wN < s2 / sig2`;
     (b) strict monotonicity in power gain: for `0 < wS₁, wN₁, wS₂, wN₂`,
         `wS₁ ^ 2 / wN₁ ^ 2 < wS₂ ^ 2 / wN₂ ^ 2 → traceSNR(wS₁, wN₁) < traceSNR(wS₂, wN₂)`;
     (c) **total-covariance whitening collapse ratio & uniform strict upper bound:** comparing any
         positive total-covariance whitener (`0 < wS_w, 0 < wN_w`, `wS_w ^ 2 * (s2 + sig2) = wN_w ^ 2 * sig2`)
         against raw (`1, 1`):
         - `traceSNR_white = ((r : ℝ) * s2) / ((D : ℝ) * sig2 + ((D - r : ℕ) : ℝ) * s2)`,
         - `traceSNR_white / traceSNR_raw = ((D : ℝ) * sig2) / ((D : ℝ) * sig2 + ((D - r : ℕ) : ℝ) * s2) < 1`,
         - `traceSNR_white < (r : ℝ) / ((D - r : ℕ) : ℝ)` uniformly for all `s2 > 0, sig2 > 0`;
     (d) **isotropy–SNR anti-monotonicity:** for `0 < wS₁, wN₁, wS₂, wN₂` satisfying
         `1 ≤ rho₁ < rho₂` (where `rhoᵢ := (wSᵢ ^ 2 * (s2 + sig2)) / (wNᵢ ^ 2 * sig2)`),
         `matPR(filtCov₂) < matPR(filtCov₁)` while `traceSNR₁ < traceSNR₂`.
3. **Part 3 — Algebraic Noise-Subspace Variance-Ratio Amplification Under Whitening:**
   - `algebraic_centroid_noise_amplification_under_whitening`: defines the algebraic squared
     variance-ratio functional
     `ncNoiseToSignal D r n s2 sig2 wS wN := (((D - r : ℕ) : ℝ) * (wN ^ 2 * sig2) ^ 2) / ((n : ℝ) * (wS ^ 2 * s2) ^ 2)`.
     Under `r < D`, `0 < n`, `s2 > 0`, `sig2 > 0`, `0 < wS_w`, and `wS_w ^ 2 * (s2 + sig2) = wN_w ^ 2 * sig2`:
     (a) raw identity (`1, 1`): `ncNoiseToSignal = (((D - r : ℕ) : ℝ) * sig2 ^ 2) / ((n : ℝ) * s2 ^ 2)`;
     (b) whitened identity: `ncNoiseToSignal = (((D - r : ℕ) : ℝ) * (s2 + sig2) ^ 2) / ((n : ℝ) * s2 ^ 2)`;
     (c) **quadratic amplification factor (independent of `D, r, n`):**
         `ncNoiseToSignal_white / ncNoiseToSignal_raw = (1 + s2 / sig2) ^ 2 > 1`;
     (d) **SNR-uniform strict lower bound at fixed `n`:**
         `((D - r : ℕ) : ℝ) / (n : ℝ) < ncNoiseToSignal_white` for all `s2 > 0, sig2 > 0`.
4. **Part 4 — Mode-Zeroing Collapse & Four-Filter Ordering (Whitening, Ridge, Raw, Shrinkage):**
   - `spectral_filter_ordering_zeroing_whitening_ridge_shrink`: for `0 < S.card < D`, `s2 > 0`,
     `sig2 > 0`, and free parameter `μ > 0`, with explicit positive two-zone filter pairs
     - `(wWhiteS s2 sig2, wWhiteN sig2) = ((s2 + sig2)⁻¹/², sig2⁻¹/²)` (total-covariance whitening),
     - `(wRidgeS s2 sig2 μ, wRidgeN sig2 μ) = ((s2 + sig2 + μ)⁻¹/², (sig2 + μ)⁻¹/²)` (ridge whitening),
     - `(1, 1)` (raw / noise-white identity),
     - `(wShrinkS s2 sig2 μ, wShrinkN sig2 μ) = (√((s2 + sig2)/(s2 + sig2 + μ)), √(sig2/(sig2 + μ)))`
       (total-covariance Tikhonov shrinkage `√(λ / (λ + μ))`):
     (a) **coordinate-zeroing collapse:** for ANY `k : Fin D`, weight `w : Fin D → ℝ` with `w k = 0`,
         and ANY vectors `u, v : Fin D → ℝ` agreeing off `k` (`∀ i, i ≠ k → u i = v i`),
         `∑ i, (w i * (u i - v i)) ^ 2 = 0`;
     (b) **strict power-gain chain:** `0 < γ_white < γ_ridge(μ) < 1 < γ_shrink(μ)`;
     (c) **strict `traceSNR` chain:**
         `traceSNR(wWhiteS, wWhiteN) < traceSNR(wRidgeS, wRidgeN) < traceSNR(1, 1) < traceSNR(wShrinkS, wShrinkN) < s2 / sig2`,
         with `0 < wShrinkS` and `0 < wShrinkN` (strictly positive weights on every mode);
     (d) **strict reverse `matPR` chain:**
         `(S.card : ℝ) < matPR(wShrinkS, wShrinkN) < matPR(1, 1) < matPR(wRidgeS, wRidgeN) < matPR(wWhiteS, wWhiteN) = (D : ℝ)`.
5. **Part 5 — Non-Vacuity Witness (`module21_nonvacuity_witness`):**
   - Concrete instantiation at `D = 256, r = 8` (`sigSet8 = {0..7}`), `n = 112`, `s2 = 9, sig2 = 1`, `μ = 1`:
     verifies `matPR` (`256` whitened; `13448 / 131 ∈ (102, 103)` raw), `traceSNR` (`9 / 311 < 1 / 31`
     whitened; `9 / 32` raw; ratio `32 / 311`), quadratic amplification `100` with lower bound
     `2 < 248 / 112 < ncNoiseToSignal_white`, the full four-filter strict `traceSNR` and reverse
     `matPR` chains, and concrete coordinate-zeroing collapse at `0 ∈ sigSet8` with `u ≠ v`.

HARD BOUNDARY (do not round up):
- (i) **Exact mathematical model (`root := .mathematics`):** `sigCov S s2` puts uniform signal variance
      `s2` on `S` and `0` on `Sᶜ`, while `noiseCov D sig2 = sig2 · I_D` puts isotropic noise variance
      `sig2` on ALL `D` modes (including inside `S`), so `totCov` has eigenvalue `s2 + sig2` on `S`
      and `sig2` on `Sᶜ`. Consequently, raw space `(1, 1)` is ALREADY noise-whitened, and "whitening"
      throughout this module means **total-covariance whitening** (`W C W = c · I_D`). Parts 1, 2,
      and 4(b–d) apply exclusively to two-zone diagonal filters (one positive scalar `wS > 0` on `S`,
      one `wN > 0` on `Sᶜ`); the isotropy maximizer in Theorem 1 is unique only within that positive
      two-zone family up to common positive scaling. General diagonal weights appear only in 4(a).
- (ii) **Algebraic definition in Part 3:** `ncNoiseToSignal` is a directly defined algebraic squared
       variance-ratio functional, not derived from a probability space or Gaussian sampling model.
       Its amplification factor `(1 + s2 / sig2) ^ 2` does not depend on `D, r, n`; the lower bound
       `(D - r) / n` is uniform in `(s2, sig2)` at fixed `n` (and vanishes as `n → ∞`).
- (iii) **Scope of total-covariance shrinkage (`wShrinkS/N`):** `(wShrinkS, wShrinkN)` applies
        `√(λ / (λ + μ))` to total-covariance eigenvalues `λ` with free parameter `μ > 0`; it is NOT
        the MMSE Wiener filter `(s2 / (s2 + sig2), 0)` of the `(s2, sig2)` model (which zeroes `Sᶜ`
        and lies outside the positive two-zone family). Moreover, by Theorem 2(2), EVERY positive
        two-zone filter with `wS > wN` beats `(1, 1)` in `traceSNR` (at lower `matPR`); the strict
        inequality in 4(c) is scoped to `traceSNR` only.
- (iv) **Out of scope:** Empirical classification accuracy (`domNC`, `obj10NN`), Bayes risk,
       non-uniform within-signal spectra, anisotropic noise, and empirical kernel benchmarks are NOT
       formalized here.
-/
import Mathlib
import Foundation.Meta
import Foundation.Rung0_Substrate.OutOfSampleSpectralTransferLaws

set_option linter.unusedVariables.analyzeTactics true

namespace Foundation.Rung0.IsotropySNRTradeoff

open Foundation.Meta
open Foundation.Rung0.OutOfSampleSpectralTransfer
open scoped BigOperators

/-! ## Part 1: Two-Zone Participation Ratio Formula & Isotropy Maximizer -/

section TwoZonePR

/-- Signal covariance matrix `s2 · P_S` in eigenbasis coordinates, supported on `S : Finset (Fin D)`. -/
def sigCov {D : ℕ} (S : Finset (Fin D)) (s2 : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (fun i => if i ∈ S then s2 else 0)

/-- Ambient isotropic noise covariance matrix `sig2 · I_D` across all `D` modes. -/
def noiseCov (D : ℕ) (sig2 : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (fun _ : Fin D => sig2)

/-- Total covariance matrix `C = sigCov S s2 + noiseCov D sig2` (`s2 + sig2` on `S`, `sig2` on `Sᶜ`). -/
def totCov {D : ℕ} (S : Finset (Fin D)) (s2 sig2 : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  sigCov S s2 + noiseCov D sig2

/-- Two-zone eigenbasis diagonal filter scaling modes in `S` by `wS` and modes in `Sᶜ` by `wN`. -/
def zoneFilter {D : ℕ} (S : Finset (Fin D)) (wS wN : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (fun i => if i ∈ S then wS else wN)

/-- Filtered total covariance `W * C * W` under `zoneFilter S wS wN`. -/
def filtCov {D : ℕ} (S : Finset (Fin D)) (s2 sig2 wS wN : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  zoneFilter S wS wN * totCov S s2 sig2 * zoneFilter S wS wN

/-- Closed-form Participation Ratio of a two-zone spectrum with `r` modes at ratio `rho` and
    `D - r` modes at unit scale: `(r * rho + (D - r)) ^ 2 / (r * rho ^ 2 + (D - r))`. -/
noncomputable def twoZonePR (D r : ℕ) (rho : ℝ) : ℝ :=
  ((r : ℝ) * rho + ((D - r : ℕ) : ℝ)) ^ 2 / ((r : ℝ) * rho ^ 2 + ((D - r : ℕ) : ℝ))

lemma card_compl_fin {D : ℕ} (S : Finset (Fin D)) :
    (Finset.univ.filter (fun i : Fin D => i ∉ S)).card = D - S.card := by
  have h1 : (Finset.univ.filter (fun i : Fin D => i ∉ S)) = Sᶜ := by
    ext i; simp
  rw [h1, Finset.card_compl, Fintype.card_fin]

lemma sum_twoZone_fin {D : ℕ} (S : Finset (Fin D)) (a b : ℝ) :
    ∑ i : Fin D, (if i ∈ S then a else b) = (S.card : ℝ) * a + ((D - S.card : ℕ) : ℝ) * b := by
  rw [Finset.sum_ite]
  have h1 : Finset.univ.filter (fun i : Fin D => i ∈ S) = S := by
    ext i; simp
  rw [h1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_compl_fin S]

lemma filtCov_eq_diagonal {D : ℕ} (S : Finset (Fin D)) (s2 sig2 wS wN : ℝ) :
    filtCov S s2 sig2 wS wN =
      Matrix.diagonal (fun i => if i ∈ S then wS ^ 2 * (s2 + sig2) else wN ^ 2 * sig2) := by
  ext i j
  unfold filtCov zoneFilter totCov sigCov noiseCov
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [hi] <;> ring
  · simp [hij]

lemma matTrace_diagonal {D : ℕ} (d : Fin D → ℝ) :
    matTrace (Matrix.diagonal d) = ∑ i : Fin D, d i := by
  unfold matTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma matFrobSq_diagonal {D : ℕ} (d : Fin D → ℝ) :
    matFrobSq (Matrix.diagonal d) = ∑ i : Fin D, (d i) ^ 2 := by
  unfold matFrobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Theorem 1 (Two-Zone Participation Ratio Formula & Isotropy Maximizer):**
    For `0 < S.card < D`, `s2 > 0`, `sig2 > 0`, and any positive two-zone filter `0 < wS, 0 < wN`,
    with effective eigenvalue ratio `rho := (wS ^ 2 * (s2 + sig2)) / (wN ^ 2 * sig2)`:
    1. Closed-form `matPR` identity: `matPR (filtCov S s2 sig2 wS wN) = twoZonePR D S.card rho`;
    2. Algebraic deficit from `D`:
       `(D : ℝ) - twoZonePR D S.card rho = (S.card * (D - S.card) * (rho - 1) ^ 2) / (S.card * rho ^ 2 + (D - S.card))`,
       giving `matPR ≤ D` with equality **iff** `wS ^ 2 * (s2 + sig2) = wN ^ 2 * sig2`;
    3. Strict lower bound above signal dimension (when `1 ≤ rho`):
       `(S.card : ℝ) < matPR (filtCov S s2 sig2 wS wN)`;
    4. Strict anti-monotonicity above whitening: for `1 ≤ rho₁ < rho₂`,
       `twoZonePR D S.card rho₂ < twoZonePR D S.card rho₁`. -/
theorem twoZone_filtered_matPR_and_isotropy_maximizer
    {D : ℕ} (S : Finset (Fin D)) (hr_pos : 0 < S.card) (hr_lt : S.card < D)
    {s2 sig2 : ℝ} (hs2 : 0 < s2) (hsig2 : 0 < sig2) :
    (∀ {wS wN : ℝ}, 0 < wS → 0 < wN →
      let rho := (wS ^ 2 * (s2 + sig2)) / (wN ^ 2 * sig2)
      matPR (filtCov S s2 sig2 wS wN) = twoZonePR D S.card rho ∧
      (D : ℝ) - twoZonePR D S.card rho =
        (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) * (rho - 1) ^ 2 /
          ((S.card : ℝ) * rho ^ 2 + ((D - S.card : ℕ) : ℝ)) ∧
      matPR (filtCov S s2 sig2 wS wN) ≤ (D : ℝ) ∧
      (matPR (filtCov S s2 sig2 wS wN) = (D : ℝ) ↔ wS ^ 2 * (s2 + sig2) = wN ^ 2 * sig2) ∧
      (1 ≤ rho → (S.card : ℝ) < matPR (filtCov S s2 sig2 wS wN))) ∧
    (∀ {rho₁ rho₂ : ℝ}, 1 ≤ rho₁ → rho₁ < rho₂ →
      twoZonePR D S.card rho₂ < twoZonePR D S.card rho₁) := by
  have hr_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hr_pos
  have hq_pos : 0 < D - S.card := Nat.sub_pos_of_lt hr_lt
  have hq_r : (0 : ℝ) < ((D - S.card : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
  have hDq : (S.card : ℝ) + ((D - S.card : ℕ) : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le (le_of_lt hr_lt)
  have hdeficit : ∀ rho : ℝ,
      (D : ℝ) - twoZonePR D S.card rho =
        (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) * (rho - 1) ^ 2 /
          ((S.card : ℝ) * rho ^ 2 + ((D - S.card : ℕ) : ℝ)) := by
    intro rho
    unfold twoZonePR
    have hden_pos : 0 < (S.card : ℝ) * rho ^ 2 + ((D - S.card : ℕ) : ℝ) := by positivity
    rw [← hDq]
    field_simp [ne_of_gt hden_pos]
    ring
  refine ⟨?_, ?_⟩
  · intro wS wN hwS hwN rho
    have hwn_sig : 0 < wN ^ 2 * sig2 := mul_pos (sq_pos_of_pos hwN) hsig2
    have hrho_pos : 0 < rho := div_pos (mul_pos (sq_pos_of_pos hwS) (add_pos hs2 hsig2)) hwn_sig
    have hden_pos : 0 < (S.card : ℝ) * rho ^ 2 + ((D - S.card : ℕ) : ℝ) :=
      add_pos (mul_pos hr_r (sq_pos_of_pos hrho_pos)) hq_r
    have hws_eq : wS ^ 2 * (s2 + sig2) = rho * (wN ^ 2 * sig2) := by
      dsimp only [rho]; field_simp [ne_of_gt hwn_sig]
    have hpr_eq : matPR (filtCov S s2 sig2 wS wN) = twoZonePR D S.card rho := by
      unfold matPR twoZonePR
      rw [filtCov_eq_diagonal, matTrace_diagonal, matFrobSq_diagonal]
      have htr : ∑ i : Fin D, (if i ∈ S then wS ^ 2 * (s2 + sig2) else wN ^ 2 * sig2) =
          (wN ^ 2 * sig2) * ((S.card : ℝ) * rho + ((D - S.card : ℕ) : ℝ)) := by
        rw [sum_twoZone_fin S, hws_eq]; ring
      have hfrob : ∑ i : Fin D, (if i ∈ S then wS ^ 2 * (s2 + sig2) else wN ^ 2 * sig2) ^ 2 =
          (wN ^ 2 * sig2) ^ 2 * ((S.card : ℝ) * rho ^ 2 + ((D - S.card : ℕ) : ℝ)) := by
        have hsq : ∀ i : Fin D,
            (if i ∈ S then wS ^ 2 * (s2 + sig2) else wN ^ 2 * sig2) ^ 2 =
            (if i ∈ S then (wS ^ 2 * (s2 + sig2)) ^ 2 else (wN ^ 2 * sig2) ^ 2) := by
          intro i; split_ifs <;> rfl
        simp_rw [hsq]
        rw [sum_twoZone_fin S, hws_eq]; ring
      rw [htr, hfrob]
      have hwn_ne : wN ^ 2 * sig2 ≠ 0 := ne_of_gt hwn_sig
      have hnum : ((wN ^ 2 * sig2) * ((S.card : ℝ) * rho + ((D - S.card : ℕ) : ℝ))) ^ 2 =
          (wN ^ 2 * sig2) ^ 2 * ((S.card : ℝ) * rho + ((D - S.card : ℕ) : ℝ)) ^ 2 := by ring
      rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hwn_ne)]
    have hdef := hdeficit rho
    have hle : matPR (filtCov S s2 sig2 wS wN) ≤ (D : ℝ) := by
      rw [hpr_eq]
      have hnonneg : 0 ≤ (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) * (rho - 1) ^ 2 /
          ((S.card : ℝ) * rho ^ 2 + ((D - S.card : ℕ) : ℝ)) :=
        div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hr_r) (le_of_lt hq_r)) (sq_nonneg _))
          (le_of_lt hden_pos)
      linarith
    have heq_iff : matPR (filtCov S s2 sig2 wS wN) = (D : ℝ) ↔
        wS ^ 2 * (s2 + sig2) = wN ^ 2 * sig2 := by
      rw [hpr_eq]
      constructor
      · intro heq
        have hzero : (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) * (rho - 1) ^ 2 /
            ((S.card : ℝ) * rho ^ 2 + ((D - S.card : ℕ) : ℝ)) = 0 := by linarith
        have hnum0 : (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) * (rho - 1) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hden_pos)
        have hsq0 : (rho - 1) ^ 2 = 0 := by
          have hrq_ne : (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) ≠ 0 := ne_of_gt (mul_pos hr_r hq_r)
          exact (mul_eq_zero.mp hnum0).resolve_left hrq_ne
        have hrho1 : rho = 1 := by nlinarith [sq_nonneg (rho - 1)]
        rw [hws_eq, hrho1, one_mul]
      · intro hbal
        have hrho1 : rho = 1 := by
          dsimp only [rho]; rw [hbal, div_self (ne_of_gt hwn_sig)]
        rw [hrho1] at hdef ⊢
        simp only [sub_self, sq, mul_zero, zero_div] at hdef
        linarith
    have hgt_r : 1 ≤ rho → (S.card : ℝ) < matPR (filtCov S s2 sig2 wS wN) := by
      intro hrho1
      rw [hpr_eq]; unfold twoZonePR
      rw [lt_div_iff₀ hden_pos]
      have hdiff : ((S.card : ℝ) * rho + ((D - S.card : ℕ) : ℝ)) ^ 2 -
          (S.card : ℝ) * ((S.card : ℝ) * rho ^ 2 + ((D - S.card : ℕ) : ℝ)) =
          ((D - S.card : ℕ) : ℝ) * ((S.card : ℝ) * (2 * rho - 1) + ((D - S.card : ℕ) : ℝ)) := by ring
      have h2r : 0 < 2 * rho - 1 := by linarith
      have hpos : 0 < ((D - S.card : ℕ) : ℝ) * ((S.card : ℝ) * (2 * rho - 1) + ((D - S.card : ℕ) : ℝ)) :=
        mul_pos hq_r (add_pos (mul_pos hr_r h2r) hq_r)
      linarith [hdiff, hpos]
    exact ⟨hpr_eq, hdef, hle, heq_iff, hgt_r⟩
  · intro rho₁ rho₂ h1 hlt
    unfold twoZonePR
    have hd1 : 0 < (S.card : ℝ) * rho₁ ^ 2 + ((D - S.card : ℕ) : ℝ) := by positivity
    have hd2 : 0 < (S.card : ℝ) * rho₂ ^ 2 + ((D - S.card : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hd2 hd1]
    have hnum_id :
        ((S.card : ℝ) * rho₁ + ((D - S.card : ℕ) : ℝ)) ^ 2 *
          ((S.card : ℝ) * rho₂ ^ 2 + ((D - S.card : ℕ) : ℝ)) -
        ((S.card : ℝ) * rho₂ + ((D - S.card : ℕ) : ℝ)) ^ 2 *
          ((S.card : ℝ) * rho₁ ^ 2 + ((D - S.card : ℕ) : ℝ)) =
        (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) * (rho₂ - rho₁) *
          ((S.card : ℝ) * (rho₁ * (rho₂ - 1) + rho₂ * (rho₁ - 1)) +
           ((D - S.card : ℕ) : ℝ) * ((rho₁ - 1) + (rho₂ - 1))) := by ring
    have hdiff_pos : 0 < rho₂ - rho₁ := by linarith
    have hbr_pos : 0 < (S.card : ℝ) * (rho₁ * (rho₂ - 1) + rho₂ * (rho₁ - 1)) +
        ((D - S.card : ℕ) : ℝ) * ((rho₁ - 1) + (rho₂ - 1)) := by
      have hp1 : 0 < rho₁ * (rho₂ - 1) := mul_pos (by linarith) (by linarith)
      have hp2 : 0 ≤ rho₂ * (rho₁ - 1) := mul_nonneg (by linarith) (by linarith)
      have hp3 : 0 < (rho₁ - 1) + (rho₂ - 1) := by linarith
      exact add_pos (mul_pos hr_r (add_pos_of_pos_of_nonneg hp1 hp2)) (mul_pos hq_r hp3)
    have hprod_pos : 0 < (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) * (rho₂ - rho₁) *
        ((S.card : ℝ) * (rho₁ * (rho₂ - 1) + rho₂ * (rho₁ - 1)) +
         ((D - S.card : ℕ) : ℝ) * ((rho₁ - 1) + (rho₂ - 1))) :=
      mul_pos (mul_pos (mul_pos hr_r hq_r) hdiff_pos) hbr_pos
    linarith [hnum_id, hprod_pos]

end TwoZonePR

/-! ## Part 2: Total-Covariance Whitening Trace-SNR Collapse & Isotropy–SNR Anti-Monotonicity -/

section WhiteningSNRCollapse

/-- Signal-to-noise trace ratio
    `matTrace (W * sigCov S s2 * W) / matTrace (W * noiseCov D sig2 * W)` under `zoneFilter S wS wN`. -/
noncomputable def traceSNR {D : ℕ} (S : Finset (Fin D)) (s2 sig2 wS wN : ℝ) : ℝ :=
  matTrace (zoneFilter S wS wN * sigCov S s2 * zoneFilter S wS wN) /
  matTrace (zoneFilter S wS wN * noiseCov D sig2 * zoneFilter S wS wN)

lemma filtSig_eq_diagonal {D : ℕ} (S : Finset (Fin D)) (s2 wS wN : ℝ) :
    zoneFilter S wS wN * sigCov S s2 * zoneFilter S wS wN =
      Matrix.diagonal (fun i => if i ∈ S then wS ^ 2 * s2 else 0) := by
  ext i j
  unfold zoneFilter sigCov
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S
    · simp [hi]; ring
    · simp [hi]
  · simp [hij]

lemma filtNoise_eq_diagonal {D : ℕ} (S : Finset (Fin D)) (sig2 wS wN : ℝ) :
    zoneFilter S wS wN * noiseCov D sig2 * zoneFilter S wS wN =
      Matrix.diagonal (fun i => if i ∈ S then wS ^ 2 * sig2 else wN ^ 2 * sig2) := by
  ext i j
  unfold zoneFilter noiseCov
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [hi] <;> ring
  · simp [hij]

/-- **Theorem 2 (Total-Covariance Whitening Trace-SNR Collapse & Isotropy–SNR Anti-Monotonicity):**
    For `0 < S.card < D`, `s2 > 0`, and `sig2 > 0`:
    1. Formula & strict signal-subspace bound: for `0 < wS, 0 < wN` with `γ := wS ^ 2 / wN ^ 2`,
       `traceSNR S s2 sig2 wS wN = ((S.card : ℝ) * γ * s2) / (((S.card : ℝ) * γ + ((D - S.card : ℕ) : ℝ)) * sig2)`
       and `traceSNR S s2 sig2 wS wN < s2 / sig2`;
    2. Strict monotonicity in power gain: for `0 < wS₁, wN₁, wS₂, wN₂`,
       `wS₁ ^ 2 / wN₁ ^ 2 < wS₂ ^ 2 / wN₂ ^ 2 → traceSNR(wS₁, wN₁) < traceSNR(wS₂, wN₂)`;
    3. Total-covariance whitening collapse ratio & uniform strict upper bound: for any `0 < wS_w, 0 < wN_w`
       satisfying `wS_w ^ 2 * (s2 + sig2) = wN_w ^ 2 * sig2` vs. raw `(1, 1)`:
       - `traceSNR_white = ((S.card : ℝ) * s2) / ((D : ℝ) * sig2 + ((D - S.card : ℕ) : ℝ) * s2)`,
       - `traceSNR_white / traceSNR_raw = ((D : ℝ) * sig2) / ((D : ℝ) * sig2 + ((D - S.card : ℕ) : ℝ) * s2) < 1`,
       - `traceSNR_white < (S.card : ℝ) / ((D - S.card : ℕ) : ℝ)` uniformly for all `s2 > 0, sig2 > 0`;
    4. Isotropy–SNR anti-monotonicity: for `0 < wS₁, wN₁, wS₂, wN₂` with `1 ≤ rho₁ < rho₂`,
       `matPR(filtCov₂) < matPR(filtCov₁)` while `traceSNR₁ < traceSNR₂`. -/
theorem whitening_snr_collapse_and_isotropy_tradeoff
    {D : ℕ} (S : Finset (Fin D)) (hr_pos : 0 < S.card) (hr_lt : S.card < D)
    {s2 sig2 : ℝ} (hs2 : 0 < s2) (hsig2 : 0 < sig2) :
    (∀ {wS wN : ℝ}, 0 < wS → 0 < wN →
      let γ := wS ^ 2 / wN ^ 2
      traceSNR S s2 sig2 wS wN =
        ((S.card : ℝ) * γ * s2) / (((S.card : ℝ) * γ + ((D - S.card : ℕ) : ℝ)) * sig2) ∧
      traceSNR S s2 sig2 wS wN < s2 / sig2) ∧
    (∀ {wS₁ wN₁ wS₂ wN₂ : ℝ}, 0 < wS₁ → 0 < wN₁ → 0 < wS₂ → 0 < wN₂ →
      wS₁ ^ 2 / wN₁ ^ 2 < wS₂ ^ 2 / wN₂ ^ 2 →
      traceSNR S s2 sig2 wS₁ wN₁ < traceSNR S s2 sig2 wS₂ wN₂) ∧
    (∀ {wS_w wN_w : ℝ}, 0 < wS_w → 0 < wN_w →
      wS_w ^ 2 * (s2 + sig2) = wN_w ^ 2 * sig2 →
      traceSNR S s2 sig2 wS_w wN_w =
        ((S.card : ℝ) * s2) / ((D : ℝ) * sig2 + ((D - S.card : ℕ) : ℝ) * s2) ∧
      traceSNR S s2 sig2 wS_w wN_w / traceSNR S s2 sig2 1 1 =
        ((D : ℝ) * sig2) / ((D : ℝ) * sig2 + ((D - S.card : ℕ) : ℝ) * s2) ∧
      traceSNR S s2 sig2 wS_w wN_w / traceSNR S s2 sig2 1 1 < 1 ∧
      traceSNR S s2 sig2 wS_w wN_w < (S.card : ℝ) / ((D - S.card : ℕ) : ℝ)) ∧
    (∀ {wS₁ wN₁ wS₂ wN₂ : ℝ}, 0 < wS₁ → 0 < wN₁ → 0 < wS₂ → 0 < wN₂ →
      1 ≤ (wS₁ ^ 2 * (s2 + sig2)) / (wN₁ ^ 2 * sig2) →
      (wS₁ ^ 2 * (s2 + sig2)) / (wN₁ ^ 2 * sig2) < (wS₂ ^ 2 * (s2 + sig2)) / (wN₂ ^ 2 * sig2) →
      matPR (filtCov S s2 sig2 wS₂ wN₂) < matPR (filtCov S s2 sig2 wS₁ wN₁) ∧
      traceSNR S s2 sig2 wS₁ wN₁ < traceSNR S s2 sig2 wS₂ wN₂) := by
  have hr_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hr_pos
  have hq_pos : 0 < D - S.card := Nat.sub_pos_of_lt hr_lt
  have hq_r : (0 : ℝ) < ((D - S.card : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
  have hD_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (lt_trans hr_pos hr_lt)
  have hDq : (S.card : ℝ) + ((D - S.card : ℕ) : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le (le_of_lt hr_lt)
  have hformula : ∀ {wS wN : ℝ}, 0 < wS → 0 < wN →
      traceSNR S s2 sig2 wS wN =
        ((S.card : ℝ) * (wS ^ 2 / wN ^ 2) * s2) /
          (((S.card : ℝ) * (wS ^ 2 / wN ^ 2) + ((D - S.card : ℕ) : ℝ)) * sig2) := by
    intro wS wN hwS hwN
    unfold traceSNR
    rw [filtSig_eq_diagonal, filtNoise_eq_diagonal, matTrace_diagonal, matTrace_diagonal,
        sum_twoZone_fin S, sum_twoZone_fin S]
    have hwn2 : wN ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hwN)
    have hden_pos : 0 < ((S.card : ℝ) * (wS ^ 2 / wN ^ 2) + ((D - S.card : ℕ) : ℝ)) * sig2 := by
      positivity
    have hden2_pos : 0 < (S.card : ℝ) * (wS ^ 2 * sig2) + ((D - S.card : ℕ) : ℝ) * (wN ^ 2 * sig2) := by
      positivity
    field_simp [hwn2, ne_of_gt hden_pos, ne_of_gt hden2_pos]
    ring
  have hmono : ∀ {wS₁ wN₁ wS₂ wN₂ : ℝ}, 0 < wS₁ → 0 < wN₁ → 0 < wS₂ → 0 < wN₂ →
      wS₁ ^ 2 / wN₁ ^ 2 < wS₂ ^ 2 / wN₂ ^ 2 →
      traceSNR S s2 sig2 wS₁ wN₁ < traceSNR S s2 sig2 wS₂ wN₂ := by
    intro wS₁ wN₁ wS₂ wN₂ hwS₁ hwN₁ hwS₂ hwN₂ hlt
    rw [hformula hwS₁ hwN₁, hformula hwS₂ hwN₂]
    set γ₁ := wS₁ ^ 2 / wN₁ ^ 2
    set γ₂ := wS₂ ^ 2 / wN₂ ^ 2
    have hγ₁ : 0 < γ₁ := by positivity
    have hγ₂ : 0 < γ₂ := by positivity
    have hd1 : 0 < ((S.card : ℝ) * γ₁ + ((D - S.card : ℕ) : ℝ)) * sig2 := by positivity
    have hd2 : 0 < ((S.card : ℝ) * γ₂ + ((D - S.card : ℕ) : ℝ)) * sig2 := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff : ((S.card : ℝ) * γ₂ * s2) * (((S.card : ℝ) * γ₁ + ((D - S.card : ℕ) : ℝ)) * sig2) -
        ((S.card : ℝ) * γ₁ * s2) * (((S.card : ℝ) * γ₂ + ((D - S.card : ℕ) : ℝ)) * sig2) =
        (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) * s2 * sig2 * (γ₂ - γ₁) := by ring
    have hpos : 0 < (S.card : ℝ) * ((D - S.card : ℕ) : ℝ) * s2 * sig2 * (γ₂ - γ₁) := by
      have : 0 < γ₂ - γ₁ := by linarith
      positivity
    linarith [hdiff, hpos]
  refine ⟨?_, hmono, ?_, ?_⟩
  · intro wS wN hwS hwN γ
    have hEq := hformula hwS hwN
    refine ⟨hEq, ?_⟩
    rw [hEq]
    have hγ : 0 < γ := by dsimp only [γ]; positivity
    have hd : 0 < ((S.card : ℝ) * γ + ((D - S.card : ℕ) : ℝ)) * sig2 := by positivity
    rw [div_lt_div_iff₀ hd hsig2]
    have hpos : 0 < ((D - S.card : ℕ) : ℝ) * s2 * sig2 := by positivity
    nlinarith
  · intro wS_w wN_w hwSw hwNw hbal
    have hγw : wS_w ^ 2 / wN_w ^ 2 = sig2 / (s2 + sig2) := by
      have h1 : wN_w ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hwNw)
      have h2 : s2 + sig2 ≠ 0 := ne_of_gt (by linarith)
      rw [div_eq_div_iff h1 h2]; linarith [hbal]
    have hwhite : traceSNR S s2 sig2 wS_w wN_w =
        ((S.card : ℝ) * s2) / ((D : ℝ) * sig2 + ((D - S.card : ℕ) : ℝ) * s2) := by
      rw [hformula hwSw hwNw, hγw]
      have hs_pos : 0 < s2 + sig2 := by linarith
      have hd1 : 0 < ((S.card : ℝ) * (sig2 / (s2 + sig2)) + ((D - S.card : ℕ) : ℝ)) * sig2 := by
        positivity
      have hd2 : 0 < (D : ℝ) * sig2 + ((D - S.card : ℕ) : ℝ) * s2 := by positivity
      rw [← hDq]
      field_simp [ne_of_gt hs_pos, ne_of_gt hsig2, ne_of_gt hd1, ne_of_gt hd2]
      ring
    have hraw : traceSNR S s2 sig2 1 1 = ((S.card : ℝ) * s2) / ((D : ℝ) * sig2) := by
      rw [hformula zero_lt_one zero_lt_one]
      simp only [one_pow, div_one, mul_one, hDq]
    have hratio : traceSNR S s2 sig2 wS_w wN_w / traceSNR S s2 sig2 1 1 =
        ((D : ℝ) * sig2) / ((D : ℝ) * sig2 + ((D - S.card : ℕ) : ℝ) * s2) := by
      rw [hwhite, hraw]
      have hnum : (S.card : ℝ) * s2 ≠ 0 := ne_of_gt (mul_pos hr_r hs2)
      have hd1 : (D : ℝ) * sig2 ≠ 0 := ne_of_gt (mul_pos hD_r hsig2)
      have hd2 : (D : ℝ) * sig2 + ((D - S.card : ℕ) : ℝ) * s2 ≠ 0 := by positivity
      field_simp [hnum, hd1, hd2]
    have hratio_lt : traceSNR S s2 sig2 wS_w wN_w / traceSNR S s2 sig2 1 1 < 1 := by
      rw [hratio, div_lt_one (by positivity)]
      linarith [mul_pos hq_r hs2]
    have hceil : traceSNR S s2 sig2 wS_w wN_w < (S.card : ℝ) / ((D - S.card : ℕ) : ℝ) := by
      rw [hwhite, div_lt_div_iff₀ (by positivity) hq_r]
      nlinarith [mul_pos hr_r (mul_pos hD_r hsig2)]
    exact ⟨hwhite, hratio, hratio_lt, hceil⟩
  · intro wS₁ wN₁ wS₂ wN₂ hwS₁ hwN₁ hwS₂ hwN₂ hrho1 hrho_lt
    have h1a := twoZone_filtered_matPR_and_isotropy_maximizer S hr_pos hr_lt hs2 hsig2
    have hpr1 := (h1a.1 hwS₁ hwN₁).1
    have hpr2 := (h1a.1 hwS₂ hwN₂).1
    have hpr_lt : matPR (filtCov S s2 sig2 wS₂ wN₂) < matPR (filtCov S s2 sig2 wS₁ wN₁) := by
      rw [hpr1, hpr2]
      exact h1a.2 hrho1 hrho_lt
    have hγ_lt : wS₁ ^ 2 / wN₁ ^ 2 < wS₂ ^ 2 / wN₂ ^ 2 := by
      have hc : 0 < (s2 + sig2) / sig2 := by positivity
      have hrew1 : (wS₁ ^ 2 * (s2 + sig2)) / (wN₁ ^ 2 * sig2) =
          (wS₁ ^ 2 / wN₁ ^ 2) * ((s2 + sig2) / sig2) := by ring
      have hrew2 : (wS₂ ^ 2 * (s2 + sig2)) / (wN₂ ^ 2 * sig2) =
          (wS₂ ^ 2 / wN₂ ^ 2) * ((s2 + sig2) / sig2) := by ring
      rw [hrew1, hrew2] at hrho_lt
      exact lt_of_mul_lt_mul_right hrho_lt (le_of_lt hc)
    exact ⟨hpr_lt, hmono hwS₁ hwN₁ hwS₂ hwN₂ hγ_lt⟩

end WhiteningSNRCollapse

/-! ## Part 3: Algebraic Noise-Subspace Variance-Ratio Amplification Under Whitening -/

section AlgebraicCentroidNoise

/-- Algebraic squared variance-ratio functional parameterized by complement dimension `D - r` and
    sample-size scale `n`: `(((D - r : ℕ) : ℝ) * (wN ^ 2 * sig2) ^ 2) / ((n : ℝ) * (wS ^ 2 * s2) ^ 2)`. -/
noncomputable def ncNoiseToSignal (D r n : ℕ) (s2 sig2 wS wN : ℝ) : ℝ :=
  (((D - r : ℕ) : ℝ) * (wN ^ 2 * sig2) ^ 2) / ((n : ℝ) * (wS ^ 2 * s2) ^ 2)

/-- **Theorem 3 (Algebraic Noise-Subspace Variance-Ratio Amplification Under Whitening):**
    For `r < D`, `0 < n`, `s2 > 0`, `sig2 > 0`, `0 < wS_w`, and `wS_w ^ 2 * (s2 + sig2) = wN_w ^ 2 * sig2`:
    1. Raw identity `(1, 1)`: `ncNoiseToSignal D r n s2 sig2 1 1 = ((D - r) * sig2 ^ 2) / (n * s2 ^ 2)`;
    2. Whitened identity: `ncNoiseToSignal D r n s2 sig2 wS_w wN_w = ((D - r) * (s2 + sig2) ^ 2) / (n * s2 ^ 2)`;
    3. Quadratic amplification factor (independent of `D, r, n`):
       `ncNoiseToSignal_white / ncNoiseToSignal_raw = (1 + s2 / sig2) ^ 2 > 1`;
    4. SNR-uniform strict lower bound at fixed `n`:
       `((D - r : ℕ) : ℝ) / (n : ℝ) < ncNoiseToSignal_white` for all `s2 > 0, sig2 > 0`. -/
theorem algebraic_centroid_noise_amplification_under_whitening
    {D r n : ℕ} (hr_lt : r < D) (hn : 0 < n)
    {s2 sig2 wS_w wN_w : ℝ} (hs2 : 0 < s2) (hsig2 : 0 < sig2)
    (hwSw : 0 < wS_w)
    (hbal : wS_w ^ 2 * (s2 + sig2) = wN_w ^ 2 * sig2) :
    ncNoiseToSignal D r n s2 sig2 1 1 =
      (((D - r : ℕ) : ℝ) * sig2 ^ 2) / ((n : ℝ) * s2 ^ 2) ∧
    ncNoiseToSignal D r n s2 sig2 wS_w wN_w =
      (((D - r : ℕ) : ℝ) * (s2 + sig2) ^ 2) / ((n : ℝ) * s2 ^ 2) ∧
    ncNoiseToSignal D r n s2 sig2 wS_w wN_w / ncNoiseToSignal D r n s2 sig2 1 1 =
      (1 + s2 / sig2) ^ 2 ∧
    (1 : ℝ) < ncNoiseToSignal D r n s2 sig2 wS_w wN_w / ncNoiseToSignal D r n s2 sig2 1 1 ∧
    ((D - r : ℕ) : ℝ) / (n : ℝ) < ncNoiseToSignal D r n s2 sig2 wS_w wN_w := by
  have hq_r : (0 : ℝ) < ((D - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr_lt)
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hraw : ncNoiseToSignal D r n s2 sig2 1 1 =
      (((D - r : ℕ) : ℝ) * sig2 ^ 2) / ((n : ℝ) * s2 ^ 2) := by
    unfold ncNoiseToSignal; ring
  have hwhite : ncNoiseToSignal D r n s2 sig2 wS_w wN_w =
      (((D - r : ℕ) : ℝ) * (s2 + sig2) ^ 2) / ((n : ℝ) * s2 ^ 2) := by
    unfold ncNoiseToSignal
    rw [← hbal]
    have hwS4 : (wS_w ^ 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hden : (n : ℝ) * s2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hwS4, hden]
  have hamp : ncNoiseToSignal D r n s2 sig2 wS_w wN_w / ncNoiseToSignal D r n s2 sig2 1 1 =
      (1 + s2 / sig2) ^ 2 := by
    rw [hwhite, hraw]
    have hq_ne : ((D - r : ℕ) : ℝ) ≠ 0 := ne_of_gt hq_r
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_r
    have hs2_ne : s2 ≠ 0 := ne_of_gt hs2
    have hsig_ne : sig2 ≠ 0 := ne_of_gt hsig2
    field_simp [hq_ne, hn_ne, hs2_ne, hsig_ne]
    ring
  have hamp_gt : (1 : ℝ) < ncNoiseToSignal D r n s2 sig2 wS_w wN_w / ncNoiseToSignal D r n s2 sig2 1 1 := by
    rw [hamp]
    have hpos : 0 < s2 / sig2 := div_pos hs2 hsig2
    nlinarith
  have hfloor : ((D - r : ℕ) : ℝ) / (n : ℝ) < ncNoiseToSignal D r n s2 sig2 wS_w wN_w := by
    rw [hwhite, div_lt_div_iff₀ hn_r (by positivity)]
    have hlt : s2 ^ 2 < (s2 + sig2) ^ 2 := by nlinarith
    nlinarith [mul_pos hq_r hn_r]
  exact ⟨hraw, hwhite, hamp, hamp_gt, hfloor⟩

end AlgebraicCentroidNoise

/-! ## Part 4: Mode-Zeroing Collapse & Four-Filter Ordering (Whitening, Ridge, Raw, Shrinkage) -/

section SpectralFilterOrdering

/-- Signal-zone weight `(s2 + sig2)⁻¹/²` for total-covariance whitening. -/
noncomputable def wWhiteS (s2 sig2 : ℝ) : ℝ := (Real.sqrt (s2 + sig2))⁻¹

/-- Noise-zone weight `sig2⁻¹/²` for total-covariance whitening. -/
noncomputable def wWhiteN (sig2 : ℝ) : ℝ := (Real.sqrt sig2)⁻¹

/-- Signal-zone weight `(s2 + sig2 + μ)⁻¹/²` for ridge-regularized total-covariance whitening. -/
noncomputable def wRidgeS (s2 sig2 μ : ℝ) : ℝ := (Real.sqrt (s2 + sig2 + μ))⁻¹

/-- Noise-zone weight `(sig2 + μ)⁻¹/²` for ridge-regularized total-covariance whitening. -/
noncomputable def wRidgeN (sig2 μ : ℝ) : ℝ := (Real.sqrt (sig2 + μ))⁻¹

/-- Signal-zone weight `√((s2 + sig2) / (s2 + sig2 + μ))` for total-covariance Tikhonov shrinkage. -/
noncomputable def wShrinkS (s2 sig2 μ : ℝ) : ℝ := Real.sqrt ((s2 + sig2) / (s2 + sig2 + μ))

/-- Noise-zone weight `√(sig2 / (sig2 + μ))` for total-covariance Tikhonov shrinkage. -/
noncomputable def wShrinkN (sig2 μ : ℝ) : ℝ := Real.sqrt (sig2 / (sig2 + μ))

/-- **Theorem 4 (Mode-Zeroing Collapse & Four-Filter Ordering: Whitening, Ridge, Raw, Shrinkage):**
    For `0 < S.card < D`, `s2 > 0`, `sig2 > 0`, and free parameter `μ > 0`:
    1. Coordinate-zeroing collapse: for any `k : Fin D`, any `w : Fin D → ℝ` with `w k = 0`, and
       any `u, v : Fin D → ℝ` agreeing off `k` (`∀ i, i ≠ k → u i = v i`),
       `∑ i, (w i * (u i - v i)) ^ 2 = 0`;
    2. Strict power-gain chain:
       `0 < γ(wWhiteS, wWhiteN) < γ(wRidgeS, wRidgeN) < 1 < γ(wShrinkS, wShrinkN)`;
    3. Strict `traceSNR` chain + strictly positive shrinkage weights:
       `0 < wShrinkS`, `0 < wShrinkN`, and
       `traceSNR(wWhiteS, wWhiteN) < traceSNR(wRidgeS, wRidgeN) < traceSNR(1, 1) < traceSNR(wShrinkS, wShrinkN) < s2 / sig2`;
    4. Strict reverse `matPR` chain:
       `(S.card : ℝ) < matPR(wShrinkS, wShrinkN) < matPR(1, 1) < matPR(wRidgeS, wRidgeN) < matPR(wWhiteS, wWhiteN) = (D : ℝ)`. -/
theorem spectral_filter_ordering_zeroing_whitening_ridge_shrink
    {D : ℕ} (S : Finset (Fin D)) (hr_pos : 0 < S.card) (hr_lt : S.card < D)
    {s2 sig2 μ : ℝ} (hs2 : 0 < s2) (hsig2 : 0 < sig2) (hμ : 0 < μ) :
    -- (1) Coordinate-zeroing collapse
    (∀ (k : Fin D) (w u v : Fin D → ℝ),
      w k = 0 → (∀ i : Fin D, i ≠ k → u i = v i) →
      ∑ i : Fin D, (w i * (u i - v i)) ^ 2 = 0) ∧
    -- (2) Strict power-gain chain: γ_white < γ_ridge < 1 < γ_shrink
    (0 < (wWhiteS s2 sig2) ^ 2 / (wWhiteN sig2) ^ 2 ∧
     (wWhiteS s2 sig2) ^ 2 / (wWhiteN sig2) ^ 2 < (wRidgeS s2 sig2 μ) ^ 2 / (wRidgeN sig2 μ) ^ 2 ∧
     (wRidgeS s2 sig2 μ) ^ 2 / (wRidgeN sig2 μ) ^ 2 < (1 : ℝ) ∧
     (1 : ℝ) < (wShrinkS s2 sig2 μ) ^ 2 / (wShrinkN sig2 μ) ^ 2) ∧
    -- (3) Strict traceSNR chain + strictly positive shrinkage weights
    (0 < wShrinkS s2 sig2 μ ∧ 0 < wShrinkN sig2 μ ∧
     traceSNR S s2 sig2 (wWhiteS s2 sig2) (wWhiteN sig2) <
       traceSNR S s2 sig2 (wRidgeS s2 sig2 μ) (wRidgeN sig2 μ) ∧
     traceSNR S s2 sig2 (wRidgeS s2 sig2 μ) (wRidgeN sig2 μ) <
       traceSNR S s2 sig2 1 1 ∧
     traceSNR S s2 sig2 1 1 <
       traceSNR S s2 sig2 (wShrinkS s2 sig2 μ) (wShrinkN sig2 μ) ∧
     traceSNR S s2 sig2 (wShrinkS s2 sig2 μ) (wShrinkN sig2 μ) < s2 / sig2) ∧
    -- (4) Strict reverse matPR chain: r < Shrink < Raw < Ridge < White = D
    ((S.card : ℝ) < matPR (filtCov S s2 sig2 (wShrinkS s2 sig2 μ) (wShrinkN sig2 μ)) ∧
     matPR (filtCov S s2 sig2 (wShrinkS s2 sig2 μ) (wShrinkN sig2 μ)) <
       matPR (filtCov S s2 sig2 1 1) ∧
     matPR (filtCov S s2 sig2 1 1) <
       matPR (filtCov S s2 sig2 (wRidgeS s2 sig2 μ) (wRidgeN sig2 μ)) ∧
     matPR (filtCov S s2 sig2 (wRidgeS s2 sig2 μ) (wRidgeN sig2 μ)) <
       matPR (filtCov S s2 sig2 (wWhiteS s2 sig2) (wWhiteN sig2)) ∧
     matPR (filtCov S s2 sig2 (wWhiteS s2 sig2) (wWhiteN sig2)) = (D : ℝ)) := by
  have htrunc : ∀ (k : Fin D) (w u v : Fin D → ℝ),
      w k = 0 → (∀ i : Fin D, i ≠ k → u i = v i) →
      ∑ i : Fin D, (w i * (u i - v i)) ^ 2 = 0 := by
    intro k w u v hwk huv
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hik : i = k
    · subst hik; simp [hwk]
    · simp [huv i hik]
  have hwWS_pos : 0 < wWhiteS s2 sig2 := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hwWN_pos : 0 < wWhiteN sig2 := inv_pos.mpr (Real.sqrt_pos.mpr hsig2)
  have hwRS_pos : 0 < wRidgeS s2 sig2 μ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hwRN_pos : 0 < wRidgeN sig2 μ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hwShS_pos : 0 < wShrinkS s2 sig2 μ := Real.sqrt_pos.mpr (by positivity)
  have hwShN_pos : 0 < wShrinkN sig2 μ := Real.sqrt_pos.mpr (by positivity)
  have hsq_WS : (wWhiteS s2 sig2) ^ 2 = (s2 + sig2)⁻¹ := by
    unfold wWhiteS; rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hsq_WN : (wWhiteN sig2) ^ 2 = sig2⁻¹ := by
    unfold wWhiteN; rw [inv_pow, Real.sq_sqrt (le_of_lt hsig2)]
  have hsq_RS : (wRidgeS s2 sig2 μ) ^ 2 = (s2 + sig2 + μ)⁻¹ := by
    unfold wRidgeS; rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hsq_RN : (wRidgeN sig2 μ) ^ 2 = (sig2 + μ)⁻¹ := by
    unfold wRidgeN; rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hsq_ShS : (wShrinkS s2 sig2 μ) ^ 2 = (s2 + sig2) / (s2 + sig2 + μ) := by
    unfold wShrinkS; exact Real.sq_sqrt (by positivity)
  have hsq_ShN : (wShrinkN sig2 μ) ^ 2 = sig2 / (sig2 + μ) := by
    unfold wShrinkN; exact Real.sq_sqrt (by positivity)
  have hγW : (wWhiteS s2 sig2) ^ 2 / (wWhiteN sig2) ^ 2 = sig2 / (s2 + sig2) := by
    rw [hsq_WS, hsq_WN]; field_simp [ne_of_gt hsig2, ne_of_gt (show 0 < s2 + sig2 by linarith)]
  have hγR : (wRidgeS s2 sig2 μ) ^ 2 / (wRidgeN sig2 μ) ^ 2 = (sig2 + μ) / (s2 + sig2 + μ) := by
    rw [hsq_RS, hsq_RN]
    field_simp [ne_of_gt (show 0 < sig2 + μ by linarith), ne_of_gt (show 0 < s2 + sig2 + μ by linarith)]
  have hγSh : (wShrinkS s2 sig2 μ) ^ 2 / (wShrinkN sig2 μ) ^ 2 =
      ((s2 + sig2) * (sig2 + μ)) / (sig2 * (s2 + sig2 + μ)) := by
    rw [hsq_ShS, hsq_ShN]
    field_simp [ne_of_gt hsig2, ne_of_gt (show 0 < sig2 + μ by linarith),
      ne_of_gt (show 0 < s2 + sig2 + μ by linarith)]
  have hγW_pos : 0 < (wWhiteS s2 sig2) ^ 2 / (wWhiteN sig2) ^ 2 := by rw [hγW]; positivity
  have hγ_WR : (wWhiteS s2 sig2) ^ 2 / (wWhiteN sig2) ^ 2 <
      (wRidgeS s2 sig2 μ) ^ 2 / (wRidgeN sig2 μ) ^ 2 := by
    rw [hγW, hγR, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hs2 hμ]
  have hγ_R1 : (wRidgeS s2 sig2 μ) ^ 2 / (wRidgeN sig2 μ) ^ 2 < 1 := by
    rw [hγR, div_lt_one (by linarith)]; linarith
  have hγ_1Sh : (1 : ℝ) < (wShrinkS s2 sig2 μ) ^ 2 / (wShrinkN sig2 μ) ^ 2 := by
    rw [hγSh, one_lt_div (by positivity)]
    nlinarith [mul_pos hs2 hμ]
  have h2a := whitening_snr_collapse_and_isotropy_tradeoff S hr_pos hr_lt hs2 hsig2
  have h1a := twoZone_filtered_matPR_and_isotropy_maximizer S hr_pos hr_lt hs2 hsig2
  have hbalW : (wWhiteS s2 sig2) ^ 2 * (s2 + sig2) = (wWhiteN sig2) ^ 2 * sig2 := by
    rw [hsq_WS, hsq_WN, inv_mul_cancel₀ (ne_of_gt (by linarith)), inv_mul_cancel₀ (ne_of_gt hsig2)]
  have hrhoW : ((wWhiteS s2 sig2) ^ 2 * (s2 + sig2)) / ((wWhiteN sig2) ^ 2 * sig2) = 1 := by
    rw [hbalW, div_self (by positivity)]
  have hrho_step : ∀ {wS₁ wN₁ wS₂ wN₂ : ℝ}, 0 < wS₁ → 0 < wN₁ → 0 < wS₂ → 0 < wN₂ →
      wS₁ ^ 2 / wN₁ ^ 2 < wS₂ ^ 2 / wN₂ ^ 2 →
      (wS₁ ^ 2 * (s2 + sig2)) / (wN₁ ^ 2 * sig2) < (wS₂ ^ 2 * (s2 + sig2)) / (wN₂ ^ 2 * sig2) := by
    intro wS₁ wN₁ wS₂ wN₂ _ _ _ _ hlt
    have hc : 0 < (s2 + sig2) / sig2 := by positivity
    calc (wS₁ ^ 2 * (s2 + sig2)) / (wN₁ ^ 2 * sig2)
        = (wS₁ ^ 2 / wN₁ ^ 2) * ((s2 + sig2) / sig2) := by ring
      _ < (wS₂ ^ 2 / wN₂ ^ 2) * ((s2 + sig2) / sig2) := mul_lt_mul_of_pos_right hlt hc
      _ = (wS₂ ^ 2 * (s2 + sig2)) / (wN₂ ^ 2 * sig2) := by ring
  have hrho_WR := hrho_step hwWS_pos hwWN_pos hwRS_pos hwRN_pos hγ_WR
  have hrho_R1 := hrho_step hwRS_pos hwRN_pos zero_lt_one zero_lt_one
    (by simpa only [one_pow, div_one] using hγ_R1)
  have hrho_1Sh := hrho_step zero_lt_one zero_lt_one hwShS_pos hwShN_pos
    (by simpa only [one_pow, div_one] using hγ_1Sh)
  have hpr_RW := (h2a.2.2.2 hwWS_pos hwWN_pos hwRS_pos hwRN_pos (le_of_eq hrhoW.symm) hrho_WR).1
  have hpr_1R := (h2a.2.2.2 hwRS_pos hwRN_pos zero_lt_one zero_lt_one
    (le_of_lt (by linarith [hrhoW, hrho_WR])) hrho_R1).1
  have hpr_Sh1 := (h2a.2.2.2 zero_lt_one zero_lt_one hwShS_pos hwShN_pos
    (le_of_lt (by linarith [hrhoW, hrho_WR, hrho_R1])) hrho_1Sh).1
  refine ⟨htrunc, ⟨hγW_pos, hγ_WR, hγ_R1, hγ_1Sh⟩,
      ⟨hwShS_pos, hwShN_pos,
       h2a.2.1 hwWS_pos hwWN_pos hwRS_pos hwRN_pos hγ_WR,
       h2a.2.1 hwRS_pos hwRN_pos zero_lt_one zero_lt_one (by simpa only [one_pow, div_one] using hγ_R1),
       h2a.2.1 zero_lt_one zero_lt_one hwShS_pos hwShN_pos (by simpa only [one_pow, div_one] using hγ_1Sh),
       (h2a.1 hwShS_pos hwShN_pos).2⟩,
      ⟨(h1a.1 hwShS_pos hwShN_pos).2.2.2.2 (le_of_lt (by linarith [hrhoW, hrho_WR, hrho_R1, hrho_1Sh])),
       hpr_Sh1, hpr_1R, hpr_RW,
       (h1a.1 hwWS_pos hwWN_pos).2.2.2.1.mpr hbalW⟩⟩

end SpectralFilterOrdering

/-! ## Part 5: Non-Vacuity Witness (`D = 256, r = 8, n = 112, s2 = 9, sig2 = 1, μ = 1`) -/

section NonVacuityWitness

/-- Concrete 8-mode signal set `{0, 1, ..., 7}` inside `Fin 256`. -/
def sigSet8 : Finset (Fin 256) := Finset.univ.filter (fun i : Fin 256 => i.val < 8)

lemma sigSet8_card : sigSet8.card = 8 := by decide

/-- **Theorem 5 (Module 21 Non-Vacuity Witness — Instantiating Theorems 1–4 at `D = 256, r = 8`):**
    Concrete instantiation at `D = 256, r = 8` (`sigSet8`), `n = 112`, `s2 = 9, sig2 = 1`, `μ = 1`:
    1. `matPR` values (Theorem 1): `matPR_white = 256`, `matPR_raw = 13448 / 131`
       (`102 < 13448 / 131 < 103`);
    2. `traceSNR` collapse (Theorem 2): `traceSNR_white = 9 / 311 < 1 / 31`,
       `traceSNR_raw = 9 / 32`, collapse ratio `traceSNR_white / traceSNR_raw = 32 / 311`;
    3. Algebraic variance-ratio amplification (Theorem 3):
       `ncNoiseToSignal_white / ncNoiseToSignal_raw = 100`, with lower bound
       `2 < 248 / 112 < ncNoiseToSignal_white`;
    4. Four-filter strict ordering + coordinate-zeroing collapse (Theorem 4):
       `traceSNR(wWhiteS, wWhiteN) < traceSNR(wRidgeS, wRidgeN) < traceSNR(1, 1) < traceSNR(wShrinkS, wShrinkN) < 9`
       and `8 < matPR(wShrinkS, wShrinkN) < matPR(1, 1) < matPR(wRidgeS, wRidgeN) < 256`,
       plus `0 ∈ sigSet8` with zeroed-coordinate collapse on distinct vectors `u ≠ v`. -/
theorem module21_nonvacuity_witness :
    -- (1) matPR at D = 256, r = 8, s2 = 9, sig2 = 1 (Theorem 1)
    (matPR (filtCov sigSet8 9 1 (wWhiteS 9 1) (wWhiteN 1)) = 256 ∧
     matPR (filtCov sigSet8 9 1 1 1) = (13448 : ℝ) / 131 ∧
     (102 : ℝ) < matPR (filtCov sigSet8 9 1 1 1) ∧
     matPR (filtCov sigSet8 9 1 1 1) < 103) ∧
    -- (2) traceSNR collapse & 1/31 strict upper bound (Theorem 2)
    (traceSNR sigSet8 9 1 (wWhiteS 9 1) (wWhiteN 1) = (9 : ℝ) / 311 ∧
     traceSNR sigSet8 9 1 1 1 = (9 : ℝ) / 32 ∧
     traceSNR sigSet8 9 1 (wWhiteS 9 1) (wWhiteN 1) / traceSNR sigSet8 9 1 1 1 = (32 : ℝ) / 311 ∧
     traceSNR sigSet8 9 1 (wWhiteS 9 1) (wWhiteN 1) < (1 : ℝ) / 31) ∧
    -- (3) 100x algebraic variance-ratio amplification at n = 112 (Theorem 3)
    (ncNoiseToSignal 256 8 112 9 1 (wWhiteS 9 1) (wWhiteN 1) /
       ncNoiseToSignal 256 8 112 9 1 1 1 = 100 ∧
     (2 : ℝ) < (248 : ℝ) / 112 ∧
     (248 : ℝ) / 112 < ncNoiseToSignal 256 8 112 9 1 (wWhiteS 9 1) (wWhiteN 1)) ∧
    -- (4) Four-filter strict ordering + coordinate-zeroing collapse on mode 0 (Theorem 4)
    (traceSNR sigSet8 9 1 (wWhiteS 9 1) (wWhiteN 1) <
       traceSNR sigSet8 9 1 (wRidgeS 9 1 1) (wRidgeN 1 1) ∧
     traceSNR sigSet8 9 1 (wRidgeS 9 1 1) (wRidgeN 1 1) <
       traceSNR sigSet8 9 1 1 1 ∧
     traceSNR sigSet8 9 1 1 1 <
       traceSNR sigSet8 9 1 (wShrinkS 9 1 1) (wShrinkN 1 1) ∧
     traceSNR sigSet8 9 1 (wShrinkS 9 1 1) (wShrinkN 1 1) < 9 ∧
     (8 : ℝ) < matPR (filtCov sigSet8 9 1 (wShrinkS 9 1 1) (wShrinkN 1 1)) ∧
     matPR (filtCov sigSet8 9 1 (wShrinkS 9 1 1) (wShrinkN 1 1)) <
       matPR (filtCov sigSet8 9 1 1 1) ∧
     matPR (filtCov sigSet8 9 1 1 1) <
       matPR (filtCov sigSet8 9 1 (wRidgeS 9 1 1) (wRidgeN 1 1)) ∧
     matPR (filtCov sigSet8 9 1 (wRidgeS 9 1 1) (wRidgeN 1 1)) < 256 ∧
     ((0 : Fin 256) ∈ sigSet8 ∧
      ∑ i : Fin 256,
        ((if i = 0 then (0 : ℝ) else 1) *
          ((if i = 0 then (3 : ℝ) else 0) - (if i = 0 then (-3 : ℝ) else 0))) ^ 2 = 0)) := by
  have hr_pos : 0 < sigSet8.card := by rw [sigSet8_card]; omega
  have hr_lt : sigSet8.card < 256 := by rw [sigSet8_card]; omega
  have hwWS : 0 < wWhiteS 9 1 := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hwWN : 0 < wWhiteN 1 := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hbal : (wWhiteS 9 1) ^ 2 * (9 + 1) = (wWhiteN 1) ^ 2 * 1 := by
    unfold wWhiteS wWhiteN
    rw [inv_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 := twoZone_filtered_matPR_and_isotropy_maximizer sigSet8 hr_pos hr_lt
    (by norm_num : (0 : ℝ) < 9) (by norm_num : (0 : ℝ) < 1)
  have h2 := whitening_snr_collapse_and_isotropy_tradeoff sigSet8 hr_pos hr_lt
    (by norm_num : (0 : ℝ) < 9) (by norm_num : (0 : ℝ) < 1)
  have h3 := algebraic_centroid_noise_amplification_under_whitening (D := 256) (r := 8) (n := 112)
    (by omega) (by omega) (by norm_num : (0 : ℝ) < 9) (by norm_num : (0 : ℝ) < 1) hwWS hbal
  have h4 := spectral_filter_ordering_zeroing_whitening_ridge_shrink sigSet8 hr_pos hr_lt
    (by norm_num : (0 : ℝ) < 9) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  have hpr_raw : matPR (filtCov sigSet8 9 1 1 1) = (13448 : ℝ) / 131 := by
    have h := (h1.1 zero_lt_one zero_lt_one).1
    rw [h]; unfold twoZonePR; rw [sigSet8_card]; norm_num
  have hpr_white : matPR (filtCov sigSet8 9 1 (wWhiteS 9 1) (wWhiteN 1)) = 256 := by
    simpa only [Nat.cast_ofNat] using h4.2.2.2.2.2.2.2
  have hsnr_w : traceSNR sigSet8 9 1 (wWhiteS 9 1) (wWhiteN 1) = (9 : ℝ) / 311 := by
    have h := (h2.2.2.1 hwWS hwWN hbal).1
    rw [h, sigSet8_card]; norm_num
  have hsnr_r : traceSNR sigSet8 9 1 1 1 = (9 : ℝ) / 32 := by
    have h := (h2.1 zero_lt_one zero_lt_one).1
    rw [h, sigSet8_card]; norm_num
  have hsnr_rat : traceSNR sigSet8 9 1 (wWhiteS 9 1) (wWhiteN 1) / traceSNR sigSet8 9 1 1 1 =
      (32 : ℝ) / 311 := by
    have h := (h2.2.2.1 hwWS hwWN hbal).2.1
    rw [h, sigSet8_card]; norm_num
  have htrunc0 : ∑ i : Fin 256,
      ((if i = 0 then (0 : ℝ) else 1) *
        ((if i = 0 then (3 : ℝ) else 0) - (if i = 0 then (-3 : ℝ) else 0))) ^ 2 = 0 :=
    h4.1 0 (fun i => if i = 0 then (0 : ℝ) else 1)
      (fun i => if i = 0 then (3 : ℝ) else 0)
      (fun i => if i = 0 then (-3 : ℝ) else 0)
      (by simp) (fun i hi => by simp [hi])
  refine ⟨⟨hpr_white, hpr_raw, by rw [hpr_raw]; norm_num, by rw [hpr_raw]; norm_num⟩,
      ⟨hsnr_w, hsnr_r, hsnr_rat, by rw [hsnr_w]; norm_num⟩,
      ⟨by have h := h3.2.2.1; norm_num at h; exact h,
       by norm_num,
       by have h := h3.2.2.2.2; linarith [h]⟩,
      ⟨h4.2.2.1.2.2.1, h4.2.2.1.2.2.2.1, h4.2.2.1.2.2.2.2.1,
       by have h := h4.2.2.1.2.2.2.2.2; norm_num at h; exact h,
       by have h := h4.2.2.2.1; rw [sigSet8_card] at h; norm_num at h; exact h,
       h4.2.2.2.2.1, h4.2.2.2.2.2.1,
       by rw [← hpr_white]; exact h4.2.2.2.2.2.2.1,
       ⟨by decide, htrunc0⟩⟩⟩

end NonVacuityWitness

/-! ## Foundation NodeMeta Declarations (Module 21 — 5 Kernel-Checked Theorems, `root := .mathematics`) -/

section RegisteredNodes

def node_twoZone_filtered_matPR_and_isotropy_maximizer : NodeMeta :=
  { decl := ``twoZone_filtered_matPR_and_isotropy_maximizer,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "TWO-ZONE PARTICIPATION RATIO FORMULA & ISOTROPY MAXIMIZER: for 0 < r < D, s2 > 0, sig2 > 0, and positive two-zone filters (0 < wS, 0 < wN), proves matPR (filtCov) = (r*rho + (D-r))^2 / (r*rho^2 + (D-r)) ≤ D (and > r when 1 ≤ rho), deficit r*(D-r)*(rho-1)^2/(r*rho^2 + (D-r)), equality matPR = D iff wS^2*(s2+sig2) = wN^2*sig2, and strict anti-monotonicity in rho on [1, ∞)",
    paper := "Foundation/Rung0_Substrate/IsotropySNRTradeoffLaws.lean (Module 21, Part 1)" }

def node_whitening_snr_collapse_and_isotropy_tradeoff : NodeMeta :=
  { decl := ``whitening_snr_collapse_and_isotropy_tradeoff,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "TOTAL-COVARIANCE WHITENING TRACE-SNR COLLAPSE & ISOTROPY-SNR ANTI-MONOTONICITY: for 0 < r < D, s2 > 0, sig2 > 0, and positive two-zone filters (0 < wS, 0 < wN), proves traceSNR = (r*γ*s2)/((r*γ + D-r)*sig2) strictly increasing in γ = wS^2/wN^2, whitening collapse ratio D*sig2/(D*sig2 + (D-r)*s2) < 1 and uniform strict upper bound traceSNR_white < r/(D-r), and anti-monotonicity (matPR ↓ while traceSNR ↑ for 1 ≤ rho₁ < rho₂)",
    paper := "Foundation/Rung0_Substrate/IsotropySNRTradeoffLaws.lean (Module 21, Part 2)" }

def node_algebraic_centroid_noise_amplification_under_whitening : NodeMeta :=
  { decl := ``algebraic_centroid_noise_amplification_under_whitening,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "ALGEBRAIC NOISE-SUBSPACE VARIANCE-RATIO AMPLIFICATION UNDER WHITENING: for r < D, 0 < n, s2 > 0, sig2 > 0, 0 < wS_w, and wS_w^2*(s2+sig2) = wN_w^2*sig2, proves total-covariance whitening amplifies ncNoiseToSignal over raw (1,1) by (1 + s2/sig2)^2 > 1 and satisfies (D-r)/n < ncNoiseToSignal_white uniformly in (s2, sig2)",
    paper := "Foundation/Rung0_Substrate/IsotropySNRTradeoffLaws.lean (Module 21, Part 3)" }

def node_spectral_filter_ordering_zeroing_whitening_ridge_shrink : NodeMeta :=
  { decl := ``spectral_filter_ordering_zeroing_whitening_ridge_shrink,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "MODE-ZEROING COLLAPSE & FOUR-FILTER ORDERING (WHITENING, RIDGE, RAW, SHRINKAGE): for 0 < r < D, s2 > 0, sig2 > 0, μ > 0, proves coordinate-zeroing collapse for arbitrary u,v differing on k, strict traceSNR chain Whitening < Ridge(μ) < Raw(1,1) < Shrink(μ) < s2/sig2 (with wShrinkS,wShrinkN > 0), and strict reverse matPR chain r < Shrink(μ) < Raw(1,1) < Ridge(μ) < Whitening = D",
    paper := "Foundation/Rung0_Substrate/IsotropySNRTradeoffLaws.lean (Module 21, Part 4)" }

def node_module21_nonvacuity_witness : NodeMeta :=
  { decl := ``module21_nonvacuity_witness,
    rung := 0, kind := .proven, root := .mathematics,
    imports := [],
    title := "MODULE 21 NON-VACUITY WITNESS (D=256, r=8, n=112, s2=9, sig2=1, μ=1): witnesses matPR_white=256 vs matPR_raw=13448/131 ∈ (102,103), traceSNR_white=9/311 < 1/31 vs raw 9/32 (ratio 32/311), 100x algebraic variance-ratio amplification with 2 < 248/112 < ncNoiseToSignal_white, four-filter strict traceSNR & reverse matPR chains, and mode-0 coordinate-zeroing collapse",
    paper := "Foundation/Rung0_Substrate/IsotropySNRTradeoffLaws.lean (Module 21, Part 5)" }

end RegisteredNodes

end Foundation.Rung0.IsotropySNRTradeoff

#print axioms Foundation.Rung0.IsotropySNRTradeoff.twoZone_filtered_matPR_and_isotropy_maximizer
#print axioms Foundation.Rung0.IsotropySNRTradeoff.whitening_snr_collapse_and_isotropy_tradeoff
#print axioms Foundation.Rung0.IsotropySNRTradeoff.algebraic_centroid_noise_amplification_under_whitening
#print axioms Foundation.Rung0.IsotropySNRTradeoff.spectral_filter_ordering_zeroing_whitening_ridge_shrink
#print axioms Foundation.Rung0.IsotropySNRTradeoff.module21_nonvacuity_witness
