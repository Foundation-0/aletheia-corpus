import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements
import ZilberPink.ModularCurves.AxSchanuel.Invariance
import ZilberPink.ModularCurves.LocalBranches.UpperHalfPlane
import ZilberPink.ModularCurves.JInvariant.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I.ArcEstimate

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

def fA {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (α : ℂ → Fin n → ℂ) : ℂ → ℂ :=
  fun u => Phi θ (α u i) (α u k)

def EntryAbsSum (g : SL(2, ℤ)) : ℝ :=
  |((g 0 0 : ℤ) : ℝ)| + |((g 0 1 : ℤ) : ℝ)| + |((g 1 0 : ℤ) : ℝ)| + |((g 1 1 : ℤ) : ℝ)|

theorem Lf_nonneg_specialLinear (g : SL(2, ℤ)) : 0 ≤ EntryAbsSum g := by unfold EntryAbsSum; positivity

theorem psi_bound (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℂ, ‖Psi θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
  set T : ℝ := ∑ m : Fin 3, ∑ j : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨6 * T, by positivity, fun z w => ?_⟩
  have hz0 := norm_nonneg z
  have hw0 := norm_nonneg w
  have hv : ∀ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m‖ ≤ 2 * (1 + ‖z‖) ^ 2 := by
    intro m
    fin_cases m
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_pow]; nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, norm_neg,
        Complex.norm_ofNat]; nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, norm_one]; nlinarith
  have hth : ∀ j : Fin 3, ‖thetaC θ ![z ^ 2, -2 * z, 1] j‖ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
    intro j
    calc ‖thetaC θ ![z ^ 2, -2 * z, 1] j‖
        ≤ ∑ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m * ((θ (Pi.single m 1) j : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin 3, 2 * (1 + ‖z‖) ^ 2 * ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          gcongr with m
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hv m) (norm_nonneg _)
      _ = 2 * (1 + ‖z‖) ^ 2 * ∑ m : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
          gcongr
          exact Finset.sum_le_sum fun m _ =>
            Finset.single_le_sum (f := fun j => ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  set p := thetaC θ ![z ^ 2, -2 * z, 1] with hp
  have e : Psi θ z w = p 0 + p 1 * w + p 2 * w ^ 2 := rfl
  rw [e]
  have h0 := hth 0
  have h1 := hth 1
  have h2 := hth 2
  have hA : 0 ≤ 2 * (1 + ‖z‖) ^ 2 * T := by positivity
  calc ‖p 0 + p 1 * w + p 2 * w ^ 2‖ ≤ ‖p 0‖ + ‖p 1‖ * ‖w‖ + ‖p 2‖ * ‖w‖ ^ 2 := by
        calc _ ≤ ‖p 0 + p 1 * w‖ + ‖p 2 * w ^ 2‖ := norm_add_le _ _
          _ ≤ ‖p 0‖ + ‖p 1 * w‖ + ‖p 2 * w ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ 2 * (1 + ‖z‖) ^ 2 * T + 2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ +
          2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ ^ 2 := by gcongr
    _ ≤ 6 * T * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
        have hx : 1 + ‖w‖ + ‖w‖ ^ 2 ≤ 3 * (1 + ‖w‖) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hx hA]

theorem norm_mobius_mul_denom_le (g : SL(2, ℤ)) (z : ℂ) :
    (1 + ‖moebiusActionComplex g z‖) * ‖(g 1 0 : ℂ) * z + (g 1 1 : ℂ)‖ ≤ EntryAbsSum g * (1 + ‖z‖) := by
  set D := (g 1 0 : ℂ) * z + (g 1 1 : ℂ) with hD
  set N := (g 0 0 : ℂ) * z + (g 0 1 : ℂ) with hN
  have hm : moebiusActionComplex g z = N / D := rfl
  have h1 : ‖moebiusActionComplex g z‖ * ‖D‖ ≤ ‖N‖ := by
    rw [hm, norm_div]
    rcases eq_or_ne ‖D‖ 0 with h | h
    · rw [h]; simp
    · rw [div_mul_cancel₀ _ h]
  have hNb : ‖N‖ ≤ |((g 0 0 : ℤ) : ℝ)| * ‖z‖ + |((g 0 1 : ℤ) : ℝ)| := by
    calc ‖N‖ ≤ ‖(g 0 0 : ℂ) * z‖ + ‖((g 0 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have hDb : ‖D‖ ≤ |((g 1 0 : ℤ) : ℝ)| * ‖z‖ + |((g 1 1 : ℤ) : ℝ)| := by
    calc ‖D‖ ≤ ‖(g 1 0 : ℂ) * z‖ + ‖((g 1 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have a1 := abs_nonneg ((g 0 0 : ℤ) : ℝ)
  have a2 := abs_nonneg ((g 0 1 : ℤ) : ℝ)
  have a3 := abs_nonneg ((g 1 0 : ℤ) : ℝ)
  have a4 := abs_nonneg ((g 1 1 : ℤ) : ℝ)
  have hz := norm_nonneg z
  unfold EntryAbsSum
  nlinarith

theorem norm_Phi_mobius_le (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) {K : ℝ} (_hK0 : 0 ≤ K)
    (hK : ∀ z w : ℂ, ‖Psi θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2) (g h : SL(2, ℤ))
    {z w : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) (hw : w ∈ UpperHalfPlaneSet₅) :
    ‖Phi θ (moebiusActionComplex g z) (moebiusActionComplex h w)‖ ≤
      K ^ 6 * (EntryAbsSum g * (1 + ‖z‖)) ^ 12 * (EntryAbsSum h * (1 + ‖w‖)) ^ 12 * ‖DeltaC z‖ * ‖DeltaC w‖ := by
  set Dg := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  set Dh := (h 1 0 : ℂ) * w + (h 1 1 : ℂ)
  have e : ‖Phi θ (moebiusActionComplex g z) (moebiusActionComplex h w)‖ =
      (‖Psi θ (moebiusActionComplex g z) (moebiusActionComplex h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖Dh‖ ^ 12) * ‖DeltaC z‖ * ‖DeltaC w‖ := by
    simp only [Phi, LieBracketBasis.delta_transf g hz, LieBracketBasis.delta_transf h hw, norm_mul,
      norm_pow]
    ring
  have e2 : ‖Psi θ (moebiusActionComplex g z) (moebiusActionComplex h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖Dh‖ ^ 12 ≤
      K ^ 6 * (EntryAbsSum g * (1 + ‖z‖)) ^ 12 * (EntryAbsSum h * (1 + ‖w‖)) ^ 12 := by
    have h1 := hK (moebiusActionComplex g z) (moebiusActionComplex h w)
    have h2 := norm_mobius_mul_denom_le g z
    have h3 := norm_mobius_mul_denom_le h w
    calc ‖Psi θ (moebiusActionComplex g z) (moebiusActionComplex h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖Dh‖ ^ 12
        ≤ (K * (1 + ‖moebiusActionComplex g z‖) ^ 2 * (1 + ‖moebiusActionComplex h w‖) ^ 2) ^ 6 * ‖Dg‖ ^ 12 * ‖Dh‖ ^ 12 := by
          gcongr
      _ = K ^ 6 * ((1 + ‖moebiusActionComplex g z‖) * ‖Dg‖) ^ 12 * ((1 + ‖moebiusActionComplex h w‖) * ‖Dh‖) ^ 12 := by ring
      _ ≤ _ := by gcongr
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)) (norm_nonneg _)

theorem delta_piece {n : ℕ} (P : Piece n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ UpperHalfPlaneSet₅, ∀ j : Fin n,
      ‖DeltaC (P.β u j)‖ ≤ C * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
  obtain ⟨C, hC⟩ := ZilberPinkModularCurves.J.J1_holds.2.2.1 P.y0 P.y0_pos
  refine ⟨max C 0, le_max_right _ _, fun u hu j => ?_⟩
  have hb := ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu j
  have him := ZilberPinkModularCurves.P.LocalBranches.beta_im P hu j
  have hφ := P.im_ge j (ee u) (ZilberPinkModularCurves.P.LocalBranches.expTwoPiI_mem_ball₂ hu)
  let τ : UpperHalfPlane := ⟨P.β u j, hb⟩
  have hΔ : DeltaC (P.β u j) = ModularForm.discriminant τ := by
    simp only [DeltaC]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hb]
  have h1 := hC τ him
  have hIm : (P.e j : ℝ) * u.im ≤ (P.β u j).im := by
    simp only [Piece.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero]
    linarith [P.y0_pos]
  rw [hΔ]
  calc ‖ModularForm.discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := h1
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * τ.im) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right C 0)
        apply Real.exp_le_exp.mpr
        have hτ : τ.im = (P.β u j).im := rfl
        rw [hτ]
        nlinarith [Real.pi_pos]

theorem beta_norm {n : ℕ} (P : Piece n) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) (j : Fin n) :
    ‖P.β u j‖ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
  have h := P.bound j (ee u) (ZilberPinkModularCurves.P.LocalBranches.expTwoPiI_mem_ball₂ hu)
  calc ‖P.β u j‖ ≤ ‖(P.e j : ℂ) * u‖ + ‖P.φ j (ee u)‖ := norm_add_le _ _
    _ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        exact h.trans (le_abs_self _)


theorem arc_estimate_bounded_and_exp_decay {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (γ : Fin n → SL(2, ℤ))
    (P : Piece n) :
    ∃ K : ℝ, (∀ u ∈ UpperHalfPlaneSet₅, |u.re| ≤ 1 → ‖fA θ i k (arcOf γ P) u‖ ≤ K) ∧
      (1 ≤ P.e i → ∀ u ∈ UpperHalfPlaneSet₅, |u.re| ≤ 1 →
        ‖fA θ i k (arcOf γ P) u‖ ≤ K * Real.exp (-u.im)) := by
  obtain ⟨K1, hK10, hK1⟩ := psi_bound θ
  obtain ⟨C, hC0, hC⟩ := delta_piece P
  have hLi := Lf_nonneg_specialLinear (γ i)
  have hLk := Lf_nonneg_specialLinear (γ k)
  set Q : ℝ := K1 ^ 6 * EntryAbsSum (γ i) ^ 12 * EntryAbsSum (γ k) ^ 12 * C ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set B' : ℝ := |P.B| with hB'
  have hB0 : 0 ≤ B' := abs_nonneg _
  set E : ℝ := (P.e i : ℝ) + (P.e k : ℝ) with hE
  set A : ℝ := 1 + B' + E with hA
  have hei : (0 : ℝ) ≤ P.e i := Nat.cast_nonneg _
  have hek : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := by positivity
  set K' : ℝ := Q * A ^ 24 * (Nat.factorial 24 : ℝ) * Real.exp 1 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set K0 : ℝ := Q * (1 + B') ^ 24 with hK0
  clear_value Q B' E A K' K0
  have base : ∀ u ∈ UpperHalfPlaneSet₅, ‖fA θ i k (arcOf γ P) u‖ ≤
      Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im)) := by
    intro u hu
    have hb := norm_Phi_mobius_le θ hK10 hK1 (γ i) (γ k) (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu i)
      (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu k)
    have hdi := hC u hu i
    have hdk := hC u hu k
    have e1 : fA θ i k (arcOf γ P) u = Phi θ (moebiusActionComplex (γ i) (P.β u i)) (moebiusActionComplex (γ k) (P.β u k)) := rfl
    rw [e1]
    refine hb.trans ?_
    have hexp : Real.exp (-2 * Real.pi * (E * u.im)) =
        Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im)) *
          Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im)) := by
      rw [← Real.exp_add]; congr 1; rw [hE]; ring
    rw [hexp]
    have hX : 0 ≤ K1 ^ 6 * (EntryAbsSum (γ i) * (1 + ‖P.β u i‖)) ^ 12 *
        (EntryAbsSum (γ k) * (1 + ‖P.β u k‖)) ^ 12 := by positivity
    calc K1 ^ 6 * (EntryAbsSum (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (EntryAbsSum (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          ‖DeltaC (P.β u i)‖ * ‖DeltaC (P.β u k)‖
        ≤ K1 ^ 6 * (EntryAbsSum (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (EntryAbsSum (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          (C * Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im))) *
          (C * Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im))) := by
          rw [mul_assoc _ ‖DeltaC (P.β u i)‖, mul_assoc _ (C * _)]
          apply mul_le_mul_of_nonneg_left _ hX
          exact mul_le_mul hdi hdk (norm_nonneg _) (by positivity)
      _ = _ := by rw [hQ]; ring
  have key : ∀ u ∈ UpperHalfPlaneSet₅, |u.re| ≤ 1 →
      (P.e i + P.e k = 0 → ‖fA θ i k (arcOf γ P) u‖ ≤ K0) ∧
        (1 ≤ P.e i + P.e k → ‖fA θ i k (arcOf γ P) u‖ ≤ K' * Real.exp (-u.im)) := by
    intro u hu hre
    have hy : 0 < u.im := hu
    have hnu : ‖u‖ ≤ 1 + u.im := by
      have h1 := Complex.norm_le_abs_re_add_abs_im u
      rw [abs_of_pos hy] at h1
      exact h1.trans (by linarith only [hre])
    have hbi := beta_norm P hu i
    have hbk := beta_norm P hu k
    rw [← hB'] at hbi hbk
    have hu0 := norm_nonneg u
    have hb := base u hu
    constructor
    · intro h0
      have h1 : P.e i = 0 := by omega
      have h2 : P.e k = 0 := by omega
      have hE0 : E = 0 := by rw [hE, h1, h2]; simp
      rw [h1] at hbi
      rw [h2] at hbk
      simp only [Nat.cast_zero, zero_mul, zero_add] at hbi hbk
      rw [hE0, zero_mul, mul_zero, Real.exp_zero, mul_one] at hb
      refine hb.trans ?_
      rw [hK0]
      apply mul_le_mul_of_nonneg_left _ hQ0
      calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ ((1 + B') * (1 + B')) ^ 12 := by
            apply pow_le_pow_left₀ (by positivity)
            exact mul_le_mul (by linarith only [hbi]) (by linarith only [hbk]) (by positivity)
              (by positivity)
        _ = (1 + B') ^ 24 := by ring
    · intro h1
      have hE1 : 1 ≤ E := by
        rw [hE]; exact_mod_cast h1
      have hpi := Real.pi_gt_three
      have hfi : 1 + ‖P.β u i‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [hbi, hnu, hei, hek, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg hek hy.le,
          mul_nonneg hei hy.le]
      have hfk : 1 + ‖P.β u k‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [hbk, hnu, hei, hek, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg hek hy.le,
          mul_nonneg hei hy.le]
      have hpow : ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ A ^ 24 * (1 + u.im) ^ 24 := by
        calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤
              ((A * (1 + u.im)) * (A * (1 + u.im))) ^ 12 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul hfi hfk (by positivity) (by positivity)
          _ = A ^ 24 * (1 + u.im) ^ 24 := by ring
      have hexpE : Real.exp (-2 * Real.pi * (E * u.im)) ≤ Real.exp (-2 * Real.pi * u.im) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hE1, mul_pos Real.pi_pos hy]
      have hfac : (1 + u.im) ^ 24 ≤ (Nat.factorial 24 : ℝ) * Real.exp (1 + u.im) := by
        have := Real.pow_div_factorial_le_exp (x := 1 + u.im) (by linarith only [hy]) 24
        rw [div_le_iff₀ (by positivity)] at this
        rw [mul_comm]; exact this
      have hlast : Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im) ≤
          Real.exp 1 * Real.exp (-u.im) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hpi, hy]
      refine hb.trans ?_
      calc Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im))
          ≤ Q * (A ^ 24 * ((Nat.factorial 24 : ℝ) * Real.exp (1 + u.im))) *
              Real.exp (-2 * Real.pi * u.im) := by
            apply mul_le_mul _ hexpE (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ hQ0
            exact hpow.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
        _ = Q * A ^ 24 * (Nat.factorial 24 : ℝ) *
              (Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im)) := by ring
        _ ≤ Q * A ^ 24 * (Nat.factorial 24 : ℝ) * (Real.exp 1 * Real.exp (-u.im)) :=
            mul_le_mul_of_nonneg_left hlast (by positivity)
        _ = K' * Real.exp (-u.im) := by rw [hK']; ring
  refine ⟨max K0 K', fun u hu hre => ?_, fun h1 u hu hre => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.e i + P.e k) with h | h
    · exact ((key u hu hre).1 h).trans (le_max_left _ _)
    · have := (key u hu hre).2 h
      have hex : Real.exp (-u.im) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 < u.im := hu; linarith only [this]
      calc _ ≤ K' * Real.exp (-u.im) := this
        _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hex hK'0
        _ ≤ max K0 K' := by rw [mul_one]; exact le_max_right _ _
  · have := (key u hu hre).2 (by omega)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end

end ZilberPinkModularCurves.I.ArcEstimate
