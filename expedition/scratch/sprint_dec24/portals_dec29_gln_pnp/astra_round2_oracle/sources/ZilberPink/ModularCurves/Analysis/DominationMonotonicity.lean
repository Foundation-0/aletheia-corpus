import Mathlib
import ZilberPink.ModularCurves.Analysis.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A

open Complex Metric

noncomputable section

def TaylorDominationMono : Prop :=
  ∀ (μ μ' : ℕ) (κ κ' ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ),
    TaylorDomination μ κ ρ f ζ → μ ≤ μ' → κ ≤ κ' → TaylorDomination μ' κ' ρ f ζ

theorem taylorDominationMono_holds : TaylorDominationMono := by
  intro μ μ' κ κ' ρ f ζ h hμ hκ
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  refine ⟨h1.trans hκ, hd, l, hl.trans hμ, ha, fun t ht => ?_⟩
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (mem_closedBall.1 ht)
  calc ‖f t‖ ≤ κ * ‖aC l f ζ‖ * ρ ^ l := hb t ht
    _ ≤ κ' * ‖aC l f ζ‖ * ρ ^ l := by gcongr

theorem one_le_of_taylorDomination {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (h : TaylorDomination μ κ ρ f ζ) : 1 ≤ κ := h.1

def spanCoefficientFun {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (i : Fin (δ + 1)) (q : ℂ) :
    ℂ :=
  ∑ j, w i j * g j q

def taylorCoeffTupleAtZero {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) :
    Fin (K + 1) → Fin (δ + 1) → ℂ :=
  fun k i => aC (k : ℕ) (spanCoefficientFun g w i) 0

def TruncatedExpPolynomial {δ K : ℕ} (e : Fin (K + 1) → Fin (δ + 1) → ℂ) (u : ℂ) : ℂ :=
  ∑ k : Fin (K + 1), ∑ i : Fin (δ + 1), e k i * u ^ (i : ℕ) * ee ((k : ℂ) * u)

def head {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  TruncatedExpPolynomial (taylorCoeffTupleAtZero K g w) u

def A7T : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : Fin (δ + 1) → Fin N → ℂ,
      (∀ u : ℂ, ‖ee u‖ ≤ 1 / 4 →
        ‖polynomialPeriodicSum g w u - head K g w u‖ ≤
          C * ‖taylorCoeffTupleAtZero K g w‖ * ‖ee u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ) ∧
      ((∃ u ∈ UpperHalfPlaneSet₅, polynomialPeriodicSum g w u ≠ 0) → taylorCoeffTupleAtZero K g w ≠ 0)

theorem sfun_eq_sum_pow_mul_phiA {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    polynomialPeriodicSum g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) * spanCoefficientFun g w i (ee u) := rfl

theorem qParamOne_natCast_mul (k : ℕ) (u : ℂ) : ee ((k : ℂ) * u) = ee u ^ k := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem taylorCoeffTupleAtZero_zero {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) :
    taylorCoeffTupleAtZero K g (0 : Fin (δ + 1) → Fin N → ℂ) = 0 := by
  funext k i
  have h0 : spanCoefficientFun g (0 : Fin (δ + 1) → Fin N → ℂ) i = 0 := by
    funext q
    simp [spanCoefficientFun]
  simp only [taylorCoeffTupleAtZero, h0, aC, Pi.zero_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simp

theorem taylorCoeffTupleAtZero_const_ne :
    taylorCoeffTupleAtZero 0 (fun _ : Fin 1 => fun _ : ℂ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) ≠ (0 : Fin 1 → Fin 1 → ℂ) := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [taylorCoeffTupleAtZero, spanCoefficientFun, aC] at h0

end

end ZilberPinkModularCurves.A
