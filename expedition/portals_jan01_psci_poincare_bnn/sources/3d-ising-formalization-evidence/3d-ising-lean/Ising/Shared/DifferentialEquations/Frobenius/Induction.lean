import Ising.Shared.DifferentialEquations.Frobenius.Series
import Ising.Shared.DifferentialEquations.Frobenius.Reduction
import Ising.Shared.DifferentialEquations.Frobenius.Primitive
import Ising.Shared.DifferentialEquations.Frobenius.ExpClass

/-!
# Solutions of Fuchsian `θ`-equations with rational exponents (stage G4)

Induction on the order: a solution, on some `(0, δ)`, of `Σ_{j ≤ n} m_j θ^j f = 0` with
coefficients analytic at `0`, `m_n(0) ≠ 0` and rational exponents lies in the expansion class
`FrobRatExp`.  The step uses the log-free Frobenius solution `y = s^ρ φ` for the largest
exponent `ρ` (`frob_exists_series`), reduction of order `v = θ (f / y)`
(`frobThetaOp_rpow_mul_mul_of_solution`, `frobFuchsRat_red`), the induction hypothesis for
`v`, a `θ`-primitive in the class (`frobRatExp_exists_primitive`) and an integration constant.

This file is glue: it assembles the statements of the stages G1, G2, INT and EXP.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- **G4.** Let `L = Σ_{j ≤ n} m_j θ^j` be Fuchsian at `0` with rational exponents, and let `f`
be analytic on `(0, δ)` with `L f = 0` there.  Then `f` is in the expansion class: near `0⁺` it
is a finite sum `Σ s^λ log^k s · h_{λ,k}(s)` with `λ` rational and `h_{λ,k}` analytic at `0`. -/
theorem frobRatExp_of_frobThetaOp_eq_zero : ∀ (n : ℕ) (m : ℕ → ℝ → ℝ) (R : Multiset ℚ),
    FrobFuchsRat m n R → ∀ (δ : ℝ) (f : ℝ → ℝ), 0 < δ → AnalyticOnNhd ℝ f (Set.Ioo 0 δ) →
      (∀ s ∈ Set.Ioo 0 δ, frobThetaOp m n f s = 0) → FrobRatExp f := by
  intro n
  induction n with
  | zero =>
    intro m R hF δ f hδ hf hode
    -- order `0`: `m_0 f = 0` with `m_0(0) ≠ 0`, so `f = 0` near `0⁺`
    have hne : ∀ᶠ s in 𝓝 (0 : ℝ), m 0 s ≠ 0 :=
      (hF.analyticAt 0 le_rfl).continuousAt.eventually_ne hF.lead_ne
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hne
    refine frobRatExp_of_eqOn (lt_min hr hδ) (fun s hs ↦ ?_) frobRatExp_zero
    have h1 := hode s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    rw [frobThetaOp_zero] at h1
    have h2 : m 0 s ≠ 0 := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_le (min_le_left _ _))
    exact (mul_eq_zero.mp h1).resolve_left h2
  | succ n ih =>
    intro m R hF δ f hδ hf hode
    -- the largest exponent `ρ` and the log-free Frobenius solution `y = x^ρ φ`
    obtain ⟨ρ, hρR, hρmax⟩ := frobFuchsRat_exists_max hF
    obtain ⟨φ, hφ, hφ0, r₀, hr₀, hsol⟩ := frob_exists_series m (n + 1) hF.analyticAt
      hF.lead_ne (ρ : ℝ) (fun _ ↦ 0) analyticAt_const 1
      (frobFuchsRat_eval_add_natCast_ne_zero hF hρmax)
      (by rw [frobFuchsRat_eval_eq_zero hF hρR]; simp)
    have hφne : ∀ᶠ s in 𝓝 (0 : ℝ), AnalyticAt ℝ φ s ∧ φ s ≠ 0 :=
      hφ.eventually_analyticAt.and
        (hφ.continuousAt.eventually_ne (by rw [hφ0]; exact one_ne_zero))
    obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp hφne
    -- the reduced operator of order `n`
    have hF' := frobFuchsRat_red hF hρR hφ hφ0
    set m' : ℕ → ℝ → ℝ := fun k ↦ frobRedCoeff m (n + 1) (ρ : ℝ) φ (k + 1) with hm'
    set δ₁ : ℝ := min δ (min r₀ r₁) with hδ₁
    have hδ₁pos : 0 < δ₁ := lt_min hδ (lt_min hr₀ hr₁)
    have key : ∀ s ∈ Set.Ioo 0 δ₁,
        0 < s ∧ s ∈ Set.Ioo 0 δ ∧ s ∈ Set.Ioo 0 r₀ ∧ AnalyticAt ℝ φ s ∧ φ s ≠ 0 := by
      intro s hs
      have h1 : s < r₁ := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := hball (y := s) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hs.1])
      exact ⟨hs.1, ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩,
        ⟨hs.1, hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩, h2.1, h2.2⟩
    -- `u = f / y` is analytic on `(0, δ₁)`, and `v = θ u` solves the reduced equation
    set u : ℝ → ℝ := fun x ↦ f x / (x ^ (ρ : ℝ) * φ x) with hu
    have hu_an : AnalyticOnNhd ℝ u (Set.Ioo 0 δ₁) := by
      intro s hs
      obtain ⟨hs0, hsδ, -, hφs, hφs0⟩ := key s hs
      exact (hf s hsδ).div ((frob_analyticAt_rpow_const hs0 _).mul hφs)
        (mul_ne_zero (Real.rpow_pos_of_pos hs0 _).ne' hφs0)
    have hfu : ∀ s ∈ Set.Ioo 0 δ₁, f s = s ^ (ρ : ℝ) * (φ s * u s) := by
      intro s hs
      obtain ⟨hs0, -, -, -, hφs0⟩ := key s hs
      have h3 : s ^ (ρ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
      simp only [hu]
      field_simp
    have hv : ∀ s ∈ Set.Ioo 0 δ₁, frobThetaOp m' n (frobTheta u) s = 0 := by
      intro s hs
      obtain ⟨hs0, hsδ, hsr, hφs, -⟩ := key s hs
      have hfe : f =ᶠ[𝓝 s] fun x ↦ x ^ (ρ : ℝ) * (φ x * u x) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
        exact hfu x hx
      have h1 := hode s hsδ
      rw [frobThetaOp_congr m (n + 1) hfe,
        frobThetaOp_rpow_mul_mul_of_solution m n (ρ : ℝ) hs0 hφs (hu_an s hs)
          (by rw [hsol s hsr]; simp)] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Real.rpow_pos_of_pos hs0 _).ne'
    -- induction hypothesis for `v`, then a `θ`-primitive `U` of `v` in the class
    have hvexp : FrobRatExp (frobTheta u) :=
      ih m' _ hF' δ₁ (frobTheta u) hδ₁pos (frobTheta_iterate_analyticOnNhd hu_an 1) hv
    obtain ⟨U, hU, r₂, hr₂, hθU⟩ := frobRatExp_exists_primitive hvexp
    obtain ⟨r₃, hr₃, hUan⟩ := frobRatExp_analyticOnNhd hU
    set δ₂ : ℝ := min δ₁ (min r₂ r₃) with hδ₂
    have hδ₂pos : 0 < δ₂ := lt_min hδ₁pos (lt_min hr₂ hr₃)
    have hsub₁ : Set.Ioo 0 δ₂ ⊆ Set.Ioo 0 δ₁ :=
      fun s hs ↦ ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hsub₂ : Set.Ioo 0 δ₂ ⊆ Set.Ioo 0 r₂ :=
      fun s hs ↦ ⟨hs.1, hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hsub₃ : Set.Ioo 0 δ₂ ⊆ Set.Ioo 0 r₃ :=
      fun s hs ↦ ⟨hs.1, hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    -- the integration constant: `u = U + c` on `(0, δ₂)`
    have hderiv : Set.EqOn (deriv u) (deriv U) (Set.Ioo 0 δ₂) := by
      intro s hs
      have h1 : frobTheta U s = frobTheta u s := hθU s (hsub₂ hs)
      simp only [frobTheta] at h1
      exact (mul_left_cancel₀ hs.1.ne' h1).symm
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
      (hu_an.mono hsub₁).differentiableOn (hUan.mono hsub₃).differentiableOn hderiv
    -- conclusion: `f = x^ρ φ U + c x^ρ φ` on `(0, δ₂)`
    refine frobRatExp_of_eqOn hδ₂pos (fun s hs ↦ ?_)
      (frobRatExp_add (frobRatExp_rpow_mul ρ hφ hU)
        (frobRatExp_rpow_mul_analyticAt ρ (φ := fun s ↦ c * φ s) (analyticAt_const.mul hφ)))
    have h1 : u s = U s + c := hc hs
    rw [hfu s (hsub₁ hs), h1]
    ring

end Ising3D
