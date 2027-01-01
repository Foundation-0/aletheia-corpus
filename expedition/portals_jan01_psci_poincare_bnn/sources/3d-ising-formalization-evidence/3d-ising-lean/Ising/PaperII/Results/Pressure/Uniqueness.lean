import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Supplements.Connections.Boundary
import Ising.PaperII.DifferentialAlgebra.Layers.Kernels

set_option autoImplicit false

/-!
# Paper II challenge: C16, C17, C19

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`evidence/paper2_2026_12_16/challenge_proofs/compare.py`). The proofs use the
library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

namespace IsingGalois

universe u

/-- On rational polynomials, `toE0` is evaluation at the variable `y` of `ℂ((y))`. -/
theorem chU_aux_toE0_eq (p : ℚ[X]) : toE0 p = aeval (Ising3D.p2Q_yL ℂ) p := by
  have h : toE0 = (aeval (Ising3D.p2Q_yL ℂ) : ℚ[X] →ₐ[ℚ] E0).toRingHom := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · exact congrArg (fun f : ℚ →+* E0 ↦ f a) (Subsingleton.elim (toE0.comp C)
        ((aeval (Ising3D.p2Q_yL ℂ) : ℚ[X] →ₐ[ℚ] E0).toRingHom.comp C))
    · simp [toE0, Ising3D.p2Q_yL]
  rw [h]
  rfl

/-- `B_n` at the variable of `ℂ((y))`, in both files (both vanish for `n = 0` after division
by `n`). -/
theorem chU_aux_toE0_Bpoly (n : ℕ) (hn : 1 ≤ n) :
    toE0 (Bpoly n) = aeval (Ising3D.p2Q_yL ℂ) (Ising3D.exAE_B n) := by
  rw [chU_aux_toE0_eq, ch_Bpoly_eq n hn, aeval_def, aeval_def, eval₂_map]
  congr 1
  exact Subsingleton.elim _ _

/-- The challenge's `𝓕` over `ℂ((y))` is the library's `p2Q_calF` at `y`. -/
theorem chU_aux_calF_map : calF.map toE0 = Ising3D.p2Q_calF E0 (Ising3D.p2Q_yL ℂ) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, calF, Ising3D.p2Q_calF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [smul_eq_C_mul, map_mul, chU_aux_toE0_Bpoly n hn, chU_aux_toE0_eq (C _), aeval_C]
    simp only [aeval_def]
    congr 1
    congr 1
    exact Subsingleton.elim _ _

/-- The challenge's `𝓑` over `ℂ((y))` is the library's `p2Q_calB` at `y`. -/
theorem chU_aux_calB_map : calB.map toE0 = Ising3D.p2Q_calB E0 (Ising3D.p2Q_yL ℂ) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, calB, Ising3D.p2Q_calB, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Ising3D.p2Q_B_zero]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)), chU_aux_toE0_Bpoly n hn]
    simp only [aeval_def]
    congr 1
    exact Subsingleton.elim _ _

/-- The challenge's differential algebraicity is the library's `p2Q_DAlg`. -/
theorem chU_aux_DAlg_of {Gs : E0⟦X⟧} (h : IsDiffAlgebraic Gs) : Ising3D.p2Q_DAlg Gs := by
  obtain ⟨P, hP0, hP⟩ := h
  exact ⟨P, hP0, hP⟩

/-- `K = -¼ log y` in the challenge and in stage P2D. -/
theorem chU_aux_K (y : ℝ) : couplingOf y = Ising3D.p2D_K y := by
  rw [couplingOf, Ising3D.p2D_K]
  ring

/-- For `0 < y ≤ 1` the challenge's pressure is the pressure `p2D_psi` of stage P2D. -/
theorem chU_aux_psi {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (h : ℝ) :
    pressure3D y h = Ising3D.p2D_psi y h := by
  rw [ch_pressure3D_eq y hy0 hy1, Ising3D.p2F_psi3D, Ising3D.p2D_psi, ← ch_couplingOf_eq,
    chU_aux_K]

/-- Functions that agree near `0` have the same Taylor series at `0`. -/
theorem chU_aux_taylor {F G : ℂ → ℂ} (h : F =ᶠ[𝓝 0] G) : taylorAtZero F = taylorAtZero G := by
  refine PowerSeries.ext fun m ↦ ?_
  simp only [taylorAtZero, PowerSeries.coeff_mk]
  rw [(h.iteratedDeriv m).eq_of_nhds]

/-- For `0 < y ≤ 1`, `f_y` agrees with `p2D_f y` near zero. -/
theorem chU_aux_fy_nhds {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    fy y =ᶠ[𝓝 0] Ising3D.p2D_f y :=
  Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) (ch_fy_eq y hy0 hy1)

/-- `t = e^{-2h}` lies in the unit disk for `h > 0`. -/
theorem chU_aux_exp_mem {h : ℝ} (hh : 0 < h) : ((Real.exp (-2 * h) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_lt_one_iff.2 (by linarith)

/-- An exact representation in the challenge's sense is one in the sense of stage P2D. -/
theorem chU_aux_isRep {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {F : ℂ → ℂ}
    (hF : IsExactRepresentation y F) : Ising3D.p2D_IsRep y F :=
  ⟨hF.1, hF.2.mono fun h hh ↦ by rw [hh, chU_aux_K, chU_aux_psi hy0 hy1]⟩

/-- The coefficients `[y^k] B_n` in both files. -/
theorem chU_aux_coeff (n k : ℕ) (hn : 1 ≤ n) :
    ((Bpoly n).coeff k : ℝ) = (Ising3D.exAR_arr n k : ℝ) := by
  rw [ch_Bpoly_eq n hn, coeff_map, Ising3D.exAR_arr]
  simp

/-- The coefficients `[y^k] B_{n+1}` in both files, as a rewriting rule. -/
theorem chU_aux_coeff_succ (n k : ℕ) :
    ((Bpoly (n + 1)).coeff k : ℝ) = (Ising3D.exAR_arr (n + 1) k : ℝ) :=
  chU_aux_coeff (n + 1) k (Nat.le_add_left 1 n)

/-- For `y < 1`, the extraction of the challenge at a solution `T` of the inversion equation is
the library's `p2D_extract`. -/
theorem chU_aux_extract {y : ℝ} (hy1 : y < 1) (T : ℂ⟦X⟧)
    (hT : PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2) (F : ℂ → ℂ)
    (n : ℕ) :
    (n : ℂ) * PowerSeries.coeff n (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T) =
      Ising3D.p2D_extract (((1 - y : ℝ)) : ℂ) (Ising3D.p2D_taylor F) n := by
  have hc : ((1 - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hy1.ne')
  rw [Ising3D.p2D_tinv_unique _ hc T hT, Ising3D.p2D_extract, PowerSeries.logOf_eq,
    add_sub_cancel_left]
  rfl

/-- The challenge's admissibility is the library's class `HfScalarClass`. -/
theorem chU_aux_class {F : ℂ → ℂ} (hF : IsAdmissible F) : Ising3D.HfScalarClass F :=
  ⟨hF.differentiableOn, hF.map_zero, hF.re_nonneg, fun s hs0 hs1 ↦ (hF.real_unit s hs0 hs1).1,
    fun s hs0 hs1 ↦ (hF.real_unit s hs0 hs1).2.2⟩

/-- The challenge's boundary data are the library's `p2S_BoundaryData`. -/
theorem chU_aux_boundaryData {X : Type*} [NormedAddCommGroup X] {y : ℝ} (hy0 : 0 < y)
    (hy1 : y ≤ 1) {R : ℂ → X → X} {c : ℂ → X → ℂ} (hD : BoundaryData y R c) :
    Ising3D.p2S_BoundaryData y R c :=
  ⟨hD.maps_ball, hD.contraction, hD.lipschitz, fun t ht U hU hfix ↦
    (hD.physical t ht U hU hfix).trans
      (ch_fy_eq y hy0 hy1 (mem_ball_zero_iff.2 (ht.trans (by norm_num))))⟩

/-- On a closed disk of radius `r < 1`, the residual of `F` against `f_y` is that against
`p2D_f y`. -/
theorem chU_aux_image {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (F : ℂ → ℂ) {r : ℝ} (hr : r < 1) :
    (fun t : ℂ ↦ ‖F t - fy y t‖) '' closedBall 0 r =
      (fun t : ℂ ↦ ‖F t - Ising3D.p2D_f y t‖) '' closedBall 0 r := by
  refine Set.image_congr fun t ht ↦ ?_
  rw [ch_fy_eq y hy0 hy1 (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 ht).trans_lt hr))]

/-- **C16 (Theorem `thm:pressure-uniqueness`, uniqueness of the pressure and of the integer
coefficients).**

1. For `0 < y ≤ 1` the normalized pressure `f_y(t) = ψ_3D(y, h) - 3K - h`, `t = e^{-2h}`, `h > 0`
   (eq:physical-germ), extends holomorphically to the disk `|t| < 1` with `f_y(0) = 0`, and its
   Taylor series at zero determines the pressure at every real field, including `h = 0`: every
   function holomorphic on the disk with the same Taylor series gives `ψ_3D(y, h)` for `h ≠ 0`
   and, as `t ↑ 1`, at `h = 0`.
2. For `0 < y < 1` every exact representation of this pressure gives the same coefficients after
   the change of variable `ξ = (1 - y)t/(1 + t)²`: with `t_y(ξ)` the local inverse, `t_y(0) = 0`,
   `B_n(y) = n [ξ^n] {log(1 + t_y(ξ)) - f_y(t_y(ξ))}` (eq:universal-rows).
3. The normalized pressures for `y` in any infinite subset of `(0, 1)` determine every coefficient
   `a_{n,k} = [y^k] B_n(y)`.
4. Conversely the array `(a_{n,k})` determines the pressure at all `0 < y ≤ 1` and all real fields.
-/
theorem pressure_uniqueness :
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      (AnalyticOnNhd ℂ (fy y) (ball 0 1) ∧ fy y 0 = 0 ∧
        ∀ h : ℝ, 0 < h → fy y ((Real.exp (-2 * h) : ℝ) : ℂ) =
          ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → taylorAtZero F = taylorAtZero (fy y) →
        (∀ h : ℝ, h ≠ 0 → F ((Real.exp (-2 * |h|) : ℝ) : ℂ) =
          ((pressure3D y h - 3 * couplingOf y - |h| : ℝ) : ℂ)) ∧
        Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1)
          (𝓝 ((pressure3D y 0 - 3 * couplingOf y : ℝ) : ℂ))) ∧
    (∀ y : ℝ, 0 < y → y < 1 →
      (∃ T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 ∧
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2) ∧
      ∀ T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 →
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2 →
        ∀ F : ℂ → ℂ, IsExactRepresentation y F → ∀ n : ℕ, 1 ≤ n →
          (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T) =
            ((Bval n y : ℝ) : ℂ)) ∧
    (∀ S : Set ℝ, S.Infinite → S ⊆ Set.Ioo 0 1 →
      ∀ F : ℝ → ℂ → ℂ, (∀ y ∈ S, IsExactRepresentation y (F y)) →
      ∀ T : ℝ → ℂ⟦X⟧, (∀ y ∈ S, PowerSeries.constantCoeff (T y) = 0 ∧
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T y = PowerSeries.X * (1 + T y) ^ 2) →
      ∀ a : ℕ → ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → ∀ y ∈ S,
          ((∑ k ∈ Finset.range (2 * n + 1), a n k * y ^ k : ℝ) : ℂ) =
            (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T y) - (taylorAtZero (F y)).subst (T y))) →
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → a n k = ((Bpoly n).coeff k : ℝ)) ∧
    ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦
          (∑ k ∈ Finset.range (2 * (n + 1) + 1), ((Bpoly (n + 1)).coeff k : ℝ) * y ^ k) /
            ((n : ℝ) + 1) * xiOf y h ^ (n + 1))
        (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y - pressure3D y h) := by
  have LP := Ising3D.p2D_pressure_uniqueness
  refine ⟨fun y hy0 hy1 ↦ ?_, fun y hy0 hy1 ↦ ?_,
    fun S hS hS01 F hF T hT a ha n hn k hk ↦ ?_, fun y hy0 hy1 h ↦ ?_⟩
  · obtain ⟨⟨hA, h0, hphys⟩, htay, hdet⟩ := LP.1 y hy0 hy1
    have hfy := ch_fy_eq y hy0 hy1
    have hpsi := chU_aux_psi hy0 hy1
    refine ⟨⟨hA.congr isOpen_ball hfy.symm, (hfy (mem_ball_self one_pos)).trans h0,
      fun h hh ↦ ?_⟩, fun F hF hT ↦ ?_⟩
    · rw [hfy (chU_aux_exp_mem hh), hphys h hh, chU_aux_K, hpsi]
    · obtain ⟨h1, h2⟩ :=
        hdet F hF (hT.trans ((chU_aux_taylor (chU_aux_fy_nhds hy0 hy1)).trans htay))
      simp only [chU_aux_K, hpsi]
      exact ⟨h1, h2⟩
  · have hc : ((1 - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hy1.ne')
    obtain ⟨hs0, hs1, -⟩ := Ising3D.p2D_tinv_spec _ hc
    refine ⟨⟨_, hs0, hs1⟩, fun T _ hT F hF n hn ↦ ?_⟩
    rw [ch_Bval_eq n hn, chU_aux_extract hy1 T hT F n]
    exact LP.2.1 y hy0 hy1 F (chU_aux_isRep hy0 hy1.le hF) n hn
  · have hF' : ∀ y ∈ S, Ising3D.p2D_IsRep y (F y) :=
      fun y hy ↦ chU_aux_isRep (hS01 hy).1 (hS01 hy).2.le (hF y hy)
    rw [LP.2.2.1 S hS hS01 F hF' a (fun n hn y hy ↦ (ha n hn y hy).trans
      (chU_aux_extract (hS01 hy).2 (T y) (hT y hy).2 (F y) n)) n hn k hk, chU_aux_coeff n k hn]
  · have H := LP.2.2.2 y hy0 hy1 h
    rw [← chU_aux_psi hy0 hy1] at H
    simpa only [xiOf, chU_aux_coeff_succ] using H

/-- **C17 (Theorem `thm:boundary-stability`, uniqueness and stability of the physical pressure).**
Let `X` be a complex Banach space, `R_t`, `c_t` (`|t| ≤ 1/32`) satisfy (eq:boundary-contraction)
and (eq:boundary-identification), and `F` be holomorphic on the disk with `F(0) = 0`.

* The fixed point `U_*(t)` exists and is unique.
* *Exact data.* If near zero (for `t ≠ 0`) there is a family `U(t)` with `‖U(t)‖ → 0`,
  `U(t) = R_t(U(t))` and `F(t) = c_t(U(t))`, then `F = f_y` on the disk and
  `3K + F(1⁻) = ψ_3D(y, 0)`.
* *Approximate data.* If `F` is admissible, its radial limit `F(1⁻)` exists, and for
  `0 < r₀ < 1/32`, `v(t) ∈ D_X` on `|t| ≤ r₀` and `ε, η, δ = η + 2ε` as in
  (eq:boundary-residuals): (eq:scalar-stability) for `r₀ < r < R < 1`,
  `θ = log(R/r)/log(R/r₀)`, and (eq:scalar-endpoint) for `0 < h < A/2`, `A = log(1/r₀)`,
  `θ_h = h/(A - h)`; zero residual gives equality up to and including zero field.
* For fixed `r₀` the endpoint error is `O(log log(1/δ)/log(1/δ))` as `δ ↓ 0`, uniformly in `K`. -/
theorem boundary_stability :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (y : ℝ),
      0 < y → y ≤ 1 → ∀ (R : ℂ → X → X) (c : ℂ → X → ℂ), BoundaryData y R c →
      (∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∃! U : X, ‖U‖ ≤ 1 / 4 ∧ U = R t U) ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → F 0 = 0 →
        (∀ U : ℂ → X, Tendsto (fun t ↦ ‖U t‖) (𝓝[≠] 0) (𝓝 0) →
          (∀ᶠ t in 𝓝[≠] (0 : ℂ), U t = R t (U t)) → (∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = c t (U t)) →
          Set.EqOn F (fy y) (ball 0 1) ∧
          ∃ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) ∧
            3 * couplingOf y + ℓ = pressure3D y 0) ∧
        (IsAdmissible F →
          ∃ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) ∧
            ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 / 32 → ∀ v : ℂ → X,
              (∀ t : ℂ, ‖t‖ ≤ r₀ → ‖v t‖ ≤ 1 / 4) →
            ∀ ε η δ : ℝ, ε = sSup ((fun t : ℂ ↦ ‖v t - R t (v t)‖) '' closedBall 0 r₀) →
              η = sSup ((fun t : ℂ ↦ ‖F t - c t (v t)‖) '' closedBall 0 r₀) → δ = η + 2 * ε →
              (BddAbove ((fun t : ℂ ↦ ‖v t - R t (v t)‖) '' closedBall 0 r₀) ∧
                BddAbove ((fun t : ℂ ↦ ‖F t - c t (v t)‖) '' closedBall 0 r₀)) ∧
              (∀ r ρ : ℝ, r₀ < r → r < ρ → ρ < 1 → ∀ θ : ℝ,
                θ = Real.log (ρ / r) / Real.log (ρ / r₀) →
                (∀ t : ℂ, ‖t‖ ≤ r →
                  ‖F t - fy y t‖ ≤ δ ^ θ * (-2 * Real.log (1 - ρ)) ^ (1 - θ)) ∧
                sSup ((fun t : ℂ ↦ ‖F t - fy y t‖) '' closedBall 0 r) ≤
                  δ ^ θ * (-2 * Real.log (1 - ρ)) ^ (1 - θ)) ∧
              (∀ A h θ : ℝ, A = Real.log (1 / r₀) → θ = h / (A - h) → 0 < h → h < A / 2 →
                |3 * couplingOf y + ℓ - pressure3D y 0| ≤
                  h + δ ^ θ * (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - θ)) ∧
              (δ = 0 → Set.EqOn F (fy y) (ball 0 1) ∧
                (∀ h : ℝ, 0 < h → F ((Real.exp (-2 * h) : ℝ) : ℂ) =
                  ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) ∧
                3 * couplingOf y + ℓ = pressure3D y 0))) ∧
    ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 / 32 → ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (y : ℝ),
        0 < y → y ≤ 1 → ∀ (R : ℂ → X → X) (c : ℂ → X → ℂ), BoundaryData y R c →
        ∀ F : ℂ → ℂ, IsAdmissible F → ∀ v : ℂ → X, (∀ t : ℂ, ‖t‖ ≤ r₀ → ‖v t‖ ≤ 1 / 4) →
        ∀ δ : ℝ, δ = sSup ((fun t : ℂ ↦ ‖F t - c t (v t)‖) '' closedBall 0 r₀) +
            2 * sSup ((fun t : ℂ ↦ ‖v t - R t (v t)‖) '' closedBall 0 r₀) →
          0 < δ → δ < δ₀ →
          ∀ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) →
            |3 * couplingOf y + ℓ - pressure3D y 0| ≤
              C * (Real.log (Real.log (1 / δ)) / Real.log (1 / δ)) := by
  refine ⟨fun X _ _ _ y hy0 hy1 R c hD ↦ ?_, fun r₀ hr₀ hr₀' ↦ ?_⟩
  · have hD' := chU_aux_boundaryData hy0 hy1 hD
    have hfy := ch_fy_eq y hy0 hy1
    obtain ⟨hex, hrest⟩ := (Ising3D.p2S_boundary_stability.{u}).1 X y hy0 hy1 R c hD'
    refine ⟨hex, fun F hF hF0 ↦ ⟨fun U hU0 hfix hFc ↦ ?_, fun hadm ↦ ?_⟩⟩
    · obtain ⟨heq, ℓ, hℓ, hK⟩ :=
        Ising3D.p2Z_boundary_exact_punctured hy0 hy1 hD' hF U hU0 hfix hFc
      refine ⟨heq.trans hfy.symm, ℓ, hℓ, ?_⟩
      rw [chU_aux_K, chU_aux_psi hy0 hy1]
      exact hK
    · obtain ⟨ℓ, hℓ, H⟩ := (hrest F hF hF0).2 (chU_aux_class hadm)
      refine ⟨ℓ, hℓ, fun r₀ hr0 hr032 v hv ε η δ hε hη hδ ↦ ?_⟩
      obtain ⟨hb, h1, h2, h3⟩ := H r₀ hr0 hr032 v hv ε η δ hε hη hδ
      refine ⟨hb, fun r ρ hr hrρ hρ θ hθ ↦ ?_, fun A h θ hA hθ hh0 hh ↦ ?_, fun hδ0 ↦ ?_⟩
      · obtain ⟨h1a, h1b⟩ := h1 r ρ hr hrρ hρ θ hθ
        have hr1 : r < 1 := hrρ.trans hρ
        refine ⟨fun t ht ↦ ?_, ?_⟩
        · rw [hfy (mem_ball_zero_iff.2 (ht.trans_lt hr1))]
          exact h1a t ht
        · rw [chU_aux_image hy0 hy1 F hr1]
          exact h1b
      · rw [chU_aux_K, chU_aux_psi hy0 hy1]
        exact h2 A h θ hA hθ hh0 hh
      · obtain ⟨h3a, h3b, h3c⟩ := h3 hδ0
        refine ⟨h3a.trans hfy.symm, fun h hh ↦ ?_, ?_⟩
        · rw [h3b h hh, chU_aux_K, chU_aux_psi hy0 hy1]
        · rw [chU_aux_K, chU_aux_psi hy0 hy1]
          exact h3c
  · obtain ⟨C, δ₀, hC, hδ₀, H⟩ := (Ising3D.p2S_boundary_stability.{u}).2 r₀ hr₀ hr₀'
    refine ⟨C, δ₀, hC, hδ₀, fun X _ _ _ y hy0 hy1 R c hD F hF v hv δ hδ h0 h1 ℓ hℓ ↦ ?_⟩
    rw [chU_aux_K, chU_aux_psi hy0 hy1]
    exact H X y hy0 hy1 R c (chU_aux_boundaryData hy0 hy1 hD) F (chU_aux_class hF) v hv δ hδ
      h0 h1 ℓ hℓ

/-- **C19 (Corollary `cor:DTkernels` of revision `5e01aa5`, now part of
`thm:magnetic-transcendence`, differential transcendence in `ξ`).** With `y` a constant for `∂_ξ`,
both `𝓕` and `𝓑` are differentially transcendental in `ξ` over `E₀(ξ)`, `E₀ = ℂ((y))`. -/
theorem differential_transcendence :
    ¬ IsDiffAlgebraic (calF.map toE0) ∧ ¬ IsDiffAlgebraic (calB.map toE0) := by
  have H := Ising3D.p2Q_kernels_transcendental (Ising3D.p2Q_transcendental_yL ℂ)
  rw [chU_aux_calF_map, chU_aux_calB_map]
  exact ⟨fun h ↦ H.1 (chU_aux_DAlg_of h), fun h ↦ H.2 (chU_aux_DAlg_of h)⟩

end IsingGalois
