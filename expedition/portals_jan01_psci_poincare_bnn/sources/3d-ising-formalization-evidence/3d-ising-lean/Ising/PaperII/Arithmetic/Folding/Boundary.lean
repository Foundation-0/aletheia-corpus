import Ising.Shared.HighField.Scalar.Aoo
import Ising.PaperII.Pressure.Uniqueness.Main

/-!
# Stage P2S, part 7: Theorem `thm:boundary-stability` as one statement

Paper II, `sections/06-magnetic-field.tex`, lines 225-321; problem 5 of the audit of the main text.

The library proves the clauses separately (`HfScalarMain`, `HfScalarStability`, stage D's
`p2D_fixed_point_family`). Here they are assembled into `p2S_boundary_stability`, in the order of
the paper and in its variables. `p2S_boundaryData_aoo` records that the hypotheses hold for the
library's cubic layer update.

Dictionary. `0 < y ≤ 1` is fixed and `K = p2D_K y = -¼ log y ≥ 0`; `f_y = p2D_f y` on the open unit
disk `𝔻 = ball 0 1`; `ψ_{3D}(y, h) = p2D_psi y h`. The closed ball `D_X` of radius `1/4` is
`{U | ‖U‖ ≤ 1/4}`; `R_t : D_X → D_X` and `c_t : D_X → ℂ`, `|t| ≤ 1/32`, are given by functions
`R : ℂ → X → X`, `c : ℂ → X → ℂ` that are only constrained there. `M_F(t) = 1 - 2 t F'(t)` is
`hfScalarMag F`, and "admissible" is the library's `HfScalarClass F` (`p2D_class_iff`: holomorphic
on `𝔻`, `F(0) = 0`, and (eq:scalar-positivity)).
-/

open Filter Topology Metric

set_option autoImplicit false

universe u

namespace Ising3D

noncomputable section

/-- The hypotheses (eq:boundary-contraction) and (eq:boundary-identification) of Theorem
`thm:boundary-stability` for the maps `R_t : D_X → D_X`, `c_t : D_X → ℂ`, `D_X` the closed ball of
radius `1/4` of `X`. The fixed point `U_*(t)` is not part of the data: it exists and is unique by
contraction (first clause of `p2S_boundary_stability`), and the physical identification
`c_t(U_*(t)) = f_y(t)` is imposed on the fixed point of `R_t` in `D_X`. -/
structure p2S_BoundaryData {X : Type*} [NormedAddCommGroup X] (y : ℝ) (R : ℂ → X → X)
    (c : ℂ → X → ℂ) : Prop where
  /-- `R_t` maps `D_X` into itself for `|t| ≤ 1/32`. -/
  maps_ball : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∀ U : X, ‖U‖ ≤ 1 / 4 → ‖R t U‖ ≤ 1 / 4
  /-- `‖R_t(U) - R_t(W)‖ ≤ ½ ‖U - W‖` on `D_X`, first part of (eq:boundary-contraction). -/
  contraction : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∀ U W : X, ‖U‖ ≤ 1 / 4 → ‖W‖ ≤ 1 / 4 →
    ‖R t U - R t W‖ ≤ 1 / 2 * ‖U - W‖
  /-- `|c_t(U) - c_t(W)| ≤ ‖U - W‖` on `D_X`, second part of (eq:boundary-contraction). -/
  lipschitz : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∀ U W : X, ‖U‖ ≤ 1 / 4 → ‖W‖ ≤ 1 / 4 →
    ‖c t U - c t W‖ ≤ ‖U - W‖
  /-- `c_t(U_*(t)) = f_y(t)` for `|t| < 1/32`, (eq:boundary-identification). -/
  physical : ∀ t : ℂ, ‖t‖ < 1 / 32 → ∀ U : X, ‖U‖ ≤ 1 / 4 → U = R t U → c t U = p2D_f y t

/-- The fixed points `U_*(t)` exist and are unique by contraction, and with them the hypotheses of
`thm:boundary-stability` are the interface `HfScalarInterface` of the library. -/
theorem p2S_interface {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {y : ℝ} {R : ℂ → X → X} {c : ℂ → X → ℂ} (hD : p2S_BoundaryData y R c) :
    ∃ uStar : ℂ → X, HfScalarInterface (p2D_K y) R c uStar ∧
      ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∃! U : X, ‖U‖ ≤ 1 / 4 ∧ U = R t U := by
  obtain ⟨uStar, h1, h2⟩ := p2D_fixed_point_family R hD.maps_ball hD.contraction
  refine ⟨uStar, ⟨hD.maps_ball, hD.contraction, hD.lipschitz, fun t ht ↦ (h1 t ht.le).1,
    fun t ht ↦ (h1 t ht.le).2, fun t ht ↦ ?_⟩, fun t ht ↦ ⟨uStar t, h1 t ht, fun U hU ↦ ?_⟩⟩
  · exact (hD.physical t ht (uStar t) (h1 t ht.le).1 (h1 t ht.le).2).symm
  · exact h2 t ht U hU.1 hU.2

/-- The suprema (eq:boundary-residuals) bound the residuals pointwise. -/
theorem p2S_residual_le {X : Type*} [NormedAddCommGroup X] {R : ℂ → X → X} {c : ℂ → X → ℂ}
    {F : ℂ → ℂ} {v : ℂ → X} {r₀ ε η : ℝ}
    (hb : BddAbove ((fun t : ℂ ↦ ‖v t - R t (v t)‖) '' closedBall 0 r₀) ∧
      BddAbove ((fun t : ℂ ↦ ‖F t - c t (v t)‖) '' closedBall 0 r₀))
    (hε : ε = sSup ((fun t : ℂ ↦ ‖v t - R t (v t)‖) '' closedBall 0 r₀))
    (hη : η = sSup ((fun t : ℂ ↦ ‖F t - c t (v t)‖) '' closedBall 0 r₀)) :
    (∀ t : ℂ, ‖t‖ ≤ r₀ → ‖v t - R t (v t)‖ ≤ ε) ∧ ∀ t : ℂ, ‖t‖ ≤ r₀ → ‖F t - c t (v t)‖ ≤ η := by
  subst hε hη
  exact ⟨fun t ht ↦ le_csSup hb.1 ⟨t, mem_closedBall_zero_iff.2 ht, rfl⟩,
    fun t ht ↦ le_csSup hb.2 ⟨t, mem_closedBall_zero_iff.2 ht, rfl⟩⟩

/-- **Theorem `thm:boundary-stability`, as a whole** (`06`, lines 225-289).

*First conjunct.* Let `0 < y ≤ 1` and assume (eq:boundary-contraction),
(eq:boundary-identification) (`p2S_BoundaryData y R c`). The fixed point `U_*(t)` exists and is
unique. Let `F` be holomorphic on `𝔻` with `F(0) = 0`.

* *Exact data.* If near zero there is a family `U(t)` with `‖U(t)‖ → 0`, `U(t) = R_t(U(t))` and
  `F(t) = c_t(U(t))`, then `F = f_y` on `𝔻` and `3K + F(1⁻) = ψ_{3D}(y, 0)`. (No positivity of `F`
  and no regularity of `U` is assumed.)
* *Approximate data.* If `F` is admissible, the real radial limit `F(1⁻)` exists. Let
  `0 < r₀ < 1/32`, `v(t) ∈ D_X` on `|t| ≤ r₀` (no continuity assumed), and let `ε`, `η`, `δ` be the
  residuals (eq:boundary-residuals); the suprema are finite. Then (eq:scalar-stability) holds for
  `r₀ < r < R < 1`, pointwise and for the supremum over `|t| ≤ r`; (eq:scalar-endpoint) holds for
  `0 < h < A/2`, `A = log(1/r₀)`, `θ_h = h/(A - h)`; and zero residual gives `F = f_y` on `𝔻` and
  equality of the pressures at every field, zero field included.

*Second conjunct.* For fixed `r₀` the endpoint error is `O(log log(1/δ)/log(1/δ))` as `δ ↓ 0`,
uniformly in `K` (and in `X`, `R`, `c`, `F`, `v`): the constants `C`, `δ₀` depend on `r₀` only. -/
theorem p2S_boundary_stability :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (y : ℝ),
      0 < y → y ≤ 1 → ∀ (R : ℂ → X → X) (c : ℂ → X → ℂ), p2S_BoundaryData y R c →
      (∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∃! U : X, ‖U‖ ≤ 1 / 4 ∧ U = R t U) ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → F 0 = 0 →
        (∀ U : ℂ → X, Tendsto (fun t ↦ ‖U t‖) (𝓝 0) (𝓝 0) →
          (∀ᶠ t in 𝓝 (0 : ℂ), U t = R t (U t)) → (∀ᶠ t in 𝓝 (0 : ℂ), F t = c t (U t)) →
          Set.EqOn F (p2D_f y) (ball 0 1) ∧
          ∃ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) ∧
            3 * p2D_K y + ℓ = p2D_psi y 0) ∧
        (HfScalarClass F →
          ∃ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) ∧
            ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 / 32 → ∀ v : ℂ → X, (∀ t : ℂ, ‖t‖ ≤ r₀ → ‖v t‖ ≤ 1 / 4) →
            ∀ ε η δ : ℝ, ε = sSup ((fun t : ℂ ↦ ‖v t - R t (v t)‖) '' closedBall 0 r₀) →
              η = sSup ((fun t : ℂ ↦ ‖F t - c t (v t)‖) '' closedBall 0 r₀) → δ = η + 2 * ε →
              (BddAbove ((fun t : ℂ ↦ ‖v t - R t (v t)‖) '' closedBall 0 r₀) ∧
                BddAbove ((fun t : ℂ ↦ ‖F t - c t (v t)‖) '' closedBall 0 r₀)) ∧
              (∀ r ρ : ℝ, r₀ < r → r < ρ → ρ < 1 → ∀ θ : ℝ,
                θ = Real.log (ρ / r) / Real.log (ρ / r₀) →
                (∀ t : ℂ, ‖t‖ ≤ r →
                  ‖F t - p2D_f y t‖ ≤ δ ^ θ * (-2 * Real.log (1 - ρ)) ^ (1 - θ)) ∧
                sSup ((fun t : ℂ ↦ ‖F t - p2D_f y t‖) '' closedBall 0 r) ≤
                  δ ^ θ * (-2 * Real.log (1 - ρ)) ^ (1 - θ)) ∧
              (∀ A h θ : ℝ, A = Real.log (1 / r₀) → θ = h / (A - h) → 0 < h → h < A / 2 →
                |3 * p2D_K y + ℓ - p2D_psi y 0| ≤
                  h + δ ^ θ * (-2 * Real.log (1 - Real.exp (-h))) ^ (1 - θ)) ∧
              (δ = 0 → Set.EqOn F (p2D_f y) (ball 0 1) ∧
                (∀ h : ℝ, 0 < h → F ((Real.exp (-2 * h) : ℝ) : ℂ) =
                  ((p2D_psi y h - 3 * p2D_K y - h : ℝ) : ℂ)) ∧
                3 * p2D_K y + ℓ = p2D_psi y 0))) ∧
    ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 / 32 → ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (y : ℝ),
        0 < y → y ≤ 1 → ∀ (R : ℂ → X → X) (c : ℂ → X → ℂ), p2S_BoundaryData y R c →
        ∀ F : ℂ → ℂ, HfScalarClass F → ∀ v : ℂ → X, (∀ t : ℂ, ‖t‖ ≤ r₀ → ‖v t‖ ≤ 1 / 4) →
        ∀ δ : ℝ, δ = sSup ((fun t : ℂ ↦ ‖F t - c t (v t)‖) '' closedBall 0 r₀) +
            2 * sSup ((fun t : ℂ ↦ ‖v t - R t (v t)‖) '' closedBall 0 r₀) →
          0 < δ → δ < δ₀ →
          ∀ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) →
            |3 * p2D_K y + ℓ - p2D_psi y 0| ≤
              C * (Real.log (Real.log (1 / δ)) / Real.log (1 / δ)) := by
  refine ⟨?_, ?_⟩
  · intro X _ _ _ y hy0 hy1 R c hD
    obtain ⟨hK, -, -⟩ := p2D_K_spec hy0 hy1
    obtain ⟨uStar, hI, hex⟩ := p2S_interface hD
    refine ⟨hex, fun F hF hF0 ↦ ⟨fun U hU0 hUfix hUF ↦ ?_, fun hcl ↦ ?_⟩⟩
    · obtain ⟨h1, h2, h3, -⟩ := hfScalar_G2_uniqueness hK R c uStar hI.maps_ball hI.contraction
        hI.scalar_lipschitz hI.star_mem hI.star_fixed hI.physical F hF hF0 U hU0 hUfix hUF
      exact ⟨fun t ht ↦ h1 t (mem_ball_zero_iff.1 ht), _, h2, by
        change _ = isoPressure (p2D_K y)
        ring⟩
    · have hlim := (hfScalar_G1_class hcl (p2D_K y)).1
      refine ⟨hfScalarRadial F, hlim, fun r₀ hr₀ hr₀' v hv ε η δ hε hη hδ ↦ ?_⟩
      have hbdd := hfScalar_residual_bddAbove hK hI hF hr₀' hv
      obtain ⟨hε1, hη1⟩ := p2S_residual_le hbdd hε hη
      have hpt : ∀ r ρ : ℝ, r₀ < r → r < ρ → ρ < 1 → ∀ t : ℂ, ‖t‖ ≤ r →
          ‖F t - p2D_f y t‖ ≤ δ ^ (Real.log (ρ / r) / Real.log (ρ / r₀)) *
            (-2 * Real.log (1 - ρ)) ^ (1 - Real.log (ρ / r) / Real.log (ρ / r₀)) := by
        intro r ρ hr hrρ hρ t ht
        rw [hδ]
        exact hfScalar_interior_bound hK hI hF hF0 hcl.mag_re_nonneg hr₀ hr₀' hv hε1 hη1 hr hrρ
          hρ ht
      refine ⟨hbdd, fun r ρ hr hrρ hρ θ hθ ↦ ?_, fun A h θ hA hθ hh hhA ↦ ?_, fun hδ0 ↦ ?_⟩
      · subst hθ
        refine ⟨hpt r ρ hr hrρ hρ, csSup_le ?_ ?_⟩
        · exact ((nonempty_closedBall.2 (hr₀.trans hr).le).image _)
        · rintro _ ⟨t, ht, rfl⟩
          exact hpt r ρ hr hrρ hρ t (mem_closedBall_zero_iff.1 ht)
      · subst hθ hA
        rw [hδ]
        exact hfScalar_zero_field_bound hK hI hcl hr₀ hr₀' hv hε1 hη1 hh hhA
      · have h0ε : 0 ≤ ε := (norm_nonneg _).trans (hε1 0 (by rw [norm_zero]; exact hr₀.le))
        have h0η : 0 ≤ η := (norm_nonneg _).trans (hη1 0 (by rw [norm_zero]; exact hr₀.le))
        have hEq : Set.EqOn F (p2D_f y) (ball 0 1) :=
          hfScalar_eqOn_of_witnesses hK hI hF hr₀ hr₀' fun δ' hδ' ↦
            ⟨v, ε, η, hv, hε1, hη1, by linarith⟩
        obtain ⟨h1, h2⟩ := p2D_field_of_eqOn hy0 hy1 hEq
        refine ⟨hEq, fun h hh ↦ ?_, ?_⟩
        · have h3 := h1 h hh.ne'
          rwa [abs_of_pos hh] at h3
        · have h3 := Complex.ofReal_injective (tendsto_nhds_unique hlim h2)
          rw [h3]
          ring
  · intro r₀ hr₀ hr₀'
    have hA : 0 < Real.log (1 / r₀) := Real.log_pos (by
      rw [lt_div_iff₀ hr₀]
      linarith)
    refine ⟨Real.log (1 / r₀) + 4, Real.exp (-Real.exp 1), by positivity, Real.exp_pos _, ?_⟩
    intro X _ _ _ y hy0 hy1 R c hD F hcl v hv δ hδ hδ0 hδ1 ℓ hℓ
    obtain ⟨hK, -, -⟩ := p2D_K_spec hy0 hy1
    obtain ⟨uStar, hI, -⟩ := p2S_interface hD
    have hbdd := hfScalar_residual_bddAbove hK hI hcl.differentiableOn hr₀' hv
    obtain ⟨hε1, hη1⟩ := p2S_residual_le hbdd rfl rfl
    have hℓ1 : ℓ = hfScalarRadial F := Complex.ofReal_injective
      (tendsto_nhds_unique hℓ (hfScalar_G1_class hcl (p2D_K y)).1)
    have hL : Real.exp 1 ≤ Real.log (1 / δ) := by
      rw [one_div, Real.log_inv]
      have h1 := Real.log_lt_log hδ0 hδ1
      rw [Real.log_exp] at h1
      linarith
    subst hℓ1 hδ
    exact hfScalar_zero_field_log_modulus hK hI hcl hr₀ hr₀' hv hε1 hη1 hδ0 hL

/-- The hypotheses of `thm:boundary-stability` hold for the library's cubic layer update
`aooR (e^{-2K})`, `aooC (e^{-2K})` on the space `AooX`, for every `0 < y ≤ 1` (`06`, lines 238-241:
"For the cubic layer update these are the hypotheses supplied by the construction"; the library
proves them in `aoo_interface`). In particular they are satisfiable. -/
theorem p2S_boundaryData_aoo {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    p2S_BoundaryData y (aooR (Real.exp (-2 * p2D_K y))) (aooC (Real.exp (-2 * p2D_K y))) := by
  have hI := aoo_interface (p2D_K_spec hy0 hy1).1
  refine ⟨hI.maps_ball, hI.contraction, hI.scalar_lipschitz, fun t ht U hU hfix ↦ ?_⟩
  rw [hfScalarInterface_fixed_eq hI ht hU hfix]
  exact (hI.physical t ht).symm

end

end Ising3D
