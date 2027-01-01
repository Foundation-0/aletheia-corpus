import Ising.PaperI.ComplexAnalysis.Coverings.CoverConn
import Ising.PaperI.ComplexAnalysis.Coverings.CoverProper
import Ising.PaperI.ComplexAnalysis.Coverings.CoverLocal
import Ising.PaperI.ComplexAnalysis.GreenFunctions.GreenSum
import Ising.PaperI.ComplexAnalysis.GreenFunctions.GreenLower
import Ising.PaperI.ComplexAnalysis.GreenFunctions.GreenSchwarz
import Ising.PaperI.ComplexAnalysis.GreenFunctions.GreenExist

/-!
# Lemmas `lem:cover` and `lem:green` (glue; no unproved step of its own)

`manuscript/ising_obstructions_combined.tex` l.2401-2487.

* `combRS_lem_cover` (Lemma `lem:cover`, finite-covering realization): from the monic minimal
  relation (`artAlg_exists_minRel`), the discreteness of the bad set (`artAlg_bad_discrete`), the
  Puiseux data (`combRS_puiseux_exists`) and the concrete surface `combRS_Pt D` with the stage
  results of `CombRSSpace*.lean` and `CombRSCover*.lean`.
* `combRS_lem_green_lower`, `combRS_lem_green_schwarz`: the two estimates of Lemma `lem:green` for
  every Green function (no existence claim).
* `combRS_lem_green` (Lemma `lem:green`, literal reading): for every sufficiently large `R` the
  Green function of `S_R` with pole `p` exists and is unique, its regular part satisfies
  `r_R ≥ c log R - C`, and `|a| ≤ M e^{-k r_R}` for every `h` as in the lemma. No regularity of
  the radius is assumed: the existence proof uses the global barrier `log (R/|π|)` and the lower
  bound uses the fibre-sum identity, neither of which needs a smooth boundary.
* `combRS_lem_cover_green`: the surface of Lemma `lem:cover` satisfies the hypotheses
  `combRS_CoverData` of Lemma `lem:green`, so both lemmas chain as in Proposition `prop:arith`.
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

/-- **Lemma `lem:cover` (finite-covering realization)** (l.2401-2403). If a convergent germ
`f ∈ ℂ[[z]]` is algebraic over the field of functions meromorphic on `ℂ`, there are a connected
Riemann surface `S`, a proper holomorphic map `π : S → ℂ` with fibres of at most `d` points, a
meromorphic function `υ` on `S` and a point `p ∈ π⁻¹(0)` with `dπ_p ≠ 0` (`π` a local coordinate
at `p`) at which `υ = f ∘ π`. -/
theorem combRS_lem_cover (f : PowerSeries ℂ)
    (hconv : ∃ ρ : ℝ, 0 < ρ ∧ Summable fun k ↦ ‖PowerSeries.coeff k f‖ * ρ ^ k)
    (halg : ¬ artMerTranscendental f) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : ConnectedSpace S)
      (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) ω S)
      (π : S → ℂ) (υ : S → ℂ) (p : S) (d : ℕ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) π ∧ IsProperMap π ∧
      (∀ z : ℂ, (π ⁻¹' {z}).encard ≤ d) ∧
      (∀ q, combRS_MMeromorphicAt υ q) ∧
      π p = 0 ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ) π p ≠ 0 ∧ IsLocalHomeomorphOn π {p} ∧
      ∀ᶠ q in 𝓝 p, υ q = artMerSum f (π q) := by
  obtain ⟨n, -, a, hrel⟩ := artAlg_exists_minRel f halg
  have hF : AnalyticAt ℂ (artMerSum f) 0 := combRS_analyticAt_sum f hconv
  have hbad := artAlg_bad_discrete hF hrel
  obtain ⟨D⟩ := combRS_puiseux_exists a hrel.1 hbad
  obtain ⟨p, υ, hp0, hpd, hploc, -, hmer, hpexp⟩ :=
    combRS_coverLocal_basePt_exists_val D hF hrel.2.1
  have := combRS_connectedSpace D hrel hF
  exact ⟨combRS_Pt D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    combRS_proj D, υ, p, n, combRS_proj_mdifferentiable D, combRS_isProperMap D hbad,
    combRS_fiber_encard_le D, hmer, hp0, hpd, hploc, hpexp⟩

section Green

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

/-- **Lemma `lem:green`, lower bound for the regular part** (l.2437, l.2460-2473): there are
`c > 0`, `C` and `R₀` with `c log R - C ≤ r` for every Green function of `S_R` with pole `p` and
regular part `r`, `R ≥ R₀`. -/
theorem combRS_lem_green_lower (hπ : combRS_CoverData π p) :
    ∃ c : ℝ, 0 < c ∧ ∃ C R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ (g : S → ℝ) (r : ℝ), combRS_IsGreenFn π p R g r → c * Real.log R - C ≤ r := by
  obtain ⟨z₀, hz0, hz1, hreg, A, hA, B, R₀, hle⟩ := combRS_fiberSum_le_regular hπ
  refine ⟨1 / A, by positivity, B + Real.log ‖z₀‖ / A, max R₀ 1, fun R hR g r hg ↦ ?_⟩
  have hR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR
  have hR₁ : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hzR : z₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    linarith
  have heq := combRS_fiberSum_eq hπ (by linarith) hg z₀ hzR hz0 hreg
  have h := hle R hR₀ g r hg
  rw [heq] at h
  have h' : (Real.log R - Real.log ‖z₀‖) / A ≤ r + B := by
    rw [div_le_iff₀ hA]
    linarith
  have hrw : 1 / A * Real.log R - (B + Real.log ‖z₀‖ / A) =
      (Real.log R - Real.log ‖z₀‖) / A - B := by
    field_simp
    ring
  linarith

/-- **Lemma `lem:green`, leading-coefficient bound** (l.2437, l.2475-2486). If `g` is a Green
function of `S_R` with pole `p` and regular part `r`, `h` is holomorphic on a neighbourhood `U` of
`closure S_R` with `‖h‖ ≤ M` there and `h = a zᵏ + O(zᵏ⁺¹)` at `p` in the coordinate `z = π`
(`h = πᵏ φ(π)`, `a = φ 0`), then `|a| ≤ M e^{-k r}`. -/
theorem combRS_lem_green_schwarz (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {g : S → ℝ} {r : ℝ} (hg : combRS_IsGreenFn π p R g r) (h : S → ℂ) (U : Set S)
    (hU : IsOpen U) (hUR : closure (combRS_sublevel π R) ⊆ U)
    (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h U) (M : ℝ) (hM : ∀ q ∈ U, ‖h q‖ ≤ M) (k : ℕ)
    (φ : ℂ → ℂ) (hφ : AnalyticAt ℂ φ 0) (hlead : ∀ᶠ q in 𝓝 p, h q = π q ^ k * φ (π q)) :
    ‖φ 0‖ ≤ M * Real.exp (-(k : ℝ) * r) :=
  combRS_schwarz_limit hπ hR hg h M k φ hφ hlead
    (combRS_schwarz_pointwise hπ hR hg h U hU hUR hh M hM k φ hφ hlead)

/-- **Lemma `lem:green` (a Green-function estimate), literal reading** (l.2432-2437). For every
sufficiently large `R` the positive Dirichlet Green function `g_R` of `S_R` with pole `p` exists
and is unique (with its regular part `r_R` in the coordinate `z = π`); `r_R ≥ c log R - C` with
`c > 0` and `C` independent of `R`; and every `h` holomorphic on a neighbourhood of `closure S_R`,
bounded there by `M`, with leading term `a zᵏ` at `p`, satisfies `|a| ≤ M e^{-k r_R}`. The
manuscript's restriction to regular radii is not needed. -/
theorem combRS_lem_green (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∃ (g : S → ℝ) (r : ℝ), combRS_IsGreenFn π p R g r ∧
        (∀ (g' : S → ℝ) (r' : ℝ), combRS_IsGreenFn π p R g' r' →
          r' = r ∧ Set.EqOn g' g (combRS_sublevel π R \ {p})) ∧
        c * Real.log R - C ≤ r ∧
        ∀ (h : S → ℂ) (U : Set S), IsOpen U → closure (combRS_sublevel π R) ⊆ U →
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h U → ∀ M : ℝ, (∀ q ∈ U, ‖h q‖ ≤ M) →
          ∀ (k : ℕ) (φ : ℂ → ℂ), AnalyticAt ℂ φ 0 →
            (∀ᶠ q in 𝓝 p, h q = π q ^ k * φ (π q)) →
              ‖φ 0‖ ≤ M * Real.exp (-(k : ℝ) * r) := by
  obtain ⟨R₁, hex⟩ := combRS_green_exists hπ
  obtain ⟨c, hc, C, R₂, hlow⟩ := combRS_lem_green_lower hπ
  refine ⟨max (max R₁ R₂) 1, c, hc, C, fun R hR ↦ ?_⟩
  have hR₁ : R₁ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR₂ : R₂ ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hR)
  obtain ⟨r, hg⟩ := hex R hR₁
  refine ⟨combRS_greenPerron π p R, r, hg, fun g' r' hg' ↦ combRS_green_unique hπ hRpos hg hg',
    hlow R hR₂ _ r hg, fun h U hU hUR hh M hM k φ hφ hlead ↦ ?_⟩
  exact combRS_lem_green_schwarz hπ hRpos hg h U hU hUR hh M hM k φ hφ hlead

end Green

/-- **Lemmas `lem:cover` and `lem:green` together** (l.2401-2437, as used in `prop:arith`,
l.2499-2541): the surface, map and point of Lemma `lem:cover` satisfy the hypotheses
`combRS_CoverData` of Lemma `lem:green`, hence its literal conclusion. -/
theorem combRS_lem_cover_green (f : PowerSeries ℂ)
    (hconv : ∃ ρ : ℝ, 0 < ρ ∧ Summable fun k ↦ ‖PowerSeries.coeff k f‖ * ρ ^ k)
    (halg : ¬ artMerTranscendental f) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : ConnectedSpace S)
      (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) ω S)
      (π : S → ℂ) (υ : S → ℂ) (p : S),
      combRS_CoverData π p ∧ (∀ q, combRS_MMeromorphicAt υ q) ∧
      (∀ᶠ q in 𝓝 p, υ q = artMerSum f (π q)) ∧
      ∃ R₀ : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ R : ℝ, R₀ ≤ R →
        ∃ (g : S → ℝ) (r : ℝ), combRS_IsGreenFn π p R g r ∧ c * Real.log R - C ≤ r := by
  obtain ⟨S, i₁, i₂, i₃, i₄, i₅, π, υ, p, d, hholo, hprop, hfin, hmer, hp0, hpd, -, hexp⟩ :=
    combRS_lem_cover f hconv halg
  have hπ : combRS_CoverData π p := ⟨hholo, hprop, ⟨d, hfin⟩, hp0, hpd⟩
  obtain ⟨R₀, c, hc, C, hgreen⟩ := combRS_lem_green hπ
  refine ⟨S, i₁, i₂, i₃, i₄, i₅, π, υ, p, hπ, hmer, hexp, R₀, c, hc, C, fun R hR ↦ ?_⟩
  obtain ⟨g, r, hg, -, hlow, -⟩ := hgreen R hR
  exact ⟨g, r, hg, hlow⟩

end

end Ising3D
