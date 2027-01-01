import Ising.Shared.Arithmetic.Algebraization.Schwarz
import Ising.Shared.Arithmetic.Algebraization.Siegel
import Ising.Shared.Arithmetic.MeromorphicFunctions.Conditional

/-!
# Proposition 9.3 of the article (arithmetic algebraisation) and Theorem 1.4

`artAlg_algebraization : artMer_algebraizationStatement` is assembled from the locked stage
statements of Route P (glue only):
* Stage S (`ArtAlgSheets.lean`): a monic minimal relation `artAlg_exists_minRel` and the pole
  clearing `artAlg_pole_clearing` centred at `0`;
* Stage J, part 1 (`ArtAlgSchwarz.lean`): the plane form of Lemma 9.2, `artAlg_schwarz`, which
  rests on Stages S, C (`ArtAlgChains.lean`) and H (`ArtAlgHarnack.lean`);
* Stage J, part 2 (`ArtAlgSiegel.lean`): the transcendence argument `artAlg_siegel`.
The sum of a convergent series is analytic at `0` (`artAlg_analyticAt_sum`).

`artAlg_theorem14` is Theorem 1.4 of the article (`artMer_main_of_algebraization` applied to
`artAlg_algebraization`).
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-- The sum of a rational series with `Σ |f_n| ρⁿ < ∞` (`ρ > 0`) is analytic at `0`: its
coefficients satisfy `|f_n| ≤ S ρ⁻ⁿ`. -/
theorem artAlg_analyticAt_sum (f : ℚ⟦X⟧) {ρ : ℝ} (hρ : 0 < ρ)
    (hconv : Summable fun n ↦ |((coeff n f : ℚ) : ℝ)| * ρ ^ n) :
    AnalyticAt ℂ (artMerSum (map (algebraMap ℚ ℂ) f)) 0 := by
  refine (artMer_hasFPowerSeriesAt _ ⟨∑' n, |((coeff n f : ℚ) : ℝ)| * ρ ^ n, ρ⁻¹,
    inv_pos.mpr hρ, fun n ↦ ?_⟩).analyticAt
  have h₁ : |((coeff n f : ℚ) : ℝ)| * ρ ^ n ≤ ∑' n, |((coeff n f : ℚ) : ℝ)| * ρ ^ n :=
    hconv.le_tsum n fun j _ ↦ by positivity
  rw [coeff_map, eq_ratCast, Complex.norm_ratCast, inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact h₁

/-- **Proposition 9.3 of the article (arithmetic algebraisation).** A convergent `f ∈ ℚ⟦z⟧` with
common denominators `d_N ≤ D^{N+1}` that is algebraic over `Mer(ℂ)` is algebraic over `ℂ(z)`. -/
theorem artAlg_algebraization : artMer_algebraizationStatement := by
  intro f D hD hden ρ hρ hconv halg
  obtain ⟨n, -, a, hrel⟩ := artAlg_exists_minRel _ halg
  refine artAlg_siegel f D hD hden ρ hρ hconv a (fun R ↦ ?_)
    (artAlg_schwarz a (artAlg_analyticAt_sum f hρ hconv) hrel)
  obtain ⟨b, Q, hQ, B, hB⟩ := artAlg_pole_clearing a hrel.1 0 R
  exact ⟨b, Q, hQ, B, fun z hz hzb y hy ↦ by simpa only [sub_zero] using hB z hz hzb y hy⟩

/-- **Transcendence over `Mer(ℂ)` (Theorem 1.4 of the article).** `F, H, G, P`, the energy `u`
(`J ≠ 0`) and every `𝒵` with `𝒵² (1 - z²)³ = 4 G²` are transcendental over `Mer(ℂ)`. -/
theorem artAlg_theorem14 :
    artMerTranscendental artMerF ∧ artMerTranscendental artMerH ∧
      artMerTranscendental artMerG ∧ artMerTranscendental artMerP ∧
      (∀ J : ℂ, J ≠ 0 → artMerTranscendental (artMerEnergy J)) ∧
      ∀ Zs : ℂ⟦X⟧, Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2 → artMerTranscendental Zs :=
  artMer_main_of_algebraization artAlg_algebraization

end Ising3D
