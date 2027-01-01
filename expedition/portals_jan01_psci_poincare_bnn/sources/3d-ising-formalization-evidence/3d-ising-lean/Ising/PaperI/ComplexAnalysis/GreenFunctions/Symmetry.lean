import Ising.PaperI.ComplexAnalysis.GreenFunctions.SymCount

/-!
# Eq. `eq:greenfiber` with the values `g_R(p_i, p)` (audit GNp2, the form used after symmetry)

`manuscript/ising_obstructions_combined.tex`, l.2457-2468. The manuscript derives
`log R = r_R + Σ_{i ≥ 1} e_i g_R(p, p_i)` (eq. `eq:greenfiber`, `combQX_greenfiber`) and then
"combines the symmetry of the Green function with eq:greenfiber", i.e. uses

`log R = r_R + Σ_{i=1}^{l} e_i g_R(p_i, p)`,

where `g_R(·, p)` is the Green function with pole `p` evaluated at the other points `p_i` of
the fibre `π⁻¹(0)`. The symmetry `g_R(a, b) = g_R(b, a)` of the Green function of a Riemann
surface is NOT formalised (see `HANDOFF_QX.md`: it needs Green's second identity on a bordered
surface, or the regularity of the Green function in its pole; neither is in Mathlib or in the
library). The displayed identity itself does not need it: it is the limit `z → 0` of the
library's fibre-sum identity `Σ_{π q = z} g_R(q, p) = log (R/|z|)` (`combRS_fiberSum_eq`).

Proved here: `combQX_greenfiber_sym`, through the estimate `combQX_gs_approx`.

## Proof

Let `g` be a Green function of `S_R` with pole `p`, regular part `r`, `g = -log ‖π‖ + u` near
`p`, `u p = r`, and let `ε > 0`.
1. *Neighbourhoods of the fibre points* (`CombQXGreenSymCount.lean`): the finitely many points
   `q₀ ∈ π⁻¹(0)` have pairwise disjoint open neighbourhoods `V_{q₀}`
   (`Set.Finite.t2_separation`) on which `|g - g(q₀)| < ε` (`q₀ ≠ p`; `g` is harmonic, hence
   continuous, at `q₀`), resp. `g = -log ‖π‖ + u` and `|u - r| < ε` (`q₀ = p`), and such that
   for small `z ≠ 0` the fibre `π⁻¹(z)` has exactly `e_{q₀}` points in `V_{q₀}`
   (`combQX_gs_local_count`; `e_p = 1`, `combQX_gs_ramIdx_base`).
2. *Localisation of the fibre*: `π` is a closed map, so for small `z` the fibre `π⁻¹(z)` lies in
   `⋃ V_{q₀}`.
3. Regular values are dense near `0` (`combRS_nonRegular_finite`); at a small regular `z ≠ 0`,
   `log R - log ‖z‖ = combRS_fiberSum π g z` splits over the `V_{q₀}` (`finsum_mem_biUnion`)
   into `-log ‖z‖ + u(q₁)` (the point `q₁` over `z` near `p`) and sums of `e_{q₀}` values within
   `ε` of `g(q₀)`. Hence `|log R - r - Σ e_{q₀} g(q₀)| ≤ ε (1 + Σ e_{q₀})`; let `ε → 0`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [ConnectedSpace S] in
/-- **Eq. `eq:greenfiber` up to `ε`.** For a Green function `g` of `S_R` with pole `p` and
regular part `r` and every `ε > 0`,
`|log R - (r + Σ e_{q₀} g(q₀))| ≤ ε (1 + Σ e_{q₀})`, the sums over `π⁻¹(0) \ {p}`. -/
theorem combQX_gs_approx (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {g : S → ℝ}
    {r : ℝ} (hg : combRS_IsGreenFn π p R g r) {ε : ℝ} (hε : 0 < ε) :
    |Real.log R - (r + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * g q₀)| ≤
      ε * (1 + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ)) := by
  obtain ⟨d, hd⟩ := hπ.finDeg
  obtain ⟨hharm, -, -, u, hu, hur, hgu⟩ := id hg
  set F0 : Set S := π ⁻¹' {0} with hF0
  have hF0fin : F0.Finite := Set.finite_of_encard_le_coe (hd 0)
  obtain ⟨W, hW, hWdisj⟩ := hF0fin.t2_separation
  set N : S → Set S := fun q₀ ↦ W q₀ ∩ {q | (q₀ = p → (q ≠ p →
      g q = -Real.log ‖π q‖ + u q) ∧ |u q - r| < ε) ∧
      (q₀ ∈ F0 → q₀ ≠ p → |g q - g q₀| < ε)} with hNdef
  have hNnhds : ∀ q₀, N q₀ ∈ 𝓝 q₀ := by
    intro q₀
    refine Filter.inter_mem ((hW q₀).2.mem_nhds (hW q₀).1) ?_
    by_cases hq₀p : q₀ = p
    · rw [hq₀p]
      have h1 : ∀ᶠ q in 𝓝 p, |u q - r| < ε := by
        have hc := combRS_continuousAt_of_mharmonicAt hu
        rw [ContinuousAt, hur] at hc
        filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with q hq
        rwa [Real.dist_eq] at hq
      filter_upwards [eventually_nhdsWithin_iff.1 hgu, h1] with q hq1 hq2
      exact ⟨fun _ ↦ ⟨hq1, hq2⟩, fun _ h ↦ absurd rfl h⟩
    · by_cases hq₀F : q₀ ∈ F0
      · have hq₀R : q₀ ∈ combRS_sublevel π R := by
          show π q₀ ∈ ball (0 : ℂ) R
          rw [Set.mem_singleton_iff.1 hq₀F]
          exact mem_ball_self hR
        have hc := combRS_continuousAt_of_mharmonicAt (hharm q₀ hq₀R hq₀p)
        filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with q hq
        refine ⟨fun h ↦ absurd h hq₀p, fun _ _ ↦ ?_⟩
        rwa [Real.dist_eq] at hq
      · exact Eventually.of_forall fun q ↦ ⟨fun h ↦ absurd h hq₀p, fun h ↦ absurd h hq₀F⟩
  choose V hVo hqV hVN δ hδ hcount using fun q₀ ↦ combQX_gs_local_count hπ q₀ (hNnhds q₀)
  -- localisation of the fibres near `0`
  have hloc : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ q, π q = z → ∃ q₀ ∈ F0, q ∈ V q₀ := by
    have hcl : IsClosed (π '' (⋃ q₀ ∈ F0, V q₀)ᶜ) :=
      hπ.proper.isClosedMap _ (isOpen_biUnion fun q₀ _ ↦ hVo q₀).isClosed_compl
    have h0 : (0 : ℂ) ∉ π '' (⋃ q₀ ∈ F0, V q₀)ᶜ := by
      rintro ⟨x, hx, hx0⟩
      exact hx (Set.mem_biUnion (show x ∈ F0 from hx0) (hqV x))
    filter_upwards [hcl.isOpen_compl.mem_nhds h0] with z hz q hqz
    have hq : q ∈ ⋃ q₀ ∈ F0, V q₀ := by
      by_contra hq
      exact hz ⟨q, hq, hqz⟩
    obtain ⟨q₀, hq₀, hqV⟩ := Set.mem_iUnion₂.1 hq
    exact ⟨q₀, hq₀, hqV⟩
  -- regular values near `0`
  have hregev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), combRS_RegularValue π z := by
    have hE := combRS_nonRegular_finite hπ 1
    have hEc : ({z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ ¬ combRS_RegularValue π z} \ {0})ᶜ ∈
        𝓝 (0 : ℂ) :=
      (hE.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hEc,
      nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with z hz0 hzE hzb
    by_contra hreg
    exact hzE ⟨⟨hzb, hreg⟩, hz0⟩
  have hδev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ q₀ ∈ F0, z ∈ ball (0 : ℂ) (δ q₀) :=
    (Filter.eventually_all_finite hF0fin).2 fun q₀ _ ↦ ball_mem_nhds 0 (hδ q₀)
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ combRS_RegularValue π z ∧
      z ∈ ball (0 : ℂ) R ∧ (∀ q, π q = z → ∃ q₀ ∈ F0, q ∈ V q₀) ∧
      ∀ q₀ ∈ F0, z ∈ ball (0 : ℂ) (δ q₀) := by
    filter_upwards [self_mem_nhdsWithin, hregev, nhdsWithin_le_nhds (ball_mem_nhds 0 hR),
      nhdsWithin_le_nhds hloc, nhdsWithin_le_nhds hδev] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨z, hz0, hzreg, hzR, hzloc, hzδ⟩ := hall.exists
  -- the fibre sum at `z`, split over the neighbourhoods `V q₀`
  have hsum := combRS_fiberSum_eq hπ hR hg z hzR hz0 hzreg
  have hzfin : (π ⁻¹' {z}).Finite := Set.finite_of_encard_le_coe (hd z)
  have hTfin : ∀ q₀, (π ⁻¹' {z} ∩ V q₀).Finite := fun q₀ ↦ hzfin.subset Set.inter_subset_left
  have hcard : ∀ q₀ ∈ F0, (π ⁻¹' {z} ∩ V q₀).ncard = combQX_ramIdx π q₀ := by
    intro q₀ hq₀
    have hq₀0 : π q₀ = 0 := hq₀
    refine hcount q₀ z (by rw [hq₀0]; exact hz0) ?_
    rw [hq₀0, sub_zero, ← mem_ball_zero_iff]
    exact hzδ q₀ hq₀
  have hfib : π ⁻¹' {z} = ⋃ q₀ ∈ F0, (π ⁻¹' {z} ∩ V q₀) := by
    ext q
    constructor
    · intro hq
      obtain ⟨q₀, hq₀, hqV⟩ := hzloc q hq
      exact Set.mem_biUnion hq₀ ⟨hq, hqV⟩
    · intro hq
      obtain ⟨q₀, -, hqT⟩ := Set.mem_iUnion₂.1 hq
      exact hqT.1
  have hTdisj : F0.PairwiseDisjoint fun q₀ ↦ π ⁻¹' {z} ∩ V q₀ := by
    intro a ha b hb hab
    exact (hWdisj ha hb hab).mono (fun x hx ↦ (hVN a hx.2).1) (fun x hx ↦ (hVN b hx.2).1)
  have hsplit : combRS_fiberSum π g z = ∑ᶠ q₀ ∈ F0, ∑ᶠ q ∈ π ⁻¹' {z} ∩ V q₀, g q := by
    unfold combRS_fiberSum
    conv_lhs => rw [hfib]
    exact finsum_mem_biUnion (f := g) hTdisj hF0fin fun q₀ _ ↦ hTfin q₀
  have hpF0 : p ∈ F0 := hπ.over0
  have hIfin : (F0 \ {p}).Finite := hF0fin.subset Set.sdiff_subset
  rw [← Set.insert_sdiff_self_of_mem hpF0,
    finsum_mem_insert _ (show p ∉ F0 \ {p} from fun h ↦ h.2 rfl) hIfin] at hsplit
  -- the term at `p`
  obtain ⟨q₁, hq₁⟩ := Set.ncard_eq_one.1
    ((hcard p hpF0).trans (combQX_gs_ramIdx_base hπ))
  have hq₁mem : q₁ ∈ π ⁻¹' {z} ∩ V p := by
    rw [hq₁]
    exact Set.mem_singleton q₁
  have hq₁z : π q₁ = z := hq₁mem.1
  have hq₁p : q₁ ≠ p := by
    intro h
    apply hz0
    rw [← hq₁z, h, hπ.over0]
  obtain ⟨hq₁g, hq₁u⟩ := (hVN p hq₁mem.2).2.1 rfl
  rw [hq₁, finsum_mem_singleton, hq₁g hq₁p, hq₁z] at hsplit
  -- the other terms
  have hterm : ∀ q₀ ∈ F0 \ {p}, |∑ᶠ q ∈ π ⁻¹' {z} ∩ V q₀, g q -
      (combQX_ramIdx π q₀ : ℝ) * g q₀| ≤ (combQX_ramIdx π q₀ : ℝ) * ε := by
    rintro q₀ ⟨hq₀F, hq₀p⟩
    have hq₀p' : q₀ ≠ p := hq₀p
    have hc := hcard q₀ hq₀F
    have hconst : ∑ᶠ _q ∈ π ⁻¹' {z} ∩ V q₀, g q₀ = (combQX_ramIdx π q₀ : ℝ) * g q₀ := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (hTfin q₀), Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card _ (hTfin q₀), hc]
    rw [← hconst, ← finsum_mem_sub_distrib _ _ (hTfin q₀)]
    refine combRS_greenSum_abs_finsum_le ?_ hε.le fun q hq ↦
      ((hVN q₀ hq.2).2.2 hq₀F hq₀p').le
    rw [← (hTfin q₀).cast_ncard_eq, hc]
  have hdiff : |∑ᶠ q₀ ∈ F0 \ {p}, (∑ᶠ q ∈ π ⁻¹' {z} ∩ V q₀, g q -
      (combQX_ramIdx π q₀ : ℝ) * g q₀)| ≤
      ε * ∑ᶠ q₀ ∈ F0 \ {p}, (combQX_ramIdx π q₀ : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hIfin, finsum_mem_eq_finite_toFinset_sum _ hIfin,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q₀ hq₀ ↦ ?_)
    exact (hterm q₀ (hIfin.mem_toFinset.1 hq₀)).trans_eq (mul_comm _ _)
  rw [finsum_mem_sub_distrib _ _ hIfin] at hdiff
  rw [hsplit] at hsum
  obtain ⟨h1, h2⟩ := abs_le.1 hdiff
  obtain ⟨h3, h4⟩ := abs_lt.1 hq₁u
  refine abs_le.2 ⟨by nlinarith, by nlinarith⟩

-- `[ConnectedSpace S]` is not needed by the proof; the signature is kept as planned.
set_option linter.unusedSectionVars false in
/-- **Eq. `eq:greenfiber` in the form used after the symmetry of the Green function**
(l.2457-2468): for a Green function `g = g_R(·, p)` of `S_R` with pole `p` and regular part
`r`, `log R = r + Σ_{i=1}^{l} e_i g(p_i)`, the sum over the points `p_i ≠ p` of the fibre
`π⁻¹(0)`. -/
theorem combQX_greenfiber_sym (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {g : S → ℝ}
    {r : ℝ} (hg : combRS_IsGreenFn π p R g r) :
    Real.log R = r + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * g q₀ := by
  set D : ℝ := ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) with hDdef
  have hD : 0 ≤ D := finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ Nat.cast_nonneg _
  set X : ℝ := Real.log R - (r + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * g q₀)
    with hXdef
  have hX : |X| = 0 := by
    by_contra hne
    have hpos : 0 < |X| := lt_of_le_of_ne (abs_nonneg X) (Ne.symm hne)
    have h1 := combQX_gs_approx hπ hR hg (ε := |X| / (2 * (1 + D))) (by positivity)
    have h2 : |X| / (2 * (1 + D)) * (1 + D) = |X| / 2 := by
      field_simp
    rw [← hXdef, ← hDdef, h2] at h1
    linarith
  have h0 : X = 0 := abs_eq_zero.1 hX
  rw [hXdef] at h0
  linarith

end

end Ising3D
