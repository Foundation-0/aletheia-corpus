import Ising.PaperI.ComplexAnalysis.Symmetry.Pole
import Ising.PaperI.ComplexAnalysis.Symmetry.Exist

/-!
# The symmetry of the Green function (`lem:green`, l.2466-2467)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2466-2467:
"Combining the symmetry of the Green function with (eq:greenfiber) gives ...". The manuscript
uses `g_R(p, p_i) = g_R(p_i, p)` for the points `p_i ≠ p` of the fibre `π⁻¹(0)`, citing the
classical theory. The library proves the conclusion of that step by another route
(`combQX_greenfiber_sym`); the files `CombQS*.lean` prove the symmetry itself:

* `combQS_green_symm_of_pos` (T2): for every `R > 0` and any two distinct points `a`, `b`,
  Green functions `g_a`, `g_b` of `S_R` with poles `a`, `b` (`combQX_IsGreenAt`, pole normalised
  by `-log |t|` in the chart coordinate) satisfy `g_a b = g_b a`; `combQS_green_symm` is the
  same statement in the form "for all large `R`";
* `combQS_green_symm_fibre_of_pos`, `combQS_green_symm_fibre` (T1): the instance used by the
  manuscript, with the Green function of pole `p` given in the library's normalisation
  `combRS_IsGreenFn` (`-log |π|`);
* `combQS_greenfiber_of_symm`: the manuscript's own derivation of the identity
  `log R = r_R + Σ e_i g_R(p_i, p)` from eq. `eq:greenfiber` and the symmetry.

No lower bound on `R` is needed: a Green function in the sense of `combQX_IsGreenAt` (positive
on all of `S_R \ {pole}`) exists only if `S_R` is connected (`combQS_main_preconnected`), and on
a connected `S_R` Green functions exist for all poles (`combQS_main_exists`).

## The argument (maximum principle only; no Stokes theorem)

Mathlib has no Green identity on manifolds. The proof uses the harmonic dependence of the Green
function on its pole, obtained from the maximum principle:

1. *Existence for every pole* (`CombQSExistFamily.lean`, `CombQSExist.lean`): Perron's method
   with the barrier `-log |M ∘ π|`, `M` the Möbius map of the disc with `M(π q₀) = 0`.
2. *Two-circle lemma* (`CombQSCompare.lean`): a function `F`, harmonic on `S_R` outside a small
   coordinate disc about `b` with boundary values `0`, that is `δ`-close on two circles to a
   function harmonic on the disc, satisfies `|F| ≤ 2δ/(1 - θ)`; `θ < 1` is the ratio of the
   Green function `g_b` on the two circles.
3. *Pole dependence* (`CombQSPole.lean`): applied to `F = g_q - g_b` this gives continuity in
   the pole; applied to `F = (1/n) Σ_k g_{q_k} - g_b`, `q_k` the vertices of a regular `n`-gon
   about `b`, it gives a discrete mean value property, since
   `(1/n) Σ_k log |z - z_k| - log |z - c| = (1/n) log |1 - (ρ/(z - c))ⁿ| → 0`. With Riemann sums
   and the converse of the mean value property (`CombQSPlane.lean`), `q ↦ g_q(a)` is harmonic
   on `S_R \ {a}`.
4. *Comparison* (this file, `combQS_green_le`): `h(q) = g_q(a)` is positive and harmonic on
   `S_R \ {a}` and `h(q) ≥ log ρ - log |t(q)|` near `a` (`combQS_chart_lower`). For
   `0 < ε < 1` the function `(1 - ε) g_a - h` is harmonic on `S_R \ {a}`, has `limsup ≤ 0` at
   `∂S_R` (`h > 0`, `g_a → 0`) and tends to `-∞` at `a`; by the maximum principle
   (`combRS_mharmonic_le_of_tendsto`) it is `≤ 0`. With `ε → 0`: `g_a(b) ≤ g_b(a)`. Exchanging
   `a` and `b` gives equality. No uniqueness theorem and no boundary regularity in the pole
   variable is needed.

The normalisation `-log |t|` of `combQX_IsGreenAt` at a ramified pole (chart coordinate `t`,
not `π`) is the one for which the symmetry holds: the coefficient `1` of `-log |t|` does not
depend on the local coordinate (`combQS_chart_form`).
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] in
/-- **A Green function forces `S_R` to be connected.** If `S_R` (`R > 0`) carries a Green
function `g` with pole `a` in the sense of `combQX_IsGreenAt`, then `S_R` is preconnected: on
the union `B` of the components of `S_R` not containing `a`, `g` would be harmonic and positive
with boundary values `0`, against the maximum principle. -/
theorem combQS_main_preconnected (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {a : S}
    {g : S → ℝ} (hg : combQX_IsGreenAt π R a g) : IsPreconnected (combRS_sublevel π R) := by
  have := combRS_noncompactSpace hπ
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hUo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπ.holo.continuous
  have ha : a ∈ combRS_sublevel π R := combQS_chart_pole_mem hπ hR hg
  set A := connectedComponentIn (combRS_sublevel π R) a with hA
  have hAo : IsOpen A := hUo.connectedComponentIn
  have hAU : A ⊆ combRS_sublevel π R := connectedComponentIn_subset _ a
  have haA : a ∈ A := mem_connectedComponentIn ha
  by_contra hnot
  have hBne : (combRS_sublevel π R \ A).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    apply hnot
    rw [← hAU.antisymm hemp]
    exact isPreconnected_connectedComponentIn
  have hBo : IsOpen (combRS_sublevel π R \ A) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [(hUo.connectedComponentIn (x := y)).mem_nhds
      (mem_connectedComponentIn hy.1)] with z hz
    refine ⟨connectedComponentIn_subset _ y hz, fun hzA ↦ hy.2 ?_⟩
    have h1 := connectedComponentIn_eq hz
    have h2 := connectedComponentIn_eq hzA
    rw [hA, h2, ← h1]
    exact mem_connectedComponentIn hy.1
  have hBc : IsCompact (closure (combRS_sublevel π R \ A)) :=
    (combRS_isCompact_closure_sublevel hπ R).of_isClosed_subset isClosed_closure
      (closure_mono Set.sdiff_subset)
  obtain ⟨hgh, hgpos, hgb, -⟩ := hg
  have hle : ∀ q ∈ combRS_sublevel π R \ A, g q ≤ 0 := by
    refine combRS_mharmonic_le_of_tendsto hBo hBc
      (fun q hq ↦ hgh q hq.1 fun h ↦ hq.2 (h ▸ haA)) ?_
    intro x hx ε hε
    rw [hBo.frontier_eq] at hx
    have hxU : x ∉ combRS_sublevel π R := by
      intro hxU
      have hxA : x ∈ A := by
        by_contra hxA
        exact hx.2 ⟨hxU, hxA⟩
      obtain ⟨y, hyA, hyB⟩ := mem_closure_iff_nhds.1 hx.1 A (hAo.mem_nhds hxA)
      exact hyB.2 hyA
    have hxfr : x ∈ frontier (combRS_sublevel π R) := by
      rw [hUo.frontier_eq]
      exact ⟨closure_mono Set.sdiff_subset hx.1, hxU⟩
    have h0 := (hgb x hxfr).eventually (gt_mem_nhds hε)
    rw [zero_add]
    exact nhdsWithin_mono x Set.sdiff_subset h0
  obtain ⟨y, hy⟩ := hBne
  have h1 := hle y hy
  have h2 := hgpos y hy.1 fun h ↦ hy.2 (h ▸ haA)
  linarith

/-- **Green functions with arbitrary poles on a connected `S_R`** (`R > 0`): Perron's method
with the Möbius barrier (`combQS_exist_of_barrier`, `combQS_exist_barrier`). -/
theorem combQS_main_exists (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    (hconn : IsPreconnected (combRS_sublevel π R)) :
    ∀ q₀ ∈ combRS_sublevel π R, ∃ g : S → ℝ, combQX_IsGreenAt π R q₀ g := by
  intro q₀ hq₀
  obtain ⟨hZ, hZU, hβ, hβb, hβZ, n, hn, K, hK⟩ := combQS_exist_barrier hπ hR hq₀
  exact combQS_exist_of_barrier hπ hconn hq₀ hZ hZU rfl
    (fun x hx ↦ (hβ x hx).1) (fun x hx ↦ (hβ x hx).2) hβb hβZ hn hK

/-- **One half of the symmetry.** Let `G q` be a Green function of `S_R` with pole `q` for
every `q ∈ S_R`. Then for distinct `a, b ∈ S_R`, `G a b ≤ G b a`: the value at `b` of the Green
function with pole `a` is at most the value at `a` of the Green function with pole `b`. -/
theorem combQS_green_le (hπ : combRS_CoverData π p) {R : ℝ} {G : S → S → ℝ}
    (hG : ∀ q ∈ combRS_sublevel π R, combQX_IsGreenAt π R q (G q)) {a b : S}
    (ha : a ∈ combRS_sublevel π R) (hb : b ∈ combRS_sublevel π R) (hab : a ≠ b) :
    G a b ≤ G b a := by
  have := combRS_noncompactSpace hπ
  have hUo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπ.holo.continuous
  have hUc : IsCompact (closure (combRS_sublevel π R)) := combRS_isCompact_closure_sublevel hπ R
  obtain ⟨hah, -, hab0, u, hu, hau⟩ := hG a ha
  have hh : ∀ q ∈ combRS_sublevel π R, q ≠ a → combRS_MHarmonicAt (fun q ↦ G q a) q :=
    combQS_pole_harmonic hπ hG ha
  have hhpos : ∀ q ∈ combRS_sublevel π R, q ≠ a → 0 < G q a := fun q hq hqa ↦
    (hG q hq).2.1 a ha (Ne.symm hqa)
  -- the chart at `a` and a uniform radius for the lower bound `combQS_chart_lower`
  set φ := chartAt ℂ a with hφ
  have haφ : a ∈ φ.source := mem_chart_source ℂ a
  set c := φ a with hc
  have hnear : ∀ᶠ z in 𝓝 c, z ∈ φ.target ∧ φ.symm z ∈ combRS_sublevel π R := by
    filter_upwards [φ.open_target.mem_nhds (mem_chart_target ℂ a),
      (combRS_surfMax_tendsto_chart_symm a).eventually (hUo.mem_nhds ha)] with z h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set ρ : ℝ := δ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have hlow : ∀ q ∈ φ.source, q ≠ a → ‖φ q - c‖ < ρ →
      q ∈ combRS_sublevel π R ∧ Real.log ρ - Real.log ‖φ q - c‖ ≤ G q a := by
    intro q hq hqa hqρ
    have hsub : closedBall (φ q) ρ ⊆ ball c δ := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_eq_norm]
      calc ‖z - c‖ = ‖(z - φ q) + (φ q - c)‖ := by ring_nf
        _ ≤ ‖z - φ q‖ + ‖φ q - c‖ := norm_add_le _ _
        _ < δ := by rw [hρdef] at hz hqρ; linarith
    have hqU : q ∈ combRS_sublevel π R := by
      have h1 := (hδb (φ q) (hsub (mem_closedBall_self hρ.le))).2
      rwa [φ.left_inv hq] at h1
    have hD : combQS_Disc π R a (chartAt ℂ a q) ρ := by
      refine ⟨fun z hz ↦ (hδb z (hsub hz)).1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hδb z (hsub hz)).2
    have hcq : c ≠ φ q := fun h ↦ hqa (φ.injOn hq haφ h.symm)
    have hcmem : c ∈ closedBall (φ q) ρ := by
      rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
      exact hqρ.le
    have h2 := combQS_chart_lower (π := π) (b₀ := a) hq hρ hD (hG q hqU) c hcmem hcq
    rw [φ.left_inv haφ, ← norm_neg, neg_sub] at h2
    exact ⟨hqU, h2⟩
  have huc : ContinuousAt u a := combRS_continuousAt_of_mharmonicAt hu
  have hφc : ContinuousAt (fun q ↦ ‖φ q - c‖) a :=
    ((φ.continuousAt haφ).sub continuousAt_const).norm
  have hφ0 : ‖φ a - c‖ = 0 := by rw [← hc, sub_self, norm_zero]
  -- the comparison function is `≤ 0` on `S_R \ {a}`
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ q ∈ combRS_sublevel π R \ {a},
      (1 - ε) * G a q - G q a ≤ 0 := by
    intro ε hε hε1
    have hWo : IsOpen (combRS_sublevel π R \ {a}) := hUo.sdiff isClosed_singleton
    have hWc : IsCompact (closure (combRS_sublevel π R \ {a})) :=
      hUc.of_isClosed_subset isClosed_closure (closure_mono Set.sdiff_subset)
    refine combRS_mharmonic_le_of_tendsto (u := fun q ↦ (1 - ε) * G a q - G q a) hWo hWc
      (fun q hq ↦ combRS_mharmonicAt_sub (combRS_mharmonicAt_const_mul _ (hah q hq.1 hq.2))
        (hh q hq.1 hq.2)) ?_
    intro x hx ε' hε'
    rw [hWo.frontier_eq] at hx
    obtain ⟨hxcl, hxW⟩ := hx
    by_cases hxa : x = a
    · rw [hxa]
      -- near the pole: `(1 - ε) g_a - h ≤ ε log |t| + (1 - ε) u - log ρ → -∞`
      set B : ℝ := |u a| + 1 with hBdef
      set A : ℝ := (ε' - (1 - ε) * B + Real.log ρ) / ε with hAdef
      have h1 : ∀ᶠ q in 𝓝 a, ‖φ q - c‖ < min ρ (Real.exp A) :=
        hφc.eventually (gt_mem_nhds (by
          show ‖φ a - c‖ < min ρ (Real.exp A)
          rw [hφ0]
          exact lt_min hρ (Real.exp_pos A)))
      have h2 : ∀ᶠ q in 𝓝 a, u q < B := by
        refine huc.eventually (gt_mem_nhds ?_)
        rw [hBdef]
        linarith [le_abs_self (u a)]
      have h3 : ∀ᶠ q in 𝓝[combRS_sublevel π R \ {a}] a,
          G a q = -Real.log ‖φ q - c‖ + u q :=
        nhdsWithin_mono a (fun y (hy : y ∈ combRS_sublevel π R \ {a}) ↦ hy.2) hau
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, h3,
        nhdsWithin_le_nhds (φ.open_source.mem_nhds haφ), self_mem_nhdsWithin]
        with q hq1 hq2 hq3 hq4 hq5
      have hqa : q ≠ a := hq5.2
      have hlo := (hlow q hq4 hqa (hq1.trans_le (min_le_left _ _))).2
      have ht0 : 0 < ‖φ q - c‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hqa (φ.injOn hq4 haφ h))
      have hlt : Real.log ‖φ q - c‖ < A := by
        rw [Real.log_lt_iff_lt_exp ht0]
        exact hq1.trans_le (min_le_right _ _)
      have hεA : ε * Real.log ‖φ q - c‖ < ε' - (1 - ε) * B + Real.log ρ := by
        have h4 := mul_lt_mul_of_pos_left hlt hε
        have h5 : ε * A = ε' - (1 - ε) * B + Real.log ρ := by
          rw [hAdef]
          field_simp
        linarith
      have h6 : (1 - ε) * u q ≤ (1 - ε) * B :=
        mul_le_mul_of_nonneg_left hq2.le (by linarith)
      show (1 - ε) * G a q - G q a < 0 + ε'
      rw [hq3]
      nlinarith
    · have hxU : x ∈ frontier (combRS_sublevel π R) := by
        rw [hUo.frontier_eq]
        exact ⟨closure_mono Set.sdiff_subset hxcl, fun hxU ↦ hxW ⟨hxU, hxa⟩⟩
      have h1 : ∀ᶠ y in 𝓝[combRS_sublevel π R \ {a}] x, (1 - ε) * G a y < ε' := by
        have h0 := (hab0 x hxU).const_mul (1 - ε)
        rw [mul_zero] at h0
        exact nhdsWithin_mono x Set.sdiff_subset (h0.eventually (gt_mem_nhds hε'))
      filter_upwards [h1, self_mem_nhdsWithin] with y hy1 hy2
      have := hhpos y hy2.1 hy2.2
      show (1 - ε) * G a y - G y a < 0 + ε'
      linarith
  -- let `ε → 0`
  have hbW : b ∈ combRS_sublevel π R \ {a} := ⟨hb, Ne.symm hab⟩
  have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε) * G a b - G b a) (𝓝[>] 0)
      (𝓝 ((1 - 0) * G a b - G b a)) :=
    (((continuous_const.sub continuous_id).mul continuous_const).sub
      continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : (1 - 0) * G a b - G b a ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact key ε hε.1 hε.2 b hbW
  linarith

/-- **Symmetry of the Green function** (l.2466-2467, T2, every `R > 0`). For any two distinct
points `a`, `b`: if `g_a` and `g_b` are positive Dirichlet Green functions of
`S_R = π⁻¹(|z| < R)` with poles `a` and `b` (`combQX_IsGreenAt`), then `g_a(b) = g_b(a)`. -/
theorem combQS_green_symm_of_pos (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {a b : S}
    (hab : a ≠ b) {ga gb : S → ℝ} (hga : combQX_IsGreenAt π R a ga)
    (hgb : combQX_IsGreenAt π R b gb) : ga b = gb a := by
  classical
  have ha := combQS_chart_pole_mem hπ hR hga
  have hb := combQS_chart_pole_mem hπ hR hgb
  choose! G₀ hG₀ using combQS_main_exists hπ hR (combQS_main_preconnected hπ hR hga)
  -- a family of Green functions for all poles that contains `ga` and `gb`
  set G : S → S → ℝ := fun q ↦ if q = a then ga else if q = b then gb else G₀ q with hGdef
  have hGa : G a = ga := by simp only [hGdef, ↓reduceIte]
  have hGb : G b = gb := by simp only [hGdef, Ne.symm hab, ↓reduceIte]
  have hG : ∀ q ∈ combRS_sublevel π R, combQX_IsGreenAt π R q (G q) := by
    intro q hq
    by_cases hqa : q = a
    · rw [hqa, hGa]
      exact hga
    · by_cases hqb : q = b
      · rw [hqb, hGb]
        exact hgb
      · simp only [hGdef, hqa, hqb, ↓reduceIte]
        exact hG₀ q hq
  have h1 := combQS_green_le hπ hG ha hb hab
  have h2 := combQS_green_le hπ hG hb ha (Ne.symm hab)
  rw [hGa, hGb] at h1 h2
  exact le_antisymm h1 h2

/-- **Symmetry of the Green function** (l.2466-2467, T2, in the form "for all large `R`" of
the manuscript). For every large `R` and any two distinct points `a`, `b`: if `g_a` and `g_b`
are positive Dirichlet Green functions of `S_R` with poles `a` and `b`, then
`g_a(b) = g_b(a)`. (`combQS_green_symm_of_pos` shows that every `R > 0` is admissible.) -/
theorem combQS_green_symm (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ a b : S, a ≠ b → ∀ ga gb : S → ℝ,
      combQX_IsGreenAt π R a ga → combQX_IsGreenAt π R b gb → ga b = gb a :=
  ⟨1, fun _ hR _ _ hab _ _ hga hgb ↦
    combQS_green_symm_of_pos hπ (one_pos.trans_le hR) hab hga hgb⟩

/-- **Symmetry at the fibre over `0`** (l.2466-2467, T1, every `R > 0`). For every point
`q₀ ≠ p`: if `g = g_R(·, p)` is the Green function of `S_R` with pole `p` (regular part `r`,
library normalisation `combRS_IsGreenFn`) and `g₀ = g_R(·, q₀)` is a Green function with pole
`q₀`, then `g_R(p, q₀) = g_R(q₀, p)`, i.e. `g₀ p = g q₀`. -/
theorem combQS_green_symm_fibre_of_pos (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {q₀ : S} (hne : q₀ ≠ p) {g : S → ℝ} {r : ℝ} {g₀ : S → ℝ}
    (hg : combRS_IsGreenFn π p R g r) (hg₀ : combQX_IsGreenAt π R q₀ g₀) : g₀ p = g q₀ :=
  combQS_green_symm_of_pos hπ hR hne hg₀ (combQS_chart_isGreenAt hπ hg)

/-- **Symmetry at the fibre over `0`** (l.2466-2467, T1, the form used by the manuscript). For
every large `R` and every point `q₀ ≠ p` of the fibre `π⁻¹(0)`: if `g = g_R(·, p)` is the Green
function of `S_R` with pole `p` (regular part `r`) and `g₀ = g_R(·, q₀)` is a Green function
with pole `q₀`, then `g_R(p, q₀) = g_R(q₀, p)`, i.e. `g₀ p = g q₀`. -/
theorem combQS_green_symm_fibre (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ q₀ : S, π q₀ = 0 → q₀ ≠ p →
      ∀ (g : S → ℝ) (r : ℝ) (g₀ : S → ℝ), combRS_IsGreenFn π p R g r →
        combQX_IsGreenAt π R q₀ g₀ → g₀ p = g q₀ :=
  ⟨1, fun _ hR _ _ hne _ _ _ hg hg₀ ↦
    combQS_green_symm_fibre_of_pos hπ (one_pos.trans_le hR) hne hg hg₀⟩

/-- **The manuscript's step** (l.2466-2468): "combining the symmetry of the Green function with
eq. `eq:greenfiber`". A Green function `g` of `S_R` (`R > 0`) with pole `p` and regular part `r`
satisfies `log R = r + Σ e_i g(p_i)`, the sum over the points `p_i ≠ p` of the fibre `π⁻¹(0)` -
here derived, as in the manuscript, from eq. `eq:greenfiber` (`combQX_greenfiber`, values
`g_R(p, p_i)` of the Green functions with poles `p_i`) and the symmetry. (The library's
`combQX_greenfiber_sym` proves the same identity by the fibre-sum route, without the
symmetry.) -/
theorem combQS_greenfiber_of_symm (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {g : S → ℝ} {r : ℝ} (hg : combRS_IsGreenFn π p R g r) :
    Real.log R = r + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * g q₀ := by
  classical
  have hgp : combQX_IsGreenAt π R p g := combQS_chart_isGreenAt hπ hg
  choose! G₀ hG₀ using combQS_main_exists hπ hR (combQS_main_preconnected hπ hR hgp)
  set G : S → S → ℝ := fun q ↦ if q = p then g else G₀ q with hGdef
  have hGp : G p = g := by simp only [hGdef, ↓reduceIte]
  have hGq : ∀ q₀, π q₀ = 0 → q₀ ≠ p → combQX_IsGreenAt π R q₀ (G q₀) := fun q₀ h0 hne ↦ by
    simp only [hGdef, hne, ↓reduceIte]
    refine hG₀ q₀ ?_
    show π q₀ ∈ ball (0 : ℂ) R
    rw [h0]
    exact mem_ball_self hR
  -- eq. `eq:greenfiber` with the values `g_R(p, p_i) = G p_i p`, then the symmetry
  have hfib := combQX_greenfiber hπ hR G r (by rw [hGp]; exact hg) hGq
  rw [hfib]
  congr 1
  refine finsum_mem_congr rfl fun q₀ hq₀ ↦ ?_
  rw [combQS_green_symm_fibre_of_pos hπ hR hq₀.2 hg (hGq q₀ hq₀.1 hq₀.2)]

end

end Ising3D
