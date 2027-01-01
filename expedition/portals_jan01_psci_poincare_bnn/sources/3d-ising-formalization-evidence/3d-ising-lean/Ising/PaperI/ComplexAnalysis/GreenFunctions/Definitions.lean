import Ising.PaperI.ComplexAnalysis.Coverings.Main

/-!
# The manuscript's proof of `lem:green`: definitions and the first step (audit GNp1, GNp2)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2440-2459. The
library proves `lem:green` through the fibre-sum identity (`combRS_fiberSum_eq`); the files
`CombQXGreen*.lean` state the manuscript's own steps for a cover `π : S → ℂ`, `p` as in
`combRS_CoverData`.

Definitions:
* `combQX_ramIdx π q`: the ramification index `e = ord_q π` (l.2443), the order of vanishing of
  `π - π(q)` at `q` read in the preferred chart;
* `combQX_RegularRadius π R`: `R` is a regular radius, i.e. `R` is outside the moduli of the
  critical values (l.2445): every `z` with `|z| = R` is a regular value of `π`;
* `combQX_IsGreenAt π R q₀ g`: `g` is the positive Dirichlet Green function `g_R(·, q₀)` of
  `S_R` with pole at an arbitrary point `q₀` (l.2449, the functions `g_R(q, p_i)`): harmonic
  and positive on `S_R \ {q₀}`, boundary values `0`, and `g = -log |t| + (harmonic)` near `q₀`
  for the preferred chart coordinate `t` centred at `q₀`. (The singularity `-log |t|` does not
  depend on the holomorphic coordinate; at `p` the library's `combRS_IsGreenFn` uses the
  coordinate `π` and also records the regular part.)

Proved here (GNp1, l.2445):
* `combQX_sublevel_connected`: `S_R` is connected for all large `R`;
* `combQX_nonRegularRadius_finite`, `combQX_exists_regularRadius`: the non-regular radii are
  finite in number below any bound, so arbitrarily large regular radii exist;
* `combQX_isCompact_closure_sublevel`: `closure S_R = π⁻¹(|z| ≤ R)` is compact.

The boundary charts ("compact surface with smooth boundary") are in `CombQXGreenBdry.lean`,
the identity `B_R ≡ 0` and eq. `eq:greenfiber` in `CombQXGreenFiber.lean`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

section Defs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The ramification index `e = ord_q π` of `π` at `q` (l.2443): the order of vanishing at
`chartAt ℂ q q` of `π - π(q)` read in the preferred chart at `q` (`1` at unramified points). -/
def combQX_ramIdx (π : S → ℂ) (q : S) : ℕ :=
  analyticOrderNatAt (fun z ↦ π ((chartAt ℂ q).symm z) - π q) (chartAt ℂ q q)

/-- `R` is a **regular radius** of `π` (l.2445, "`R` outside the moduli of the critical
values"): every point of the circle `|z| = R` is a regular value of `π`. -/
def combQX_RegularRadius (π : S → ℂ) (R : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = R → combRS_RegularValue π z

/-- `g` is the positive Dirichlet Green function `g_R(·, q₀)` of `S_R` with pole `q₀` (l.2449):
`g` is harmonic and positive on `S_R \ {q₀}`, tends to `0` at every frontier point of `S_R`, and
near `q₀` equals `-log |t| + u` with `t = chartAt ℂ q₀ - chartAt ℂ q₀ q₀` the preferred local
coordinate centred at `q₀` and `u` harmonic at `q₀`. -/
def combQX_IsGreenAt (π : S → ℂ) (R : ℝ) (q₀ : S) (g : S → ℝ) : Prop :=
  (∀ q ∈ combRS_sublevel π R, q ≠ q₀ → combRS_MHarmonicAt g q) ∧
  (∀ q ∈ combRS_sublevel π R, q ≠ q₀ → 0 < g q) ∧
  (∀ q₁ ∈ frontier (combRS_sublevel π R),
    Tendsto g (𝓝[combRS_sublevel π R] q₁) (𝓝 0)) ∧
  ∃ u : S → ℝ, combRS_MHarmonicAt u q₀ ∧
    ∀ᶠ q in 𝓝[≠] q₀, g q = -Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖ + u q

end Defs

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] in
/-- **`S_R` is connected for all large `R`** (GNp1, l.2445): paths from `p` to the points of
`π⁻¹(0)` stay in `S_R`, and every component of `S_R` meets `π⁻¹(0)`
(`combRS_surfMax_exists_zero_mem_component`). -/
theorem combQX_sublevel_connected (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → IsConnected (combRS_sublevel π R) := by
  obtain ⟨R₀, h⟩ := combRS_surfMax_sublevel_preconnected hπ
  exact ⟨R₀, fun R hR ↦ ⟨⟨p, (h R hR).2⟩, (h R hR).1⟩⟩

omit [T2Space S] [ConnectedSpace S] in
/-- **The non-regular radii below a bound are finite in number** (GNp1, l.2445: the moduli of
the critical values are locally finite). -/
theorem combQX_nonRegularRadius_finite (hπ : combRS_CoverData π p) (R₁ : ℝ) :
    {R : ℝ | R ≤ R₁ ∧ ¬ combQX_RegularRadius π R}.Finite := by
  refine ((combRS_nonRegular_finite hπ R₁).image norm).subset ?_
  rintro R ⟨hR, hnot⟩
  unfold combQX_RegularRadius at hnot
  push Not at hnot
  obtain ⟨z, hz, hzreg⟩ := hnot
  exact ⟨z, ⟨by rw [mem_closedBall_zero_iff, hz]; exact hR, hzreg⟩, hz⟩

omit [T2Space S] [ConnectedSpace S] in
/-- **Arbitrarily large regular radii exist** (GNp1, l.2445, "choosing `R` outside the moduli
of the critical values"). -/
theorem combQX_exists_regularRadius (hπ : combRS_CoverData π p) (R₀ : ℝ) :
    ∃ R : ℝ, R₀ ≤ R ∧ combQX_RegularRadius π R := by
  have hinf : (Set.Icc R₀ (R₀ + 1)).Infinite := Set.Icc_infinite (by linarith)
  obtain ⟨R, hR, hRn⟩ := (hinf.sdiff (combQX_nonRegularRadius_finite hπ (R₀ + 1))).nonempty
  refine ⟨R, hR.1, ?_⟩
  by_contra hreg
  exact hRn ⟨hR.2, hreg⟩

omit [T2Space S] [ConnectedSpace S] in
/-- **`closure S_R` is compact and equals `π⁻¹(|z| ≤ R)`** (GNp1, l.2445, the compactness in
"`closure S_R` is a compact surface with smooth boundary"). -/
theorem combQX_isCompact_closure_sublevel (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) :
    IsCompact (closure (combRS_sublevel π R)) ∧
      closure (combRS_sublevel π R) = π ⁻¹' closedBall (0 : ℂ) R ∧
      frontier (combRS_sublevel π R) = π ⁻¹' sphere (0 : ℂ) R :=
  ⟨combRS_isCompact_closure_sublevel hπ R, combRS_closure_sublevel hπ hR,
    combRS_frontier_sublevel hπ hR⟩

end

end Ising3D
