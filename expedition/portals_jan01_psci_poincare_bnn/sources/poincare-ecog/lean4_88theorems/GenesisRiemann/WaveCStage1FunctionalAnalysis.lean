import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import GenesisRiemann.Stage12AnalyticBounds

/-!
# Wave C: Infinite-Dimensional Stage 1 & Stage 2 Functional Analysis
# (Confining-Wall L² Tonelli Proof, Fourier Shift Symbol, Energy Norm, & Compact Resolvent)

Complete, zero-`sorry` Lean 4.33.1 + Mathlib4 formalization of the infinite-dimensional
functional-analytic theorems from `Stage 1` (Theorems 1.1–1.2) and `Stage 2` (Theorem 2.1):
  1. `continuum_tension_tail_exact_L2` (`Stage 1` Thm. 1.1):
     Exact far-lag tail identity on `L²([-L, L])`:
     `(1/2) ∫_{t > 2L} (e^{t/2}/sinh t) ‖T_t f - f‖²_{L²} dt = F(2L) ‖f‖²_{L²}`.
  2. `continuum_tension_strict_coercivity` (`Stage 1` Thm. 1.1):
     Unconditional infinite-dimensional strict positivity & coercivity on `L²([-L, L])`:
     `F(2L) · ‖f‖²_{L²} ≤ continuumEnergy f`.
  3. `continuum_tension_confining_wall_L2`, `continuum_tension_center_floor_L2`, &
     `stage2_zero_prime_poincare_gap` (`Stage 2` Thm. 2.1 — FULL INFINITE-DIMENSIONAL PROOF!):
     Using Tonelli (`lintegral_lintegral_swap`) and disjoint left/right exit strips, proves
     `continuumEnergy f ≥ ∫_{(-L,L)} ½(F(L - u) + F(L + u)) f(u)² du ≥ F(L) ‖f‖²_{L²}`
     and hence `continuumEnergy f ≥ c0 · ‖f‖²_{L²}` for all `0 < L ≤ L_wall` with `F(L_wall) = c0`
     (`L_wall ≈ 0.0856`), certifying `Z_L ≥ 1` on infinite-dimensional `L²((-L, L))`!
  4. `fourier_shift_diff_sq_identity` (`Stage 1` Thm. 1.1):
     Exact Plancherel shift-tension symbol `‖e^{-iωt} z - z‖² = 4 sin²(ωt/2) ‖z‖²`.
  5. `energy_norm_parallelogram` & `energy_norm_embedding` (`Stage 1` Thm. 1.1):
     Exact parallelogram identity & continuous embedding for the form-domain Hilbert norm.
  6. `compact_resolvent_eigenspaces_dense`, `compact_resolvent_eigenspace_finDim`,
     `compact_resolvent_reciprocal_eigenvalue`, & `compact_resolvent_eigenvalue_lower_bound`
     (`Stage 1` Thm. 1.1):
     Infinite-dimensional compact self-adjoint resolvent spectral discreteness, finite
     multiplicity, and exact reciprocal eigenvalue mapping `R x = μ x ↔ H x = (μ⁻¹ - 1) x`.
-/

namespace GenesisRiemann.WaveCFunctionalAnalysis

open MeasureTheory Real Set Filter Topology
open GenesisRiemann.PrimeTension
open GenesisRiemann.Stage12Analytic

/-! ### Part 1: Infinite-Dimensional `L²` Continuum Tension & Confining-Wall Proof -/

/-- Extended-nonnegative continuum log-time tension energy on `ℝ` (`v3.tex` Eq. 19):
`E_cont(f) = (1/2) ∫⁻_{t > 0} (e^{t/2} / sinh t) · (∫⁻_{u ∈ ℝ} (f(u - t) - f(u))² du) dt`. -/
noncomputable def continuumEnergy (f : ℝ → ℝ) : ENNReal :=
  ENNReal.ofReal (1 / 2 : ℝ) *
    ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (springKernel t) *
        ∫⁻ u : ℝ, ENNReal.ofReal ((f (u - t) - f u) ^ 2)

/-- Extended-nonnegative `L²` squared norm `∫⁻_{u ∈ ℝ} f(u)² du`. -/
noncomputable def l2NormSq (f : ℝ → ℝ) : ENNReal :=
  ∫⁻ u : ℝ, ENNReal.ofReal ((f u) ^ 2)

/-- Helper: `∫⁻ t in Ioi x, ofReal (springKernel t) = ofReal (tailF x)` for `x > 0`. -/
lemma lintegral_springKernel_Ioi {x : ℝ} (hx : 0 < x) :
    ∫⁻ t in Set.Ioi x, ENNReal.ofReal (springKernel t) = ENNReal.ofReal (tailF x) := by
  have hint := integrableOn_springKernel_Ioi hx
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi x)] springKernel := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (springKernel_pos (lt_trans hx ht)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_tailF_eq hx]

/-- **`Stage 1` Theorem 1.1 — Exact Far-Lag Continuum Tail Identity on `L²([-L, L])`:**
For any `L > 0` and any `f : ℝ → ℝ` supported on `[-L, L]` with `f² ∈ L¹(ℝ)`:
`(1/2) ∫_{t > 2L} (e^{t/2} / sinh t) (∫_u (f(u - t) - f(u))² du) dt = F(2L) ∫_u f(u)² du`. -/
theorem continuum_tension_tail_exact_L2 {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ)
    (hsupp : ∀ u, L < |u| → f u = 0)
    (hf2 : Integrable (fun u : ℝ => (f u) ^ 2) volume) :
    (1 / 2 : ℝ) * ∫ t in Set.Ioi (2 * L),
        springKernel t * ∫ u : ℝ, (f (u - t) - f u) ^ 2 =
      tailF (2 * L) * ∫ u : ℝ, (f u) ^ 2 := by
  have hEq :
      Set.EqOn
        (fun t : ℝ => springKernel t * ∫ u : ℝ, (f (u - t) - f u) ^ 2)
        (fun t : ℝ => springKernel t * (2 * ∫ u : ℝ, (f u) ^ 2))
        (Set.Ioi (2 * L)) := by
    intro t ht
    dsimp only
    rw [shift_diff_sq_disjoint_integral f hsupp hf2 ht.le]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq]
  have h2L : 0 < 2 * L := by linarith
  rw [integral_mul_const, integral_tailF_eq h2L]
  ring

/-- **`Stage 1` Theorem 1.1 — Unconditional Infinite-Dimensional Coercivity on `L²([-L, L])`:**
For any `L > 0` and any `f : ℝ → ℝ` supported on `[-L, L]` with `f² ∈ L¹(ℝ)`,
`F(2L) · ‖f‖²_{L²} ≤ continuumEnergy f` (proving `H_tension(L) ≥ F(2L) I > 0`). -/
theorem continuum_tension_strict_coercivity {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ)
    (hsupp : ∀ u, L < |u| → f u = 0)
    (hf2 : Integrable (fun u : ℝ => (f u) ^ 2) volume) :
    ENNReal.ofReal (tailF (2 * L)) * l2NormSq f ≤ continuumEnergy f := by
  have h2L : 0 < 2 * L := by linarith
  have hsub : Set.Ioi (2 * L) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi h2L.le
  have hmono :
      ENNReal.ofReal (1 / 2 : ℝ) *
        ∫⁻ t in Set.Ioi (2 * L),
          ENNReal.ofReal (springKernel t) * ∫⁻ u : ℝ, ENNReal.ofReal ((f (u - t) - f u) ^ 2) ≤
        continuumEnergy f := by
    unfold continuumEnergy
    gcongr
  have hinner : ∀ t ∈ Set.Ioi (2 * L),
      ∫⁻ u : ℝ, ENNReal.ofReal ((f (u - t) - f u) ^ 2) =
        ENNReal.ofReal 2 * l2NormSq f := by
    intro t ht
    have hshift : Integrable (fun u : ℝ => (f (u - t)) ^ 2) volume :=
      hf2.comp_sub_right t
    have hdiff_int : Integrable (fun u : ℝ => (f (u - t) - f u) ^ 2) volume := by
      have hae : (fun u : ℝ => (f (u - t) - f u) ^ 2) =ᵐ[volume]
          fun u : ℝ => (f (u - t)) ^ 2 + (f u) ^ 2 := by
        have hne_ae : ∀ᵐ u : ℝ, u ≠ L := by
          rw [ae_iff]
          have hset : {u : ℝ | ¬u ≠ L} = ({L} : Set ℝ) := by ext x; simp
          rw [hset]
          exact measure_singleton L
        exact hne_ae.mono fun u hne => shift_diff_sq_disjoint_of_ne f hsupp ht.le hne
      exact (hshift.add hf2).congr hae.symm
    have hnn1 : 0 ≤ᵐ[volume] fun u : ℝ => (f (u - t) - f u) ^ 2 :=
      Filter.Eventually.of_forall fun u => sq_nonneg _
    have hnn2 : 0 ≤ᵐ[volume] fun u : ℝ => (f u) ^ 2 :=
      Filter.Eventually.of_forall fun u => sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int hnn1,
      shift_diff_sq_disjoint_integral f hsupp hf2 ht.le,
      ENNReal.ofReal_mul (by norm_num)]
    unfold l2NormSq
    rw [← ofReal_integral_eq_lintegral_ofReal hf2 hnn2]
  have hK_meas : Measurable (fun t : ℝ => ENNReal.ofReal (springKernel t)) := by
    unfold springKernel; fun_prop
  have heval :
      ENNReal.ofReal (1 / 2 : ℝ) *
        ∫⁻ t in Set.Ioi (2 * L),
          ENNReal.ofReal (springKernel t) * ∫⁻ u : ℝ, ENNReal.ofReal ((f (u - t) - f u) ^ 2) =
        ENNReal.ofReal (tailF (2 * L)) * l2NormSq f := by
    have hcongr :
        (fun t : ℝ => ENNReal.ofReal (springKernel t) *
            ∫⁻ u : ℝ, ENNReal.ofReal ((f (u - t) - f u) ^ 2)) =ᵐ[volume.restrict (Set.Ioi (2 * L))]
          fun t : ℝ => ENNReal.ofReal (springKernel t) * (ENNReal.ofReal 2 * l2NormSq f) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hinner t ht]
    rw [lintegral_congr_ae hcongr, lintegral_mul_const _ hK_meas, lintegral_springKernel_Ioi h2L]
    have hhalf2 : ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (tailF (2 * L)) * ENNReal.ofReal 2) =
        ENNReal.ofReal (tailF (2 * L)) := by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (1 / 2 : ℝ)), mul_assoc,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [← mul_assoc, ← mul_assoc, mul_assoc (ENNReal.ofReal (1 / 2 : ℝ)), hhalf2]
  exact heval ▸ hmono

/-- **`Stage 2` Theorem 2.1 (Full Infinite-Dimensional Confining-Wall Proof via Tonelli):**
For ANY `L > 0` and ANY measurable `f : ℝ → ℝ` supported on `[-L, L]` (`∀ u, L < |u| → f u = 0`):
$$\mathrm{continuumEnergy}(f) \;\ge\;
  \int⁻_{u \in (-L, L)} \mathrm{ENNReal.ofReal}\!\left(\frac{F(L - u) + F(L + u)}{2}\right) \cdot
    \mathrm{ENNReal.ofReal}(f(u)^2).$$
No finite-dimensional Galerkin truncation is assumed! -/
theorem continuum_tension_confining_wall_L2 {L : ℝ} (f : ℝ → ℝ)
    (hmeas : Measurable f)
    (hsupp : ∀ u, L < |u| → f u = 0) :
    ∫⁻ u in Set.Ioo (-L) L,
        ENNReal.ofReal ((1 / 2 : ℝ) * (tailF (L - u) + tailF (L + u))) *
          ENNReal.ofReal ((f u) ^ 2) ≤
      continuumEnergy f := by
  have hf2_meas : Measurable (fun u : ℝ => ENNReal.ofReal ((f u) ^ 2)) :=
    (hmeas.pow_const 2).ennreal_ofReal
  have hK_meas : Measurable (fun t : ℝ => ENNReal.ofReal (springKernel t)) := by
    unfold springKernel; fun_prop
  -- Step 1: For every `t > 0`, lower-bound `∫⁻ u, (f(u-t)-f(u))²` by disjoint left + right exit strips.
  have hstrip : ∀ t : ℝ, 0 < t →
      (∫⁻ u in Set.Ioo (-L) L,
          (Set.Ioi (L + u)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f u) ^ 2)) +
      (∫⁻ v in Set.Ioo (-L) L,
          (Set.Ioi (L - v)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f v) ^ 2)) ≤
        ∫⁻ u : ℝ, ENNReal.ofReal ((f (u - t) - f u) ^ 2) := by
    intro t _ht
    have hdisj : Disjoint (Set.Ioo (-L) L) (Set.Ioi L) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact absurd hx1.2 (not_lt.mpr hx2.le)
    have hunion_le :
        (∫⁻ u in Set.Ioo (-L) L, ENNReal.ofReal ((f (u - t) - f u) ^ 2)) +
        (∫⁻ u in Set.Ioi L, ENNReal.ofReal ((f (u - t) - f u) ^ 2)) ≤
          ∫⁻ u : ℝ, ENNReal.ofReal ((f (u - t) - f u) ^ 2) := by
      rw [← lintegral_union measurableSet_Ioi hdisj]
      exact setLIntegral_le_lintegral _ _
    have hleft :
        ∫⁻ u in Set.Ioo (-L) L,
            (Set.Ioi (L + u)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f u) ^ 2) ≤
          ∫⁻ u in Set.Ioo (-L) L, ENNReal.ofReal ((f (u - t) - f u) ^ 2) := by
      refine setLIntegral_mono' measurableSet_Ioo fun u _hu => ?_
      by_cases htu : L + u < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr htu), one_mul]
        have hlt : u < t - L := by linarith
        rw [shift_diff_sq_left_exit_strip f hsupp hlt]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (L + u) from htu), zero_mul]
        exact bot_le
    have hright :
        ∫⁻ v in Set.Ioo (-L) L,
            (Set.Ioi (L - v)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f v) ^ 2) ≤
          ∫⁻ u in Set.Ioi L, ENNReal.ofReal ((f (u - t) - f u) ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_right_eq_self
          (fun u : ℝ => (Set.Ioi L).indicator (fun x => ENNReal.ofReal ((f (x - t) - f x) ^ 2)) u) t]
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun v => ?_
      by_cases hv : v ∈ Set.Ioo (-L) L
      · rw [Set.indicator_of_mem hv]
        by_cases htv : L - v < t
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr htv), one_mul]
          have hvt : L < v + t := by linarith
          have hrt : L - t < v := by linarith
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hvt)]
          have hsub : v + t - t = v := by ring
          rw [hsub, shift_diff_sq_right_exit_strip f hsupp hrt]
        · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (L - v) from htv), zero_mul]
          exact bot_le
      · rw [Set.indicator_of_notMem hv]
        exact bot_le
    exact le_trans (add_le_add hleft hright) hunion_le
  -- Measurability helpers for indicator products:
  have hm_ind_left_prod :
      Measurable (fun p : ℝ × ℝ => (Set.Ioi (L + p.2)).indicator (fun _ => (1 : ENNReal)) p.1) := by
    have hset : MeasurableSet {p : ℝ × ℝ | L + p.2 < p.1} :=
      measurableSet_lt (measurable_const.add measurable_snd) measurable_fst
    have hind : (fun p : ℝ × ℝ => (Set.Ioi (L + p.2)).indicator (fun _ => (1 : ENNReal)) p.1) =
        {p : ℝ × ℝ | L + p.2 < p.1}.indicator (fun _ => (1 : ENNReal)) := by
      ext ⟨t, u⟩; simp [Set.indicator, Set.mem_Ioi]
    rw [hind]
    exact measurable_const.indicator hset
  have hm_ind_right_prod :
      Measurable (fun p : ℝ × ℝ => (Set.Ioi (L - p.2)).indicator (fun _ => (1 : ENNReal)) p.1) := by
    have hset : MeasurableSet {p : ℝ × ℝ | L - p.2 < p.1} :=
      measurableSet_lt (measurable_const.sub measurable_snd) measurable_fst
    have hind : (fun p : ℝ × ℝ => (Set.Ioi (L - p.2)).indicator (fun _ => (1 : ENNReal)) p.1) =
        {p : ℝ × ℝ | L - p.2 < p.1}.indicator (fun _ => (1 : ENNReal)) := by
      ext ⟨t, v⟩; simp [Set.indicator, Set.mem_Ioi]
    rw [hind]
    exact measurable_const.indicator hset
  have hind_left_meas :
      Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (springKernel p.1) *
          ((Set.Ioi (L + p.2)).indicator (fun _ => (1 : ENNReal)) p.1 *
            ENNReal.ofReal ((f p.2) ^ 2))) :=
    (hK_meas.comp measurable_fst).mul (hm_ind_left_prod.mul (hf2_meas.comp measurable_snd))
  have hind_right_meas :
      Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (springKernel p.1) *
          ((Set.Ioi (L - p.2)).indicator (fun _ => (1 : ENNReal)) p.1 *
            ENNReal.ofReal ((f p.2) ^ 2))) :=
    (hK_meas.comp measurable_fst).mul (hm_ind_right_prod.mul (hf2_meas.comp measurable_snd))
  -- Step 2: Tonelli swap on left and right exit strips:
  have htonelli_left :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (springKernel t) *
            ∫⁻ u in Set.Ioo (-L) L,
              (Set.Ioi (L + u)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f u) ^ 2) =
        ∫⁻ u in Set.Ioo (-L) L,
          ENNReal.ofReal (tailF (L + u)) * ENNReal.ofReal ((f u) ^ 2) := by
    have hpull : ∀ t : ℝ,
        ENNReal.ofReal (springKernel t) *
          ∫⁻ u in Set.Ioo (-L) L,
            (Set.Ioi (L + u)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f u) ^ 2) =
          ∫⁻ u in Set.Ioo (-L) L,
            ENNReal.ofReal (springKernel t) *
              ((Set.Ioi (L + u)).indicator (fun _ => (1 : ENNReal)) t *
                ENNReal.ofReal ((f u) ^ 2)) := by
      intro t
      have hm_u : Measurable (fun u : ℝ =>
          (Set.Ioi (L + u)).indicator (fun _ => (1 : ENNReal)) t) :=
        hm_ind_left_prod.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul _ (hm_u.mul hf2_meas)).symm
    simp_rw [hpull]
    rw [lintegral_lintegral_swap hind_left_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hLu : 0 < L + u := by linarith [hu.1]
    have hrearr :
        (fun t : ℝ => ENNReal.ofReal (springKernel t) *
            ((Set.Ioi (L + u)).indicator (fun _ => (1 : ENNReal)) t *
              ENNReal.ofReal ((f u) ^ 2))) =
          fun t : ℝ =>
            ((Set.Ioi (L + u)).indicator (fun s => ENNReal.ofReal (springKernel s)) t) *
              ENNReal.ofReal ((f u) ^ 2) := by
      ext t
      by_cases htu : t ∈ Set.Ioi (L + u)
      · simp [Set.indicator_of_mem htu]
      · simp [Set.indicator_of_notMem htu]
    rw [hrearr, lintegral_mul_const _ (hK_meas.indicator measurableSet_Ioi),
      lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_left hLu.le, lintegral_springKernel_Ioi hLu]
  have htonelli_right :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (springKernel t) *
            ∫⁻ v in Set.Ioo (-L) L,
              (Set.Ioi (L - v)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f v) ^ 2) =
        ∫⁻ v in Set.Ioo (-L) L,
          ENNReal.ofReal (tailF (L - v)) * ENNReal.ofReal ((f v) ^ 2) := by
    have hpull : ∀ t : ℝ,
        ENNReal.ofReal (springKernel t) *
          ∫⁻ v in Set.Ioo (-L) L,
            (Set.Ioi (L - v)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f v) ^ 2) =
          ∫⁻ v in Set.Ioo (-L) L,
            ENNReal.ofReal (springKernel t) *
              ((Set.Ioi (L - v)).indicator (fun _ => (1 : ENNReal)) t *
                ENNReal.ofReal ((f v) ^ 2)) := by
      intro t
      have hm_v : Measurable (fun v : ℝ =>
          (Set.Ioi (L - v)).indicator (fun _ => (1 : ENNReal)) t) :=
        hm_ind_right_prod.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul _ (hm_v.mul hf2_meas)).symm
    simp_rw [hpull]
    rw [lintegral_lintegral_swap hind_right_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hLv : 0 < L - v := by linarith [hv.2]
    have hrearr :
        (fun t : ℝ => ENNReal.ofReal (springKernel t) *
            ((Set.Ioi (L - v)).indicator (fun _ => (1 : ENNReal)) t *
              ENNReal.ofReal ((f v) ^ 2))) =
          fun t : ℝ =>
            ((Set.Ioi (L - v)).indicator (fun s => ENNReal.ofReal (springKernel s)) t) *
              ENNReal.ofReal ((f v) ^ 2) := by
      ext t
      by_cases htv : t ∈ Set.Ioi (L - v)
      · simp [Set.indicator_of_mem htv]
      · simp [Set.indicator_of_notMem htv]
    rw [hrearr, lintegral_mul_const _ (hK_meas.indicator measurableSet_Ioi),
      lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_left hLv.le, lintegral_springKernel_Ioi hLv]
  -- Combine strips and pull out `1/2`:
  have hsum_strips :
      (∫⁻ u in Set.Ioo (-L) L,
          ENNReal.ofReal ((1 / 2 : ℝ) * (tailF (L - u) + tailF (L + u))) *
            ENNReal.ofReal ((f u) ^ 2)) =
        ENNReal.ofReal (1 / 2 : ℝ) *
          ((∫⁻ u in Set.Ioo (-L) L,
              ENNReal.ofReal (tailF (L + u)) * ENNReal.ofReal ((f u) ^ 2)) +
           (∫⁻ v in Set.Ioo (-L) L,
              ENNReal.ofReal (tailF (L - v)) * ENNReal.ofReal ((f v) ^ 2))) := by
    have hm1 : Measurable (fun u : ℝ => ENNReal.ofReal (tailF (L + u)) * ENNReal.ofReal ((f u) ^ 2)) := by
      have ht1 : Measurable (fun u : ℝ => tailF (L + u)) := by unfold tailF; fun_prop
      exact ht1.ennreal_ofReal.mul hf2_meas
    have hm2 : Measurable (fun u : ℝ => ENNReal.ofReal (tailF (L - u)) * ENNReal.ofReal ((f u) ^ 2)) := by
      have ht2 : Measurable (fun u : ℝ => tailF (L - u)) := by unfold tailF; fun_prop
      exact ht2.ennreal_ofReal.mul hf2_meas
    rw [← lintegral_add_left hm1]
    have hcm :
        ENNReal.ofReal (1 / 2 : ℝ) *
          ∫⁻ u in Set.Ioo (-L) L,
            (ENNReal.ofReal (tailF (L + u)) * ENNReal.ofReal ((f u) ^ 2) +
             ENNReal.ofReal (tailF (L - u)) * ENNReal.ofReal ((f u) ^ 2)) =
          ∫⁻ u in Set.Ioo (-L) L,
            ENNReal.ofReal (1 / 2 : ℝ) *
              (ENNReal.ofReal (tailF (L + u)) * ENNReal.ofReal ((f u) ^ 2) +
               ENNReal.ofReal (tailF (L - u)) * ENNReal.ofReal ((f u) ^ 2)) :=
      (lintegral_const_mul (ENNReal.ofReal (1 / 2 : ℝ)) (hm1.add hm2)).symm
    rw [hcm]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have h1 : 0 < L - u := by linarith [hu.2]
    have h2 : 0 < L + u := by linarith [hu.1]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_add (tailF_pos h1).le (tailF_pos h2).le, mul_assoc, add_mul, add_comm]
  rw [hsum_strips, ← htonelli_left, ← htonelli_right]
  have hm_t1 : Measurable (fun t : ℝ =>
      ENNReal.ofReal (springKernel t) *
        ∫⁻ u in Set.Ioo (-L) L,
          (Set.Ioi (L + u)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f u) ^ 2)) := by
    have hprod : Measurable (fun p : ℝ × ℝ =>
        (Set.Ioi (L + p.2)).indicator (fun _ => (1 : ENNReal)) p.1 *
          ENNReal.ofReal ((f p.2) ^ 2)) :=
      hm_ind_left_prod.mul (hf2_meas.comp measurable_snd)
    exact hK_meas.mul hprod.lintegral_prod_right'
  rw [← lintegral_add_left hm_t1]
  unfold continuumEnergy
  have hlint_le :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ((ENNReal.ofReal (springKernel t) *
            (∫⁻ u in Set.Ioo (-L) L,
              (Set.Ioi (L + u)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f u) ^ 2))) +
           (ENNReal.ofReal (springKernel t) *
            (∫⁻ v in Set.Ioo (-L) L,
              (Set.Ioi (L - v)).indicator (fun _ => (1 : ENNReal)) t * ENNReal.ofReal ((f v) ^ 2)))) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (springKernel t) * ∫⁻ u : ℝ, ENNReal.ofReal ((f (u - t) - f u) ^ 2) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [← mul_add]
    gcongr
    exact hstrip t ht
  exact mul_le_mul_of_nonneg_left hlint_le bot_le

/-- **`Stage 2` Theorem 2.1 — Center-Floor Spectral-Gap Inequality on `L²((-L, L))`:**
Combining Tonelli's confining-wall bound with convexity `½(F(L-u)+F(L+u)) ≥ F(L)` gives
`F(L) · ‖f‖²_{L²((-L, L))} ≤ continuumEnergy f` unconditionally for every `L > 0`! -/
theorem continuum_tension_center_floor_L2 {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ)
    (hmeas : Measurable f)
    (hsupp : ∀ u, L < |u| → f u = 0) :
    ENNReal.ofReal (tailF L) * (∫⁻ u in Set.Ioo (-L) L, ENNReal.ofReal ((f u) ^ 2)) ≤
      continuumEnergy f := by
  have hwall := continuum_tension_confining_wall_L2 f hmeas hsupp
  refine le_trans ?_ hwall
  rw [← lintegral_const_mul _ ((hmeas.pow_const 2).ennreal_ofReal)]
  refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
  have habs : |u| < L := abs_lt.mpr ⟨hu.1, hu.2⟩
  have hcenter : tailF L ≤ (1 / 2 : ℝ) * (tailF (L - u) + tailF (L + u)) := by
    have h := wall_potential_ge_center hL habs
    have hsym : tailF (L - |u|) + tailF (L + |u|) = tailF (L - u) + tailF (L + u) := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]
      · rw [abs_of_neg hu0]; ring_nf
    linarith
  gcongr

/-- **`Stage 2` Theorem 2.1 (Complete Infinite-Dimensional Zero-Prime Poincaré Gap `Z_L ≥ 1`):**
For any `0 < L ≤ L_wall` with `tailF L_wall = c0` (`L_wall ≈ 0.0856`), EVERY measurable function `f`
supported on `[-L, L]` satisfies the exact infinite-dimensional Poincaré spectral-gap inequality
`c0 · ‖f‖²_{L²((-L, L))} ≤ continuumEnergy f` (certifying `Z_L ≥ 1` with zero truncation)! -/
theorem stage2_zero_prime_poincare_gap {L L_wall c0 : ℝ}
    (hL : 0 < L) (hLe : L ≤ L_wall) (hwall : tailF L_wall = c0)
    (f : ℝ → ℝ) (hmeas : Measurable f) (hsupp : ∀ u, L < |u| → f u = 0) :
    ENNReal.ofReal c0 * (∫⁻ u in Set.Ioo (-L) L, ENNReal.ofReal ((f u) ^ 2)) ≤
      continuumEnergy f := by
  have hFL : c0 ≤ tailF L := by
    rw [← hwall]
    rcases eq_or_lt_of_le hLe with rfl | hlt
    · exact le_rfl
    · exact (tailF_strictAntiOn (Set.mem_Ioi.mpr hL) (Set.mem_Ioi.mpr (lt_trans hL hlt)) hlt).le
  refine le_trans ?_ (continuum_tension_center_floor_L2 hL f hmeas hsupp)
  gcongr

/-! ### Part 2: Exact Fourier Shift-Tension Symbol (`Stage 1` Thm. 1.1) -/

/-- **`Stage 1` Theorem 1.1 — Exact Plancherel Shift-Tension Symbol:**
For every `ω, t : ℝ` and every `z : ℂ`:
`‖exp(-i ω t) z - z‖² = 4 sin²(ω t / 2) · ‖z‖²`. -/
theorem fourier_shift_diff_sq_identity (omega t : ℝ) (z : ℂ) :
    ‖Complex.exp (-Complex.I * (omega : ℂ) * (t : ℂ)) * z - z‖ ^ 2 =
      4 * (Real.sin (omega * t / 2)) ^ 2 * ‖z‖ ^ 2 := by
  have hfac : Complex.exp (-Complex.I * (omega : ℂ) * (t : ℂ)) * z - z =
      (Complex.exp (-(omega * t : ℝ) * Complex.I) - 1) * z := by
    push_cast
    ring_nf
  rw [hfac, norm_mul, mul_pow]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have hsub :
      Complex.cos ((omega * t : ℝ) : ℂ) + -Complex.sin ((omega * t : ℝ) : ℂ) * Complex.I - 1 =
        (((Real.cos (omega * t) - 1 : ℝ) : ℂ)) + (((-Real.sin (omega * t) : ℝ) : ℂ)) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hsub]
  have hnsq :
      Complex.normSq ((((Real.cos (omega * t) - 1 : ℝ) : ℂ)) +
          (((-Real.sin (omega * t) : ℝ) : ℂ)) * Complex.I) =
        (Real.cos (omega * t) - 1) ^ 2 + (-Real.sin (omega * t)) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
    ring
  rw [hnsq]
  have htrig : (Real.cos (omega * t) - 1) ^ 2 + (-Real.sin (omega * t)) ^ 2 =
      2 * (1 - Real.cos (omega * t)) := by
    have hpyth := Real.sin_sq_add_cos_sq (omega * t)
    nlinarith
  rw [htrig]
  have hdouble : Real.cos (omega * t) = 1 - 2 * (Real.sin (omega * t / 2)) ^ 2 := by
    have h2 : omega * t = 2 * (omega * t / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hpyth := Real.sin_sq_add_cos_sq (omega * t / 2)
    linarith
  rw [hdouble]
  ring

/-! ### Part 3: Form-Domain Energy Norm & Compact Self-Adjoint Resolvent (`Stage 1` Thm. 1.1) -/

/-- **`Stage 1` Theorem 1.1 — Exact Parallelogram Identity for the Form-Domain Energy Norm:**
For any symmetric bilinear form `B` on a real inner product space `E`, `E_norm²(x) = ‖x‖² + B(x, x)`
obeys the exact parallelogram law `E_norm²(x + y) + E_norm²(x - y) = 2 E_norm²(x) + 2 E_norm²(y)`. -/
theorem energy_norm_parallelogram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hSymm : ∀ x y, B x y = B y x) (x y : E) :
    (‖x + y‖ ^ 2 + B (x + y) (x + y)) + (‖x - y‖ ^ 2 + B (x - y) (x - y)) =
      2 * (‖x‖ ^ 2 + B x x) + 2 * (‖y‖ ^ 2 + B y y) := by
  have hpar := parallelogram_law_with_norm ℝ x y
  have hBadd : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
    simp only [map_add, LinearMap.add_apply, hSymm y x]
    ring
  have hBsub : B (x - y) (x - y) = B x x - 2 * B x y + B y y := by
    simp only [map_sub, LinearMap.sub_apply, hSymm y x]
    ring
  rw [hBadd, hBsub]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

/-- **`Stage 1` Theorem 1.1 — Continuous Embedding `mathcal{Q}_L ↪ L²`:**
If `B x x ≥ 0`, then `‖x‖² ≤ ‖x‖² + B x x`, and `‖x‖² + B x x = 0 ↔ x = 0`. -/
theorem energy_norm_embedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hNonneg : ∀ x, 0 ≤ B x x) (x : E) :
    ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + B x x ∧ (‖x‖ ^ 2 + B x x = 0 ↔ x = 0) := by
  refine ⟨by linarith [hNonneg x], ?_⟩
  constructor
  · intro h0
    have hnorm0 : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖, hNonneg x]
    have hnorm : ‖x‖ = 0 := sq_eq_zero_iff.mp hnorm0
    exact norm_eq_zero.mp hnorm
  · rintro rfl
    simp

/-- **`Stage 1` Theorem 1.1 — Dense Eigenspace Decomposition of a Compact Self-Adjoint Resolvent:**
For ANY compact symmetric bounded resolvent `R : E →L[ℝ] E` on a complete Hilbert space `E`,
the orthogonal complement of the span of all eigenspaces of `R` is `{0}`. -/
theorem compact_resolvent_eigenspaces_dense {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R : E →L[ℝ] E) (hCompact : IsCompactOperator R) (hSymm : R.IsSymmetric) :
    (⨆ μ, Module.End.eigenspace (R : Module.End ℝ E) μ)ᗮ = ⊥ :=
  R.orthogonalComplement_iSup_eigenspaces_eq_bot hCompact hSymm

/-- **`Stage 1` Theorem 1.1 — Finite Multiplicity of Every Nonzero Resolvent Eigenvalue:**
Every eigenspace `ker(R - μ I)` with `μ ≠ 0` is finite-dimensional. -/
theorem compact_resolvent_eigenspace_finDim {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R : E →L[ℝ] E) (hCompact : IsCompactOperator R) (μ : ℝ) (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace R.toLinearMap μ) :=
  R.finite_dimensional_eigenspace hCompact μ hμ

/-- **`Stage 1` Theorem 1.1 — Exact Reciprocal Eigenvalue Map `R = (H + I)⁻¹`:**
If `R` is strictly positive (`∀ x ≠ 0, 0 < ⟨x, R x⟩`), `R x = μ • x` with `x ≠ 0`, and
`H (R x) + R x = x` (so `R = (H + I)⁻¹`), then `0 < μ` and `H x = (μ⁻¹ - 1) • x`! -/
theorem compact_resolvent_reciprocal_eigenvalue {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →ₗ[ℝ] E) (R : E →L[ℝ] E)
    (hPos : ∀ z, z ≠ 0 → 0 < inner ℝ z (R z))
    (hRes : ∀ z, H (R z) + R z = z)
    {x : E} (hx : x ≠ 0) {μ : ℝ} (heig : R x = μ • x) :
    0 < μ ∧ H x = (μ⁻¹ - 1) • x := by
  have hμ_pos : 0 < μ := by
    have h1 : 0 < inner ℝ x (R x) := hPos x hx
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    nlinarith
  refine ⟨hμ_pos, ?_⟩
  have hRx := hRes x
  rw [heig, map_smul] at hRx
  have hstep : μ • H x = (1 - μ) • x := by
    have h1 : μ • H x = x - μ • x := eq_sub_of_add_eq hRx
    rw [h1, sub_smul, one_smul]
  calc
    H x = (μ⁻¹ * μ) • H x := by rw [inv_mul_cancel₀ hμ_pos.ne', one_smul]
    _ = μ⁻¹ • (μ • H x) := by rw [mul_smul]
    _ = μ⁻¹ • ((1 - μ) • x) := by rw [hstep]
    _ = (μ⁻¹ * (1 - μ)) • x := by rw [smul_smul]
    _ = (μ⁻¹ - 1) • x := by
          congr 1
          field_simp [hμ_pos.ne']

/-- **`Stage 1` Theorem 1.1 — Spectral-Gap Lower Bound from Resolvent Norm Bound:**
If `⟨x, R x⟩ ≤ c ‖x‖²` (`c > 0`), then every eigenvalue `μ > 0` of `R` satisfies `μ ≤ c`,
and hence the corresponding Hamiltonian eigenvalue `λ = μ⁻¹ - 1` satisfies `c⁻¹ - 1 ≤ λ`! -/
theorem compact_resolvent_eigenvalue_lower_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ z, inner ℝ z (R z) ≤ c * ‖z‖ ^ 2)
    {x : E} (hx : x ≠ 0) {μ : ℝ} (hμ : 0 < μ) (heig : R x = μ • x) :
    c⁻¹ - 1 ≤ μ⁻¹ - 1 := by
  have h1 := hbound x
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hμc : μ ≤ c := by nlinarith
  have hinv : c⁻¹ ≤ μ⁻¹ := (inv_le_inv₀ hc hμ).mpr hμc
  linarith

end GenesisRiemann.WaveCFunctionalAnalysis
