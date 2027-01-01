import Ising.PaperI.ComplexAnalysis.Coverings.PuiseuxLift
import Ising.PaperI.ComplexAnalysis.Coverings.PuiseuxCycles
import Ising.PaperI.ComplexAnalysis.Coverings.PuiseuxBranch

/-!
# Stage C1b: Puiseux parametrisation of the roots near a bad point

Second half of the local analysis behind Lemma `lem:cover`
(`manuscript/ising_obstructions_combined.tex`
l.2416-2422). Plane analysis only.

* `combRS_local_puiseux`: near any `c`, the roots over `0 < |z - c| < ε` are the values
  `φ_i(t)`, `tᵉⁱ = z - c`, of single-valued branches `φ_i` meromorphic at `t = 0`. Route: from
  `combRS_halfplane_roots`, one cycle of `σ` per branch, `e_i = Function.minimalPeriod σ i`,
  `φ_i(t) = Y i (e_i · log t)`; single-valued because `Y i (w + 2πi e_i) = Y i w`, analytic across
  the branch cut of `Complex.log` for the same reason; `|φ_i(t)| ≤ B |t|^{-e_i b}` by
  `artAlg_pole_clearing` centred at `c`, so `t^{e_i b} φ_i` is bounded and extends
  (`Complex.differentiableOn_update_limUnder_of_bddAbove`), i.e. `φ_i` is meromorphic at `0`;
  the multiset identity counts the `Σ e_i = n` distinct roots.
* `combRS_puiseux_exists`: Puiseux data for the whole bad set (radii shrunk to make the discs
  about distinct bad points disjoint, which is possible because the bad set is discrete).
* `combRS_puiseux_base`: a germ `F` analytic at `0` and a root of `P_z` near `0` lies on a cycle of
  length `1` at `0` when `0` is bad (l.2429: "the analytic germ `f` is invariant under local
  monodromy about the origin"). Route: `F(tᵉ) = φ_i(ζ(t) t)` with `ζ(t)` an `e`-th root of unity,
  locally constant hence constant on the punctured disc; then `φ_i(ζ' t) = φ_i(t)` for every
  `e`-th root of unity `ζ'`, contradicting distinctness of the roots unless `e = 1`.

Degenerate cases checked: `n = 0` (no roots, no bad point: `m = 0`); `n = 1` (`P = Y + a_0`, bad
points are the poles of `a_0`, one cycle of length `1` with `φ(t) = -a_0(c + t)`); no bad point at
all (the data are vacuous).

Helpers: `CombRSPuiseuxCycles.lean` (the cycles of `σ` as a multiset identity) and
`CombRSPuiseuxBranch.lean` (the branch `t ↦ Y i (e log t)` of one cycle: analytic off `0`,
values over the `e`-th roots, meromorphic at `0`). The two global statements of
`CombRSPuiseuxLift.lean` are used as stated.
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

/-- **Local Puiseux parametrisation** (l.2416-2422). For meromorphic coefficients with a discrete
bad set and any `c ∈ ℂ` there are `ε > 0`, cycle lengths `e i ≥ 1` and branches `φ i`,
meromorphic at `0` and analytic on `0 < |t|^{e i} < ε`, such that for `0 < |z - c| < ε` the point
`z` is good and the roots of `P_z` are the values `φ i t` over the `e i`-th roots `t` of `z - c`. -/
theorem combRS_local_puiseux {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ)
    (hbad : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a) (c : ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (m : ℕ) (e : Fin m → ℕ) (φ : Fin m → ℂ → ℂ),
      (∀ i, 1 ≤ e i) ∧ (∀ i, MeromorphicAt (φ i) 0) ∧
      (∀ i t, t ≠ 0 → ‖t‖ ^ e i < ε → AnalyticAt ℂ (φ i) t) ∧
      ∀ z : ℂ, 0 < ‖z - c‖ → ‖z - c‖ < ε → z ∉ artAlgBad a ∧
        (artAlgPoly a z).roots = ∑ i, (Polynomial.nthRoots (e i) (z - c)).map (φ i) := by
  -- the punctured disc `0 < |z - c| < ε` contains no bad point
  obtain ⟨ε, hε, hεgood⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ z : ℂ, 0 < ‖z - c‖ → ‖z - c‖ < ε → z ∉ artAlgBad a := by
    have h := hbad c
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨ε, hε, hε'⟩ := h
    refine ⟨ε, hε, fun z hz1 hz2 ↦ hε' ?_ ?_⟩
    · rw [dist_eq_norm]
      exact hz2
    · intro hzc
      rw [hzc, sub_self, norm_zero] at hz1
      exact lt_irrefl _ hz1
  obtain ⟨Y, σ, hYan, hYroots, hYper⟩ := combRS_halfplane_roots a hε hεgood
  obtain ⟨m, r, hcyc⟩ := combRS_puiseux_cycles σ
  have he1 : ∀ i, 1 ≤ Function.minimalPeriod σ (r i) := fun i ↦
    combRS_puiseux_minimalPeriod_pos σ (r i)
  -- the deck shift `w ↦ w + 2πik` acts on the roots by `σᵏ`
  have hshift : ∀ (k : ℕ) (i : Fin n) (w : ℂ), w.re < Real.log ε →
      Y i (w + k * (2 * (Real.pi : ℂ) * Complex.I)) = Y ((σ ^ k) i) w := by
    intro k
    induction k with
    | zero =>
      intro i w _
      simp
    | succ k ih =>
      intro i w hw
      have hre : (w + k * (2 * (Real.pi : ℂ) * Complex.I)).re < Real.log ε := by
        simpa using hw
      have e1 : w + ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (w + k * (2 * (Real.pi : ℂ) * Complex.I)) + 2 * (Real.pi : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e1, hYper i _ hre, ih (σ i) w hw, pow_succ, Equiv.Perm.mul_apply]
  have hper : ∀ i, ∀ w : ℂ, w.re < Real.log ε →
      Y (r i) (w + (Function.minimalPeriod σ (r i) : ℕ) * (2 * (Real.pi : ℂ) * Complex.I)) =
        Y (r i) w := by
    intro i w hw
    rw [hshift _ _ w hw]
    congr 1
    exact Function.iterate_minimalPeriod
  have hroot : ∀ j, ∀ w : ℂ, w.re < Real.log ε → c + Complex.exp w ∉ artAlgBad a ∧
      (artAlgPoly a (c + Complex.exp w)).IsRoot (Y j w) := by
    intro j w hw
    have hnorm : ‖c + Complex.exp w - c‖ = Real.exp w.re := by
      rw [add_sub_cancel_left, Complex.norm_exp]
    refine ⟨hεgood _ (by rw [hnorm]; exact Real.exp_pos _) ?_, ?_⟩
    · rw [hnorm]
      exact (Real.lt_log_iff_exp_lt hε).mp hw
    · have hmem : Y j w ∈ (artAlgPoly a (c + Complex.exp w)).roots := by
        rw [hYroots w hw]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
      exact (Polynomial.mem_roots (artAlgPoly_monic a _).ne_zero).mp hmem
  refine ⟨ε, hε, m, fun i ↦ Function.minimalPeriod σ (r i),
    fun i t ↦ Y (r i) ((Function.minimalPeriod σ (r i) : ℕ) * Complex.log t), he1,
    fun i ↦ ?_, fun i t ht htε ↦ ?_, fun z hz1 hz2 ↦ ?_⟩
  · exact combRS_puiseux_branch_meromorphicAt a ha hε (he1 i) (hYan (r i)) (hroot (r i))
      (hper i)
  · exact combRS_puiseux_branch_analyticAt (hYan (r i)) (hper i) ht htε
  · refine ⟨hεgood z hz1 hz2, ?_⟩
    have hzc : z - c ≠ 0 := norm_pos_iff.mp hz1
    have hw₀ : (Complex.log (z - c)).re < Real.log ε := by
      rw [Complex.log_re]
      exact Real.log_lt_log hz1 hz2
    have hz : c + Complex.exp (Complex.log (z - c)) = z := by
      rw [Complex.exp_log hzc]
      ring
    have hR := hYroots _ hw₀
    rw [hz] at hR
    rw [hR]
    have hsum : ∀ i, (Polynomial.nthRoots (Function.minimalPeriod σ (r i)) (z - c)).map
        (fun t ↦ Y (r i) ((Function.minimalPeriod σ (r i) : ℕ) * Complex.log t)) =
        (Multiset.range (Function.minimalPeriod σ (r i))).map
          (fun k ↦ Y ((σ ^ k) (r i)) (Complex.log (z - c))) := by
      intro i
      rw [combRS_puiseux_branch_nthRoots (he1 i) (hper i) hzc hz2]
      exact Multiset.map_congr rfl fun k _ ↦ hshift k (r i) _ hw₀
    rw [Finset.sum_congr rfl fun i _ ↦ hsum i]
    exact (hcyc fun j ↦ Y j (Complex.log (z - c))).symm

/-- **Puiseux data exist** (l.2422, "carrying out this procedure for every cycle and every `a`").
For meromorphic coefficients with a discrete bad set there is a `combRS_PuiseuxData a`. -/
theorem combRS_puiseux_exists {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ)
    (hbad : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a) :
    Nonempty (combRS_PuiseuxData a) := by
  choose ε hε m e φ he hmero han hroots using combRS_local_puiseux a ha hbad
  have hfar : ∀ c c', c' ∈ artAlgBad a → c ≠ c' → ε c ≤ ‖c - c'‖ := by
    intro c c' hc' hcc'
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖c' - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hcc'))
    rw [norm_sub_rev] at hlt
    exact (hroots c c' hpos hlt).1 hc'
  refine ⟨⟨fun c ↦ ε c / 2, m, e, φ, fun c ↦ half_pos (hε c), ?_, he,
    fun c _ i ↦ hmero c i, ?_, ?_, ?_⟩⟩
  · intro c hc c' hc' hcc'
    have h1 := hfar c c' hc' hcc'
    have h2 := hfar c' c hc (Ne.symm hcc')
    rw [norm_sub_rev] at h2
    linarith
  · intro c _ i t ht htε
    exact han c i t ht (by linarith [hε c])
  · intro c _ z hz1 hz2
    exact hroots c z hz1 (by linarith [hε c])
  · intro c _ i t ht htε
    have hzc : c + t ^ e c i - c = t ^ e c i := add_sub_cancel_left c _
    have hpos : 0 < ‖c + t ^ e c i - c‖ := by
      rw [hzc, norm_pow]
      exact pow_pos (norm_pos_iff.mpr ht) _
    have hlt : ‖c + t ^ e c i - c‖ < ε c := by
      rw [hzc, norm_pow]
      linarith [hε c]
    obtain ⟨hgood, hR⟩ := hroots c _ hpos hlt
    refine ⟨hgood, ?_⟩
    have hmem : φ c i t ∈ (artAlgPoly a (c + t ^ e c i)).roots := by
      rw [hR, Multiset.mem_sum]
      refine ⟨i, Finset.mem_univ i, Multiset.mem_map_of_mem _ ?_⟩
      rw [Polynomial.mem_nthRoots (he c i), hzc]
    exact (Polynomial.mem_roots (artAlgPoly_monic a _).ne_zero).mp hmem

/-- **The germ lies on an unramified cycle** (l.2429). If `F` is analytic at `0`, `F(z)` is a root
of `P_z` on a punctured neighbourhood of `0`, and `0` is a bad point, then some cycle at `0` has
length `1` and its branch agrees with `F` on a punctured neighbourhood of `0`. -/
theorem combRS_puiseux_base {n : ℕ} {a : Fin n → ℂ → ℂ} (D : combRS_PuiseuxData a)
    {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hroot : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly a z).IsRoot (F z))
    (h0 : (0 : ℂ) ∈ artAlgBad a) :
    ∃ i : Fin (D.m 0), D.e 0 i = 1 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), D.φ 0 i t = F t := by
  have hrad := D.rad_pos 0
  have hradev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < D.rad 0 := by
    refine nhdsWithin_le_nhds ?_
    have := ball_mem_nhds (0 : ℂ) hrad
    filter_upwards [this] with z hz
    simpa using hz
  -- `G_i(t) = F(tᵉ) - φ_i(t)` is meromorphic at `0`
  have hmerG : ∀ i, MeromorphicAt (fun t ↦ F (t ^ D.e 0 i) - D.φ 0 i t) 0 := by
    intro i
    have hpow : AnalyticAt ℂ (fun t : ℂ ↦ t ^ D.e 0 i) 0 :=
      Differentiable.analyticAt (by fun_prop) 0
    have hp0 : (fun t : ℂ ↦ t ^ D.e 0 i) 0 = 0 := zero_pow (by have := D.e_pos 0 i; omega)
    have hFe : AnalyticAt ℂ (fun t : ℂ ↦ F (t ^ D.e 0 i)) 0 := hF.comp_of_eq hpow hp0
    exact hFe.meromorphicAt.sub (D.mero 0 h0 i)
  -- some `G_i` vanishes on a punctured neighbourhood of `0`
  have hex : ∃ i, ∀ᶠ t in 𝓝[≠] (0 : ℂ), F (t ^ D.e 0 i) - D.φ 0 i t = 0 := by
    by_contra hne
    have hev : ∀ i, ∀ᶠ t in 𝓝[≠] (0 : ℂ), F (t ^ D.e 0 i) - D.φ 0 i t ≠ 0 := fun i ↦
      ((hmerG i).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h ↦ hne ⟨i, h⟩
    have hev2 : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ t : ℂ, t ^ D.e 0 i = z →
        F (t ^ D.e 0 i) - D.φ 0 i t ≠ 0 := fun i ↦
      combRS_puiseux_eventually_pow (D.e_pos 0 i) (hev i)
    obtain ⟨z, hz, hzF, hzr, hz0⟩ :=
      ((eventually_all.mpr hev2).and (hroot.and (hradev.and self_mem_nhdsWithin))).exists
    have hz0' : z ≠ 0 := hz0
    obtain ⟨_, hR⟩ := D.roots 0 h0 z (by simpa using hz0') (by simpa using hzr)
    have hmem : F z ∈ (artAlgPoly a z).roots :=
      (Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero).mpr hzF
    rw [hR, Multiset.mem_sum] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    obtain ⟨t, ht, hti⟩ := Multiset.mem_map.mp hi
    rw [sub_zero, Polynomial.mem_nthRoots (D.e_pos 0 i)] at ht
    exact hz i t ht (by rw [ht, hti, sub_self])
  obtain ⟨i, hi⟩ := hex
  -- the cycle has length `1`: otherwise `φ_i(ζ t) = φ_i(t)` for a root of unity `ζ ≠ 1`
  have he1 : D.e 0 i = 1 := by
    by_contra hne
    have hlt : 1 < D.e 0 i := lt_of_le_of_ne (D.e_pos 0 i) (Ne.symm hne)
    have hζ := Complex.isPrimitiveRoot_exp (D.e 0 i) (by omega)
    have hζ1 : ‖Complex.exp (2 * Real.pi * Complex.I / (D.e 0 i : ℕ))‖ = 1 :=
      hζ.norm'_eq_one (by omega)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hi
    obtain ⟨δ, hδ, hδ'⟩ := hi
    set s : ℝ := min δ (min 1 (D.rad 0)) / 2 with hs
    have hspos : 0 < s := by
      have : 0 < min δ (min 1 (D.rad 0)) := lt_min hδ (lt_min one_pos hrad)
      positivity
    have hsδ : s < δ := by
      have := min_le_left δ (min 1 (D.rad 0))
      linarith
    have hs1 : s < 1 := by
      have := min_le_right δ (min 1 (D.rad 0))
      have := min_le_left 1 (D.rad 0)
      linarith
    have hsr : s < D.rad 0 := by
      have := min_le_right δ (min 1 (D.rad 0))
      have := min_le_right 1 (D.rad 0)
      linarith
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (D.e 0 i : ℕ))
    set t : ℂ := (s : ℂ) with htdef
    have htn : ‖t‖ = s := by
      rw [htdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
    have ht0 : t ≠ 0 := by
      rw [← norm_pos_iff, htn]
      exact hspos
    have hζt0 : ζ * t ≠ 0 := mul_ne_zero (by rw [← norm_pos_iff, hζ1]; exact one_pos) ht0
    have hζtn : ‖ζ * t‖ = s := by rw [norm_mul, hζ1, htn, one_mul]
    have hφt : D.φ 0 i t = F (t ^ D.e 0 i) := by
      have := hδ' (by rw [dist_zero_right, htn]; exact hsδ) ht0
      exact (sub_eq_zero.mp this).symm
    have hφζt : D.φ 0 i (ζ * t) = F ((ζ * t) ^ D.e 0 i) := by
      have := hδ' (by rw [dist_zero_right, hζtn]; exact hsδ) hζt0
      exact (sub_eq_zero.mp this).symm
    have hpowζ : (ζ * t) ^ D.e 0 i = t ^ D.e 0 i := by
      rw [mul_pow, hζ.pow_eq_one, one_mul]
    -- the roots over `z = tᵉ`
    set z : ℂ := t ^ D.e 0 i with hzdef
    have hzn : ‖z‖ = s ^ D.e 0 i := by rw [hzdef, norm_pow, htn]
    have hzpos : 0 < ‖z - 0‖ := by
      rw [sub_zero, hzn]
      exact pow_pos hspos _
    have hzr : ‖z - 0‖ < D.rad 0 := by
      rw [sub_zero, hzn]
      calc s ^ D.e 0 i ≤ s := pow_le_of_le_one hspos.le hs1.le (by omega)
        _ < D.rad 0 := hsr
    obtain ⟨hgood, hR⟩ := D.roots 0 h0 z hzpos hzr
    have hnd : (artAlgPoly a z).roots.Nodup := by
      by_contra hnd
      exact hgood fun hc ↦ hnd hc.2
    rw [hR] at hnd
    have hle : (Polynomial.nthRoots (D.e 0 i) (z - 0)).map (D.φ 0 i) ≤
        ∑ j, (Polynomial.nthRoots (D.e 0 j) (z - 0)).map (D.φ 0 j) :=
      Finset.single_le_sum (fun j _ ↦ Multiset.zero_le _) (Finset.mem_univ i)
    have hinj := Multiset.inj_on_of_nodup_map (Multiset.nodup_of_le hle hnd)
    have htmem : t ∈ Polynomial.nthRoots (D.e 0 i) (z - 0) := by
      rw [Polynomial.mem_nthRoots (D.e_pos 0 i), sub_zero]
    have hζtmem : ζ * t ∈ Polynomial.nthRoots (D.e 0 i) (z - 0) := by
      rw [Polynomial.mem_nthRoots (D.e_pos 0 i), sub_zero, hpowζ]
    have heq : ζ * t = t := hinj _ hζtmem _ htmem (by rw [hφζt, hφt, hpowζ])
    have hζ1' : ζ = 1 := by
      have : ζ * t = 1 * t := by rw [heq, one_mul]
      exact mul_right_cancel₀ ht0 this
    exact hζ.ne_one hlt hζ1'
  refine ⟨i, he1, ?_⟩
  filter_upwards [hi] with t ht
  rw [he1, pow_one, sub_eq_zero] at ht
  exact ht.symm

end

end Ising3D
