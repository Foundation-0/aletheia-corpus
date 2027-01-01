import Ising.PaperI.ComplexAnalysis.Coverings.PuiseuxLift

/-!
# Stage C1b helpers: the single-valued branch of one cycle

Let `g` be analytic on the half-plane `H = {Re w < log ε}` with `g (w + 2πi e) = g w`. The
branch `φ t = g (e log t)` of the cycle (`z - c = tᵉ = exp (e log t)`) is

* independent of the choice of the logarithm (`combRS_puiseux_log_eq`), hence analytic on
  `0 < |t|ᵉ < ε` across the branch cut of `Complex.log` (`combRS_puiseux_branch_analyticAt`);
* evaluated over the `e`-th roots of `z - c` it gives the values `g (log z + 2πik)`, `k < e`
  (`combRS_puiseux_branch_nthRoots`);
* meromorphic at `t = 0` when the values of `g` are roots of `P_{c + exp w}`
  (`combRS_puiseux_branch_meromorphicAt`): the pole-clearing bound `artAlg_pole_clearing`
  makes `t^{eb} Q(c + tᵉ) φ(t)` bounded near `0`, and the removable singularity theorem applies.
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

/-- **Periodicity for all integer multiples.** If `g (w + 2πi e) = g w` on the half-plane
`Re w < log ε`, then `g (w + j · 2πi e) = g w` there for every integer `j`. -/
theorem combRS_puiseux_periodic_int {g : ℂ → ℂ} {ε : ℝ} {e : ℕ}
    (hper : ∀ w : ℂ, w.re < Real.log ε →
      g (w + e * (2 * (Real.pi : ℂ) * Complex.I)) = g w) (j : ℤ) {w : ℂ}
    (hw : w.re < Real.log ε) :
    g (w + j * (e * (2 * (Real.pi : ℂ) * Complex.I))) = g w := by
  induction j using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hre : (w + (k : ℤ) * (e * (2 * (Real.pi : ℂ) * Complex.I))).re < Real.log ε := by
      simpa using hw
    rw [← ih, ← hper _ hre]
    congr 1
    push_cast
    ring
  | pred k ih =>
    have hre : (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (e * (2 * (Real.pi : ℂ) * Complex.I))).re <
        Real.log ε := by
      simpa using hw
    rw [← ih, ← hper _ hre]
    congr 1
    push_cast
    ring

/-- The real part of `e L` for a logarithm `L` of `t` is `log (|t|ᵉ)`, so it lies below `log ε`
when `|t|ᵉ < ε`. -/
theorem combRS_puiseux_re_lt {ε : ℝ} {e : ℕ} {L t : ℂ} (hL : Complex.exp L = t)
    (htε : ‖t‖ ^ e < ε) : ((e : ℂ) * L).re < Real.log ε := by
  have ht : t ≠ 0 := hL ▸ Complex.exp_ne_zero L
  have hre : L.re = Real.log ‖t‖ := by
    rw [← hL, Complex.norm_exp, Real.log_exp]
  have h1 : ((e : ℂ) * L).re = Real.log (‖t‖ ^ e) := by
    rw [Real.log_pow, ← hre]
    simp
  rw [h1]
  exact Real.log_lt_log (pow_pos (norm_pos_iff.mpr ht) e) htε

/-- **Independence of the logarithm.** If `g` has period `2πi e` on the half-plane and `L` is any
logarithm of `t` with `Re (e L) < log ε`, then `g (e log t) = g (e L)`. -/
theorem combRS_puiseux_log_eq {g : ℂ → ℂ} {ε : ℝ} {e : ℕ}
    (hper : ∀ w : ℂ, w.re < Real.log ε →
      g (w + e * (2 * (Real.pi : ℂ) * Complex.I)) = g w) {L t : ℂ} (hL : Complex.exp L = t)
    (hre : ((e : ℂ) * L).re < Real.log ε) :
    g (e * Complex.log t) = g (e * L) := by
  have ht : t ≠ 0 := hL ▸ Complex.exp_ne_zero L
  have hexp : Complex.exp (Complex.log t) = Complex.exp L := by rw [Complex.exp_log ht, hL]
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  rw [hj, ← combRS_puiseux_periodic_int hper j hre]
  congr 1
  ring

/-- **The branch is analytic off `0`.** If `g` is analytic on the half-plane `Re w < log ε` and
has period `2πi e` there, then `t ↦ g (e log t)` is analytic at every `t₀ ≠ 0` with
`|t₀|ᵉ < ε`: near `t₀` it equals `g (e L(t))` for the analytic logarithm
`L(t) = log t₀ + log (t / t₀)`. -/
theorem combRS_puiseux_branch_analyticAt {g : ℂ → ℂ} {ε : ℝ} {e : ℕ}
    (hg : AnalyticOnNhd ℂ g {w : ℂ | w.re < Real.log ε})
    (hper : ∀ w : ℂ, w.re < Real.log ε →
      g (w + e * (2 * (Real.pi : ℂ) * Complex.I)) = g w)
    {t₀ : ℂ} (ht₀ : t₀ ≠ 0) (hε₀ : ‖t₀‖ ^ e < ε) :
    AnalyticAt ℂ (fun t ↦ g (e * Complex.log t)) t₀ := by
  set L : ℂ → ℂ := fun t ↦ Complex.log t₀ + Complex.log (t / t₀) with hLdef
  have hLan : AnalyticAt ℂ L t₀ := by
    refine analyticAt_const.add ?_
    have h1 : t₀ / t₀ ∈ Complex.slitPlane := by
      rw [div_self ht₀]
      exact Complex.one_mem_slitPlane
    have hdiv : AnalyticAt ℂ (fun t : ℂ ↦ t / t₀) t₀ :=
      (Differentiable.analyticAt (by fun_prop) t₀)
    exact (analyticAt_clog h1).comp_of_eq hdiv rfl
  have hL0 : L t₀ = Complex.log t₀ := by simp [hLdef, div_self ht₀]
  have hgan : AnalyticAt ℂ g ((e : ℂ) * L t₀) := by
    refine hg _ ?_
    rw [hL0]
    exact combRS_puiseux_re_lt (Complex.exp_log ht₀) hε₀
  have hinner : AnalyticAt ℂ (fun t ↦ (e : ℂ) * L t) t₀ := analyticAt_const.mul hLan
  have hcomp : AnalyticAt ℂ (fun t ↦ g (e * L t)) t₀ := hgan.comp_of_eq hinner rfl
  refine hcomp.congr ?_
  have hopen : IsOpen {t : ℂ | t ≠ 0 ∧ ‖t‖ ^ e < ε} :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow e) continuous_const)
  filter_upwards [hopen.mem_nhds ⟨ht₀, hε₀⟩] with t ht
  have hexp : Complex.exp (L t) = t := by
    simp only [hLdef, Complex.exp_add, Complex.exp_log ht₀,
      Complex.exp_log (div_ne_zero ht.1 ht₀)]
    field_simp
  exact (combRS_puiseux_log_eq hper hexp (combRS_puiseux_re_lt hexp ht.2)).symm

/-- **The branch over the `e`-th roots.** For `0 < |z| < ε` the values of `t ↦ g (e log t)` at
the `e`-th roots `t` of `z` are the values `g (log z + 2πik)`, `k < e`. -/
theorem combRS_puiseux_branch_nthRoots {g : ℂ → ℂ} {ε : ℝ} {e : ℕ} (he : 1 ≤ e)
    (hper : ∀ w : ℂ, w.re < Real.log ε →
      g (w + e * (2 * (Real.pi : ℂ) * Complex.I)) = g w)
    {z : ℂ} (hz : z ≠ 0) (hzε : ‖z‖ < ε) :
    (Polynomial.nthRoots e z).map (fun t ↦ g (e * Complex.log t)) =
      (Multiset.range e).map
        (fun k : ℕ ↦ g (Complex.log z + k * (2 * (Real.pi : ℂ) * Complex.I))) := by
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  have hζ := Complex.isPrimitiveRoot_exp e (by omega)
  have hα : Complex.exp (Complex.log z / e) ^ e = z := by
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ he0, Complex.exp_log hz]
  rw [hζ.nthRoots_eq hα, Multiset.map_map]
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply]
  set L : ℂ := (Complex.log z + k * (2 * Real.pi * Complex.I)) / e with hLdef
  have hL : Complex.exp L =
      Complex.exp (2 * Real.pi * Complex.I / e) ^ k * Complex.exp (Complex.log z / e) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    rw [hLdef]
    field_simp
    ring
  have heL : (e : ℂ) * L = Complex.log z + k * (2 * Real.pi * Complex.I) := by
    rw [hLdef]
    field_simp
  have hre : ((e : ℂ) * L).re < Real.log ε := by
    rw [heL]
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simpa [Complex.log_re] using Real.log_lt_log hz' hzε
  rw [← hL, combRS_puiseux_log_eq hper rfl hre, heL]

/-- **The branch is meromorphic at `t = 0`.** If moreover every value `g w` on the half-plane is
a root of `P_{c + exp w}` over a good point, with coefficients `a_j` meromorphic on `ℂ`, then
`t ↦ g (e log t)` is meromorphic at `0`: by `artAlg_pole_clearing` centred at `c`,
`t^{eb} Q(c + tᵉ) g (e log t)` is bounded on a punctured disc, so it extends analytically over
`0` (removable singularity theorem), and `Q(c + tᵉ) ≠ 0` near `0`. -/
theorem combRS_puiseux_branch_meromorphicAt {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ) {c : ℂ} {ε : ℝ} (hε : 0 < ε) {e : ℕ}
    (he : 1 ≤ e) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g {w : ℂ | w.re < Real.log ε})
    (hroot : ∀ w : ℂ, w.re < Real.log ε → c + Complex.exp w ∉ artAlgBad a ∧
      (artAlgPoly a (c + Complex.exp w)).IsRoot (g w))
    (hper : ∀ w : ℂ, w.re < Real.log ε →
      g (w + e * (2 * (Real.pi : ℂ) * Complex.I)) = g w) :
    MeromorphicAt (fun t ↦ g (e * Complex.log t)) 0 := by
  obtain ⟨b, Q, hQ, B, hB⟩ := artAlg_pole_clearing a ha c ε
  set φ : ℂ → ℂ := fun t ↦ g (e * Complex.log t)
  set d : ℂ → ℂ := fun t ↦ (t ^ e) ^ b * Q.eval (c + t ^ e)
  set h : ℂ → ℂ := fun t ↦ d t * φ t with hh
  set ρ : ℝ := min 1 ε / 2 with hρ
  have hmin : 0 < min 1 ε := lt_min one_pos hε
  have hρpos : 0 < ρ := by positivity
  have hsmall : ∀ t : ℂ, ‖t‖ < ρ → ‖t‖ ^ e < ε := by
    intro t ht
    have h1 : ‖t‖ < 1 := by linarith [min_le_left 1 ε]
    calc ‖t‖ ^ e ≤ ‖t‖ := pow_le_of_le_one (norm_nonneg _) h1.le (by omega)
      _ < ε := by linarith [min_le_right 1 ε]
  have hdd : Differentiable ℂ d :=
    (by fun_prop : Differentiable ℂ fun t : ℂ ↦ (t ^ e) ^ b).mul
      (Q.differentiable.comp (by fun_prop : Differentiable ℂ fun t : ℂ ↦ c + t ^ e))
  have hdiff : DifferentiableOn ℂ h (ball 0 ρ \ {0}) := by
    intro t ht
    have ht0 : t ≠ 0 := ht.2
    have htρ : ‖t‖ < ρ := by simpa using ht.1
    have hφa := combRS_puiseux_branch_analyticAt hg hper ht0 (hsmall t htρ)
    exact ((hdd t).mul hφa.differentiableAt).differentiableWithinAt
  have hbdd : BddAbove (norm ∘ h '' (ball 0 ρ \ {0})) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : t ≠ 0 := ht.2
    have htρ : ‖t‖ < ρ := by simpa using ht.1
    have hre := combRS_puiseux_re_lt (Complex.exp_log ht0) (hsmall t htρ)
    obtain ⟨hgood, hr⟩ := hroot _ hre
    have hexp : Complex.exp (e * Complex.log t) = t ^ e := by
      rw [Complex.exp_natCast_mul, Complex.exp_log ht0]
    rw [hexp] at hgood hr
    have hmem : c + t ^ e ∈ closedBall c ε := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_pow]
      exact (hsmall t htρ).le
    have := hB _ hmem hgood _ hr
    rw [add_sub_cancel_left] at this
    exact this
  have hF := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hρpos)
    hdiff hbdd
  have hFan : AnalyticAt ℂ (Function.update h 0 (limUnder (𝓝[≠] 0) h)) 0 :=
    hF.analyticAt (ball_mem_nhds 0 hρpos)
  refine (hFan.meromorphicAt.div (hdd.analyticAt 0).meromorphicAt).congr ?_
  have hQne : ∀ᶠ t in 𝓝 (0 : ℂ), Q.eval (c + t ^ e) ≠ 0 := by
    have hcont : ContinuousAt (fun t : ℂ ↦ Q.eval (c + t ^ e)) 0 :=
      (Q.continuous.comp (by fun_prop : Continuous fun t : ℂ ↦ c + t ^ e)).continuousAt
    have h0 : Q.eval (c + (0 : ℂ) ^ e) ≠ 0 := by
      rw [zero_pow (by omega), add_zero, hQ]
      exact one_ne_zero
    exact hcont.eventually_ne h0
  filter_upwards [nhdsWithin_le_nhds hQne, self_mem_nhdsWithin] with t hQt ht0
  have ht0' : t ≠ 0 := ht0
  have hdt : d t ≠ 0 := mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht0')) hQt
  simp only [Pi.div_apply, Function.update_of_ne ht0', hh]
  field_simp

/-- **Roots of small numbers are small.** If `P t` holds on a punctured neighbourhood of `0` and
`e ≥ 1`, then for `z ≠ 0` near `0` every `e`-th root `t` of `z` satisfies `P t`. -/
theorem combRS_puiseux_eventually_pow {e : ℕ} (he : 1 ≤ e) {P : ℂ → Prop}
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ t : ℂ, t ^ e = z → P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨δ, hδ, hδ'⟩ := h
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨(min δ 1) ^ e, pow_pos hm e, fun z hz hz0 t ht ↦ ?_⟩
  have hz0' : z ≠ 0 := hz0
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hz0' (by rw [← ht, zero_pow (by omega)])
  refine hδ' ?_ ht0
  rw [dist_zero_right] at hz ⊢
  have hlt : ‖t‖ ^ e < (min δ 1) ^ e := by
    rw [← norm_pow, ht]
    exact hz
  exact lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ e hm.le hlt) (min_le_left δ 1)

end

end Ising3D
