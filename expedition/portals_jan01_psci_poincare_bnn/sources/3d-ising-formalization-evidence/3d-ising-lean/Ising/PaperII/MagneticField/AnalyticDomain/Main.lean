import Ising.PaperII.MagneticField.AnalyticDomain.Physical
import Ising.PaperII.Cubic.AnalyticPressure.Main

/-!
# Stage ExAK: the analytic domain of `Φ(v, q)`

Entry points for Theorem `field:local-auto`, clauses (c) and (d) (tex l.791-793), and for the
zero-free argument of appendix `field:app-locality` (tex l.4007-4012) of
`cubic_ising_onsager.tex`.

* `exAK_zero_free` (J118, tex l.4007-4012): the polymer zero-free bound in a field on a finite
  graph of maximum degree six;
* `exAK_zero_free_torus` (J118, tex l.4012): the holomorphic logarithm of `P_L`, the bound
  `|log P_L| ≤ N log(23/14)` and Cauchy's estimates on the torus;
* `exAK_local_uniform` (J66 (c), tex l.791-793): the limit `Φ = lim N⁻¹ log P_L` is locally
  uniform on `|v| < 1/512`, `|q| < 2`;
* `exAK_h_bound` (J66 (d), tex l.793 and l.4012): `|h_{m-1,k}| ≤ m 512^m log(23/14) < 2^{10m}`;
* `exAK_physical`, `exAK_physical_ferro` (J118, tex l.4012, last sentence): for real physical
  parameters the normalised logarithm is the one of eq. `field:normalization`, and
  `Φ(tanh K, tanh² h) = ψ₃(K, h) - log 2 - 3 log cosh K - log cosh h`.

Objects: a finite graph is an edge set `E : Finset (Sym2 V)` with vertex set `Vs`;
`P_G(v, q) = exAK_gP E` (variable `0 = v`, `1 = q`), `P_L = exAI_P L = exAK_gP (infraEdges L)`;
the holomorphic logarithm normalised at `v = 0` is `exAK_glog E`, on the torus `exAK_logPa L`;
the polydisc is `exAK_D`; `Φ` at a complex point is `exAK_Phia`; `[v^m q^k] Φ` is
`MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi`.
-/

set_option autoImplicit false

namespace Ising3D

open Finset Filter Topology

section Graph

variable {V : Type*} [DecidableEq V]

/-- The modulus of the weight of an edge set with `m` edges is at most `(2|v|)^m` for `|q| ≤ 2`
(tex l.4007): `|v|^m |q|^{|∂γ|/2} ≤ |v|^m 2^m`, since `|∂γ| ≤ 2m`. -/
theorem exAK_mn_norm_w_le (γ : Finset (Sym2 V)) (v q : ℂ) (hq : ‖q‖ ≤ 2) :
    ‖MvPolynomial.aeval ![v, q] (exAK_w γ)‖ ≤ (2 * ‖v‖) ^ γ.card := by
  have hb : (cubAA_bdry γ).card / 2 ≤ γ.card := by
    have := exAI_card_bdry_le γ
    omega
  rw [exAK_pm_aeval_w, norm_mul, norm_pow, norm_pow]
  calc ‖v‖ ^ γ.card * ‖q‖ ^ ((cubAA_bdry γ).card / 2) ≤ ‖v‖ ^ γ.card * 2 ^ γ.card :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hq _).trans
          (pow_le_pow_right₀ (by norm_num) hb)) (by positivity)
    _ = (2 * ‖v‖) ^ γ.card := by rw [mul_pow, mul_comm]

/-- **J118 — the polymer zero-free bound in a field** (tex l.4007-4012, appendix
`field:app-locality`). Let `G = (Vs, E)` be a finite loop-free graph of maximum degree at most
six, `P_G(v, q) = Σ_{A ⊆ E} v^{|A|} q^{|∂A|/2}` (`exAK_gP E`), with polymers the nonempty
connected edge sets (no even-incidence condition; `exAK_polymers`), of weight
`w(γ) = v^{|γ|} q^{|∂γ|/2}` (`exAK_w`).
1. For `|q| ≤ 2` the weight of an edge set with `m` edges has modulus at most `(2|v|)^m`.
2. At most `36^m` polymers with `m` edges contain a prescribed vertex; a polymer with `m` edges
   has at most `m + 1` vertices, and from each of its vertices a walk of length `2m` whose edge
   set is the polymer ("double the edges and use an Euler walk").
3. `P_G = P_{G-u} + Σ_{γ ∋ u} w(γ) P_{G-V(γ)}` (splitting according to whether `u` belongs to a
   polymer).
4. For `|v| < 1/432`, `|q| ≤ 2`: `Σ_{m ≥ 1} (144|v|)^m = 144|v|/(1 - 144|v|) < 1/2`,
   `P_G(v, q) ≠ 0`, every forward deletion ratio `P_G/P_{G-u}` is within this sum of `1`, and
   every inverse deletion ratio has modulus at most two.
5. For `|v| ≤ 1/512`, `|q| ≤ 2` the deletion ratios are within `9/23` of `1`.
6. The sum `exAK_glog E` of the logarithms of the deletion ratios vanishes at `v = 0`, is an
   analytic logarithm of `P_G` at every point with `|v| < 1/432`, `|q| ≤ 2`, and satisfies
   `|log P_G| ≤ |V| log(23/14)` for `|v| ≤ 1/512`, `|q| ≤ 2`. -/
theorem exAK_zero_free (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hdeg : ∀ v ∈ Vs, cubAA_deg E v ≤ 6) :
    (∀ (γ : Finset (Sym2 V)) (v q : ℂ), ‖q‖ ≤ 2 →
      ‖MvPolynomial.aeval ![v, q] (exAK_w γ)‖ ≤ (2 * ‖v‖) ^ γ.card) ∧
    (∀ (u : V) (m : ℕ), ((exAK_polymersAt E u).filter fun γ ↦ γ.card = m).card ≤ 36 ^ m) ∧
    (∀ γ ∈ exAK_polymers E, (cubAA_verts γ).card ≤ γ.card + 1 ∧
      ∀ u ∈ cubAA_verts γ, ∃ l : List V, l.length = 2 * γ.card ∧
        (cubAF_walkEdges u l).toFinset = γ) ∧
    (∀ u : V, exAK_gP E = exAK_gP (cubAF_del E {u}) +
      ∑ γ ∈ exAK_polymersAt E u, exAK_w γ * exAK_gP (cubAF_del E (cubAA_verts γ))) ∧
    (∀ v q : ℂ, ‖v‖ < 1 / 432 → ‖q‖ ≤ 2 →
      HasSum (fun m : ℕ ↦ (144 * ‖v‖) ^ (m + 1)) (144 * ‖v‖ / (1 - 144 * ‖v‖)) ∧
      144 * ‖v‖ / (1 - 144 * ‖v‖) < 1 / 2 ∧
      MvPolynomial.aeval ![v, q] (exAK_gP E) ≠ 0 ∧
      ∀ u : V,
        ‖MvPolynomial.aeval ![v, q] (exAK_gP E) /
            MvPolynomial.aeval ![v, q] (exAK_gP (cubAF_del E {u})) - 1‖ ≤
          144 * ‖v‖ / (1 - 144 * ‖v‖) ∧
        ‖MvPolynomial.aeval ![v, q] (exAK_gP (cubAF_del E {u})) /
            MvPolynomial.aeval ![v, q] (exAK_gP E)‖ ≤ 2) ∧
    (∀ v q : ℂ, ‖v‖ ≤ 1 / 512 → ‖q‖ ≤ 2 → ∀ u : V,
      ‖MvPolynomial.aeval ![v, q] (exAK_gP E) /
        MvPolynomial.aeval ![v, q] (exAK_gP (cubAF_del E {u})) - 1‖ ≤ 9 / 23) ∧
    (∀ q : ℂ, exAK_glog E (0, q) = 0) ∧
    (∀ p : ℂ × ℂ, ‖p.1‖ < 1 / 432 → ‖p.2‖ ≤ 2 → AnalyticAt ℂ (exAK_glog E) p ∧
      Complex.exp (exAK_glog E p) = MvPolynomial.aeval ![p.1, p.2] (exAK_gP E)) ∧
    ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 / 512 → ‖p.2‖ ≤ 2 →
      ‖exAK_glog E p‖ ≤ Vs.card * Real.log (23 / 14) := by
  have hE2 : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hE e he).1
  have hdeg2 := cubAF_mn_deg_le hE hdeg
  refine ⟨fun γ v q hq ↦ exAK_mn_norm_w_le γ v q hq, fun u m ↦ ?_, fun γ hγ ↦ ?_,
    fun u ↦ exAK_vertex_recurrence E hE2 u, fun v q hv hq ↦ ?_, fun v q hv hq u ↦ ?_,
    fun q ↦ exAK_glog_zero_left E q, fun p hv hq ↦ ?_, fun p hv hq ↦ ?_⟩
  · have h := exAK_ct_card_polymersAt_le E 6 hdeg2 u m
    norm_num at h
    exact h
  · obtain ⟨hne, -, hconn⟩ := exAK_pm_mem_polymers.1 hγ
    exact ⟨exAK_ct_card_verts_le γ hne hconn,
      fun u hu ↦ exAK_ct_exists_cover_walk γ hconn hu⟩
  · have hZ := exAK_zeroFree E hE2 hdeg2 hv.le hq
    exact ⟨exAK_zf_hasSum_err (norm_nonneg v) (hv.trans (by norm_num)),
      exAK_zf_err_lt_half hv, hZ.1, hZ.2⟩
  · exact (((exAK_zeroFree E hE2 hdeg2 (hv.trans (by norm_num)) hq).2 u).1).trans
      (exAK_zf_err_le hv)
  · exact ⟨exAK_glog_analyticAt E hE2 hdeg2 hv.le hq, exAK_exp_glog E hE2 hdeg2 hv.le hq⟩
  · refine (exAK_norm_glog_le E hE2 hdeg2 hv hq).trans ?_
    have hc : ((cubAA_verts E).card : ℝ) ≤ Vs.card := by
      exact_mod_cast Finset.card_le_card (cubAF_mn_verts_subset hE)
    exact mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by norm_num))

end Graph

/-- **J118 — the holomorphic logarithm of `P_L`** (tex l.4012). For the torus `T_L`, `L ≥ 2`,
with `N = L³` sites and `P_L = exAI_P L` (eq. `field:source-poly`):
1. `P_L` is the field polynomial of the torus graph, a loop-free graph of maximum degree six;
2. `P_L(v, q) ≠ 0` for `|v| < 1/432`, `|q| ≤ 2`;
3. `exAK_logPa L`, the sum of the logarithms of the deletion ratios, vanishes at `v = 0`, is an
   analytic logarithm of `P_L` at every point with `|v| < 1/432`, `|q| ≤ 2`, is analytic on the
   polydisc `exAK_D`, and is the unique continuous logarithm of `P_L` on `exAK_D` that vanishes
   at the origin;
4. `|log P_L| ≤ N log(23/14)` for `|v| ≤ 1/512`, `|q| ≤ 2`;
5. on `exAK_D` it is the sum of the formal logarithm `exAI_logP L`, and Cauchy's estimates hold:
   `|[v^m q^k] log P_L| (1/512)^m 2^k ≤ N log(23/14)`. -/
theorem exAK_zero_free_torus (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    exAI_P L = exAK_gP (infraEdges L) ∧
    (∀ e ∈ infraEdges L, ¬ e.IsDiag) ∧ (∀ w : InfraSite L, cubAA_deg (infraEdges L) w ≤ 6) ∧
    (∀ v q : ℂ, ‖v‖ < 1 / 432 → ‖q‖ ≤ 2 → MvPolynomial.aeval ![v, q] (exAI_P L) ≠ 0) ∧
    (∀ q : ℂ, exAK_logPa L (0, q) = 0) ∧
    (∀ p : ℂ × ℂ, ‖p.1‖ < 1 / 432 → ‖p.2‖ ≤ 2 → AnalyticAt ℂ (exAK_logPa L) p ∧
      Complex.exp (exAK_logPa L p) = MvPolynomial.aeval ![p.1, p.2] (exAI_P L)) ∧
    AnalyticOnNhd ℂ (exAK_logPa L) exAK_D ∧
    (∀ M : ℂ × ℂ → ℂ, ContinuousOn M exAK_D → M (0, 0) = 0 →
      (∀ p ∈ exAK_D, Complex.exp (M p) = MvPolynomial.aeval ![p.1, p.2] (exAI_P L)) →
      Set.EqOn M (exAK_logPa L) exAK_D) ∧
    (∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 / 512 → ‖p.2‖ ≤ 2 →
      ‖exAK_logPa L p‖ ≤ (L : ℝ) ^ 3 * Real.log (23 / 14)) ∧
    (∀ p ∈ exAK_D, HasSum (fun e : ℕ × ℕ ↦
      ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
        (exAI_logP L) : ℚ) : ℂ) * p.1 ^ e.1 * p.2 ^ e.2) (exAK_logPa L p)) ∧
    ∀ m k : ℕ,
      |((MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k)
        (exAI_logP L) : ℚ) : ℝ)| * ((1 / 512) ^ m * 2 ^ k) ≤
          (L : ℝ) ^ 3 * Real.log (23 / 14) :=
  ⟨exAK_tr_P_eq L, bulkModTwo_edges_not_isDiag L hL, exAK_tr_deg_le L,
    fun _ _ hv hq ↦ exAK_tr_P_ne_zero hL hv.le hq, fun q ↦ exAK_logPa_zero_left L q,
    fun _ hv hq ↦ ⟨exAK_logPa_analyticAt hL hv.le hq, exAK_exp_logPa hL hv.le hq⟩,
    fun _ hp ↦ exAK_logPa_analyticAt hL (hp.1.le.trans (by norm_num)) hp.2.le,
    fun _ hM hM0 hMexp ↦ exAK_logPa_unique hL hM hM0 hMexp,
    fun _ hv hq ↦ exAK_norm_logPa_le hL hv hq, fun _ hp ↦ exAK_tr_hasSum_logPa hL hp,
    fun m k ↦ exAK_tr_coeff_logP_le hL m k⟩

/-- **J66 (c) — Theorem `field:local-auto`, the analytic domain** (tex l.791-793; proof
l.4012). On the polydisc `exAK_D = {|v| < 1/512, |q| < 2}`:
1. the series `Φ(v, q) = Σ_{m,k} [v^m q^k]Φ · v^m q^k` converges absolutely, with sum
   `exAK_Phia`;
2. the limit of eq. `field:local-phi`, `Φ(v, q) = lim_L N⁻¹ log P_L(v, q)`, is locally uniform
   (the tori are indexed by `L = n + 3`; `log P_L = exAK_logPa L` is the holomorphic logarithm
   normalised at `v = 0`, see `exAK_zero_free_torus`);
3. the sum `Φ` is continuous there;
4. Cauchy's estimates: `|[v^m q^k] Φ| ≤ log(23/14) 512^m / 2^k`. -/
theorem exAK_local_uniform :
    (∀ p ∈ exAK_D, Summable fun e : ℕ × ℕ ↦
      ‖((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
        exAI_Phi : ℚ) : ℂ) * p.1 ^ e.1 * p.2 ^ e.2‖) ∧
    (∀ p ∈ exAK_D, HasSum (fun e : ℕ × ℕ ↦
      ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
        exAI_Phi : ℚ) : ℂ) * p.1 ^ e.1 * p.2 ^ e.2) (exAK_Phia p)) ∧
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (p : ℂ × ℂ) ↦ exAK_logPa (n + 3) p / ((n + 3 : ℕ) : ℂ) ^ 3)
      exAK_Phia atTop exAK_D ∧
    ContinuousOn exAK_Phia exAK_D ∧
    ∀ m k : ℕ,
      |((MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi : ℚ) : ℝ)| ≤
        Real.log (23 / 14) * 512 ^ m / 2 ^ k := by
  refine ⟨fun p hp ↦ exAK_summable_Phia hp, fun p hp ↦ exAK_hasSum_Phia hp,
    exAK_tendstoLocallyUniformlyOn, exAK_continuousOn_Phia, fun m k ↦ ?_⟩
  have hc := exAK_coeff_Phi_le m k
  have h1 : ((1 : ℝ) / 512) ^ m * 512 ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  rw [le_div_iff₀ (by positivity)]
  set a : ℝ := |((MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k)
    exAI_Phi : ℚ) : ℝ)| with ha
  have h2 : a * 2 ^ k = a * ((1 / 512) ^ m * 2 ^ k) * 512 ^ m := by
    rw [show a * ((1 / 512 : ℝ) ^ m * 2 ^ k) * 512 ^ m =
      a * 2 ^ k * ((1 / 512) ^ m * 512 ^ m) by ring, h1, mul_one]
  rw [h2]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- **J66 (d) — Theorem `field:local-auto`, the size of the thermal array** (tex l.793; proof
l.4012). For every `m ≥ 1` and every `k`, the integer `h_{m-1,k} = exAI_h (m - 1) k` satisfies
`|h_{m-1,k}| ≤ m 512^m log(23/14) < 2^{10m}`; in particular `|h_{m-1,k}| < 2^{10m}`, as real
numbers and as integers. -/
theorem exAK_h_bound (m k : ℕ) (hm : 1 ≤ m) :
    |((exAI_h (m - 1) k : ℤ) : ℝ)| ≤ (m : ℝ) * 512 ^ m * Real.log (23 / 14) ∧
      (m : ℝ) * 512 ^ m * Real.log (23 / 14) < 2 ^ (10 * m) ∧
      |((exAI_h (m - 1) k : ℤ) : ℝ)| < 2 ^ (10 * m) ∧
      |exAI_h (m - 1) k| < 2 ^ (10 * m) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have h1 := exAK_abs_h_le i k
  have h2 := exAK_h_bd_lt i
  have h3 : |((exAI_h i k : ℤ) : ℝ)| < 2 ^ (10 * (i + 1)) := lt_of_le_of_lt h1 h2
  rw [Nat.add_sub_cancel]
  push_cast
  refine ⟨h1, h2, h3, ?_⟩
  exact_mod_cast h3

/-- **J118 — real physical parameters** (tex l.4012, last sentence). Let `K`, `h` be real with
`|tanh K| < 1/512`, `v = tanh K`, `q = tanh² h`. Then `(v, q) ∈ exAK_D`, and
1. for every torus `L ≥ 3`, `P_L(v, q) > 0`, the holomorphic logarithm normalised at `v = 0` is
   the real logarithm `log P_L(v, q)`, and it is the one of eq. `field:normalization`:
   `log P_L(v, q) = log Z_{T_L}(K, h) - N (log 2 + 3 log cosh K + log cosh h)`, `N = L³`;
2. `Φ(tanh K, tanh² h) = ψ₃(K, h) - log 2 - 3 log cosh K - log cosh h`, with
   `ψ₃(K, h) = pressure (fun _ ↦ K) h` the library pressure (the torus pressure limit is
   `exAH_torus_field_pressure` of stage ExAH);
3. equivalently `ψ₃(K, h) = log 2 + 3 log cosh K + log cosh h + Re Φ(tanh K, tanh² h)`.
The hypothesis is on `|tanh K|`: the series `Φ` is only known to converge on `exAK_D`. -/
theorem exAK_physical (K h : ℝ) (hK : |Real.tanh K| < 1 / 512) :
    ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ)) ∈ exAK_D ∧
    (∀ (L : ℕ) [NeZero L], 3 ≤ L →
      0 < MvPolynomial.aeval ![Real.tanh K, Real.tanh h ^ 2] (exAI_P L) ∧
      exAK_logPa L ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ)) =
        ((Real.log (MvPolynomial.aeval ![Real.tanh K, Real.tanh h ^ 2] (exAI_P L)) : ℝ) : ℂ) ∧
      exAK_logPa L ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ)) =
        ((Real.log (quickSb_Z (Finset.univ : Finset (InfraSite L)) (infraEdges L) id
            (fun _ ↦ K) (fun _ ↦ h)) -
          (L : ℝ) ^ 3 * (Real.log 2 + 3 * Real.log (Real.cosh K) + Real.log (Real.cosh h)) :
            ℝ) : ℂ)) ∧
    exAK_Phia ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ)) =
      ((pressure (fun _ ↦ K) h - Real.log 2 - 3 * Real.log (Real.cosh K) -
        Real.log (Real.cosh h) : ℝ) : ℂ) ∧
    pressure (fun _ ↦ K) h = Real.log 2 + 3 * Real.log (Real.cosh K) +
      Real.log (Real.cosh h) +
        (exAK_Phia ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ))).re := by
  have hq := exAK_ph_abs_tanh_sq_lt h
  refine ⟨exAK_ph_mem_D hK hq, fun L _ hL ↦ ?_, exAK_Phia_eq_pressure K h hK, ?_⟩
  · obtain ⟨hpos, hlog⟩ := exAK_ph_logPa_ofReal (L := L) (by omega) hK hq
    exact ⟨hpos, hlog, exAK_physical_finite hL K h hK⟩
  · rw [exAK_Phia_eq_pressure K h hK, Complex.ofReal_re]
    ring

/-- **J118 — real physical parameters, ferromagnetic form** (tex l.4012). For `K ≥ 0` with
`tanh K < 1/512` and every real `h`,
`Φ(tanh K, tanh² h) = ψ₃(K, h) - log 2 - 3 log cosh K - log cosh h`. -/
theorem exAK_physical_ferro (K h : ℝ) (hK0 : 0 ≤ K) (hK : Real.tanh K < 1 / 512) :
    exAK_Phia ((Real.tanh K : ℂ), ((Real.tanh h ^ 2 : ℝ) : ℂ)) =
      ((pressure (fun _ ↦ K) h - Real.log 2 - 3 * Real.log (Real.cosh K) -
        Real.log (Real.cosh h) : ℝ) : ℂ) := by
  have h0 : 0 ≤ Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hK0) (Real.cosh_pos K).le
  exact exAK_Phia_eq_pressure K h (by rwa [abs_of_nonneg h0])

end Ising3D
