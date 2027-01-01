import Ising.PaperII.Cubic.AnalyticPressure.Polymer
import Ising.PaperII.Cubic.AnalyticPressure.Euler
import Ising.PaperII.Cubic.AnalyticPressure.ZeroFree
import Ising.PaperII.Cubic.AnalyticPressure.Analytic
import Ising.PaperII.Cubic.AnalyticPressure.Bound

/-!
# Stage AF: a uniform holomorphic neighbourhood and the explicit coefficient bound

Entry points, one per inventory entry, for Section 6 (tex 1083-1330) and Lemma 8.2
(tex 1737-1761) of `manuscript/cubic_ising_ams.tex`.

* `cubAF_I33_polymer_decomposition` (I33, tex 1090-1111): polymers and the polymer
  decomposition of `P_G`;
* `cubAF_I34_polymer_count` (I34, Lemma 6.2 `bulk:polymer-count`, tex 1113-1148);
* `cubAF_I35_zero_free` (I35, Lemma 6.3 `bulk:zero-free`, tex 1150-1241);
* `cubAF_I36_analytic` (I36, Theorem 6.4 `bulk:analytic`, tex 1243-1330);
* `cubAF_I47_coefficient_bound` (I47, Lemma 8.2 `bulk:coefficient-bound`, tex 1737-1761).

A finite graph is an edge set `E : Finset (Sym2 V)` (stage AA), with vertex set `Vs` where the
paper's `|V|` enters. The holomorphic logarithm `𝓛_G` is `cubAF_logP E`, a function on the
edge-activity space `ℂ^E`; `Φ₃^a` is `cubAF_Phi3a`, `f_L^a` is `cubAF_fa L`, the polydisc `𝒟` is
`cubAF_D`, and `φ₃` is stage AD's `cubAD_phi3`.
-/

set_option autoImplicit false

namespace Ising3D

open Finset Filter Topology

section Graph

variable {V : Type*} [DecidableEq V]

/-- **I33 — polymers and the polymer decomposition** (tex 1090-1111, eq.
`bulk:polymer-decomposition`). With the polymers of `G` (nonempty connected edge sets `γ ⊆ E`
with all degrees even, `cubAF_polymers`), their activities `w(γ) = ∏_{e ∈ γ} x_e` (`cubAF_w`) and
compatibility = disjoint vertex sets (`cubAF_Compat`):
`P_G = Σ_𝓕 ∏_{γ ∈ 𝓕} w(γ)`, the sum over the finite families of pairwise compatible polymers
(`cubAF_families`; the empty family contributes `1`). No simple-graph hypothesis is needed. -/
theorem cubAF_I33_polymer_decomposition (E : Finset (Sym2 V)) :
    cubAA_P E = ∑ F ∈ cubAF_families E, ∏ γ ∈ F, cubAF_w γ :=
  cubAF_polymer_decomposition E

/-- **I34 — Lemma 6.2 `bulk:polymer-count`** (tex 1113-1148). Let `G` be a finite simple graph
(loopless edge set `E`) of maximum degree at most `Δ`. For every vertex `v` and every `k`, at most
`Δ^k` polymers `γ` with `v ∈ V(γ)` have `|γ| = k` (the paper states `k ≥ 1`; for `k = 0` the count
is `0`), and every polymer satisfies `|V(γ)| ≤ |γ|`. The proof's Euler circuits are recorded as
well: every polymer has, from each of its vertices `v`, a closed walk `v, l₁, …, l_k = v` using
each edge of `γ` exactly once. -/
theorem cubAF_I34_polymer_count (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (Δ : ℕ)
    (hdeg : ∀ u : V, cubAA_deg E u ≤ Δ) :
    (∀ (v : V) (k : ℕ), ((cubAF_polymersAt E v).filter fun γ ↦ γ.card = k).card ≤ Δ ^ k) ∧
    (∀ γ ∈ cubAF_polymers E, (cubAA_verts γ).card ≤ γ.card) ∧
    ∀ γ ∈ cubAF_polymers E, ∀ v ∈ cubAA_verts γ, ∃ l : List V, l.length = γ.card ∧
      (cubAF_walkEdges v l).Nodup ∧ (cubAF_walkEdges v l).toFinset = γ ∧
      (v :: l).getLast (List.cons_ne_nil v l) = v := by
  refine ⟨fun v k ↦ cubAF_card_polymersAt_le E hE Δ hdeg v k,
    fun γ hγ ↦ cubAF_card_verts_le E hE hγ, fun γ hγ v hv ↦ ?_⟩
  classical
  have hγ' := (Finset.mem_filter.1 hγ).2
  obtain ⟨-, hsub, hconn, heven⟩ := hγ'
  exact cubAF_exists_euler_circuit γ (fun e he ↦ hE e (hsub he)) heven hconn hv

/-- The vertices of an edge set whose edges have their endpoints in `Vs` lie in `Vs`. -/
theorem cubAF_mn_verts_subset {Vs : Finset V} {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) : cubAA_verts E ⊆ Vs := by
  intro v hv
  obtain ⟨e, he, hve⟩ := cubAA_mem_verts.1 hv
  exact (hE e he).2 v hve

/-- A degree bound on the vertex set `Vs` is a degree bound everywhere, since no edge meets a
vertex outside `Vs`. -/
theorem cubAF_mn_deg_le {Vs : Finset V} {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hdeg : ∀ v ∈ Vs, cubAA_deg E v ≤ 6)
    (u : V) : cubAA_deg E u ≤ 6 := by
  by_cases hu : u ∈ Vs
  · exact hdeg u hu
  · have h0 : cubAA_deg E u = 0 := by
      by_contra h
      exact hu (cubAF_mn_verts_subset hE (cubAA_deg_pos_iff.1 (Nat.pos_of_ne_zero h)))
    omega

/-- **I35 — Lemma 6.3 `bulk:zero-free`** (tex 1150-1241). Let `G = (Vs, E)` be a finite simple
graph of maximum degree at most six.
* If `|x_e| ≤ 1/24` for every edge, then `P_G(x) ≠ 0` and, for every `v ∈ Vs`,
  `|P_G/P_{G-v} - 1| ≤ 1/2` and `|P_{G-v}/P_G| ≤ 2` (eq. `bulk:deletion-ratio`).
* The vertex recurrence `P_G = P_{G-v} + Σ_{γ ∋ v} w(γ) P_{G-V(γ)}` (eq.
  `bulk:polymer-vertex-recurrence`).
* On the open edge-activity polydisc `|x_e| < 1/24`, `𝓛_G = cubAF_logP E` is a holomorphic
  (analytic) logarithm of `P_G` with `𝓛_G(0) = 0` and `|𝓛_G| ≤ |V| log 2` (eq.
  `bulk:log-bound`), and it is unique: every continuous logarithm of `P_G` on the polydisc
  vanishing at `0` equals `𝓛_G` there (uniqueness holds even among continuous functions). -/
theorem cubAF_I35_zero_free (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hdeg : ∀ v ∈ Vs, cubAA_deg E v ≤ 6) :
    (∀ x : Sym2 V → ℂ, (∀ e ∈ E, ‖x e‖ ≤ 1 / 24) →
      MvPolynomial.aeval x (cubAA_P E) ≠ 0 ∧ ∀ v ∈ Vs,
        ‖MvPolynomial.aeval x (cubAA_P E) /
            MvPolynomial.aeval x (cubAA_P (cubAF_del E {v})) - 1‖ ≤ 1 / 2 ∧
          ‖MvPolynomial.aeval x (cubAA_P (cubAF_del E {v})) /
            MvPolynomial.aeval x (cubAA_P E)‖ ≤ 2) ∧
    (∀ v ∈ Vs, cubAA_P E = cubAA_P (cubAF_del E {v}) +
      ∑ γ ∈ cubAF_polymersAt E v, cubAF_w γ * cubAA_P (cubAF_del E (cubAA_verts γ))) ∧
    AnalyticOnNhd ℂ (cubAF_logP E) (cubAF_polydisc E (1 / 24)) ∧ cubAF_logP E 0 = 0 ∧
    (∀ x ∈ cubAF_polydisc E (1 / 24), Complex.exp (cubAF_logP E x) = cubAF_evalP E x ∧
      ‖cubAF_logP E x‖ ≤ Vs.card * Real.log 2) ∧
    ∀ M : (E → ℂ) → ℂ, ContinuousOn M (cubAF_polydisc E (1 / 24)) → M 0 = 0 →
      (∀ x ∈ cubAF_polydisc E (1 / 24), Complex.exp (M x) = cubAF_evalP E x) →
      Set.EqOn M (cubAF_logP E) (cubAF_polydisc E (1 / 24)) := by
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hE e he).1
  have hdeg' := cubAF_mn_deg_le hE hdeg
  refine ⟨fun x hx ↦ ?_, fun v _ ↦ cubAF_vertex_recurrence E v,
    cubAF_logP_analyticOnNhd E hE' hdeg', cubAF_logP_zero E, fun x hx ↦ ?_,
    fun M hM hM0 hMexp ↦ cubAF_logP_unique E hE' hdeg' hM hM0 hMexp⟩
  · obtain ⟨hne, hratio⟩ := cubAF_zeroFree E hE' hdeg' x hx
    exact ⟨hne, fun v _ ↦ hratio v⟩
  · have hx' : ∀ e, ‖x e‖ ≤ 1 / 24 := fun e ↦ (hx e).le
    refine ⟨cubAF_exp_logP E hE' hdeg' hx', (cubAF_norm_logP_le E hE' hdeg' hx').trans ?_⟩
    have hc : ((cubAA_verts E).card : ℝ) ≤ Vs.card := by
      exact_mod_cast Finset.card_le_card (cubAF_mn_verts_subset hE)
    exact mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by norm_num))

end Graph

/-- **I36 — Theorem 6.4 `bulk:analytic`** (tex 1243-1330), identification of the formal and real
pressures. On `𝒟 = {t ∈ ℂ³ : max_i |t_i| < 1/24}`:
* the series `Φ₃(t) = Σ_α [t^α]Φ₃ t^α` converges absolutely (summable norms at every point) and
  locally uniformly (the partial sums over finite sets of exponents, and those of the absolute
  series, converge locally uniformly), and its sum `Φ₃^a` is holomorphic (analytic);
* `f_L^a = L⁻³ 𝓛_{C_L}(t)` converges to `Φ₃^a` locally uniformly on `𝒟` (eq. of tex 1252-1254);
* `Φ₃^a(t) = φ₃(t)` for `t ∈ [0, 1/24)³` (eq. `bulk:analytic-real-identification`);
* `|[z^k] F₃(z)| ≤ (log 2) 24^k` for every `k ≥ 0` (eq. `bulk:pressure-coefficient-bound`). -/
theorem cubAF_I36_analytic :
    (∀ t ∈ cubAF_D, Summable fun α : Fin 3 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖) ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset (Fin 3 →₀ ℕ)) (t : Fin 3 → ℂ) ↦
        ∑ α ∈ s, ((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i)
      cubAF_Phi3a atTop cubAF_D ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset (Fin 3 →₀ ℕ)) (t : Fin 3 → ℂ) ↦
        ∑ α ∈ s, ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖)
      (fun t ↦ ∑' α : Fin 3 →₀ ℕ,
        ‖((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i‖) atTop cubAF_D ∧
    AnalyticOnNhd ℂ cubAF_Phi3a cubAF_D ∧
    TendstoLocallyUniformlyOn cubAF_fa cubAF_Phi3a atTop cubAF_D ∧
    (∀ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i ∧ t i < 1 / 24) →
      cubAF_Phi3a (fun i ↦ (t i : ℂ)) = (cubAD_phi3 t : ℂ)) ∧
    ∀ k : ℕ, |((PowerSeries.coeff k cubAB_F3 : ℚ) : ℝ)| ≤ Real.log 2 * 24 ^ k :=
  ⟨fun _ ht ↦ cubAF_summable_Phi3a ht, cubAF_tendstoLocallyUniformlyOn_partialSums,
    cubAF_tendstoLocallyUniformlyOn_partialSums_norm, cubAF_analyticOnNhd_Phi3a,
    cubAF_tendstoLocallyUniformlyOn_fa, cubAF_Phi3a_eq_phi3, cubAF_abs_coeff_F3_le⟩

/-- **I47 — Lemma 8.2 `bulk:coefficient-bound`** (tex 1737-1761, eq.
`bulk:energy-coefficient-bound`): for every `n ≥ 0`,
`|h_n| ≤ (n + 1) (log 2) 24^{n+1} < 2^{6n+5}`. -/
theorem cubAF_I47_coefficient_bound (n : ℕ) :
    |((cubAB_h n : ℚ) : ℝ)| ≤ ((n : ℝ) + 1) * Real.log 2 * 24 ^ (n + 1) ∧
      ((n : ℝ) + 1) * Real.log 2 * 24 ^ (n + 1) < 2 ^ (6 * n + 5) :=
  ⟨cubAF_abs_h_le n, cubAF_bd_lt n⟩

end Ising3D
