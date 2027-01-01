import Ising.PaperI.Arithmetic.Algebraization.Arithmetic
import Ising.PaperI.ComplexAnalysis.Coverings.Main

/-!
# `prop:arith`: the Green-function step on the covering surface

`manuscript/ising_obstructions_combined.tex`, proof of Proposition `prop:arith`, l.2529-2541:

> Select a regular radius `R > 1` such that `υ` has no pole above the boundary circle. Because
> `υ` has only finitely many poles over `|z| ≤ R`, we may choose for each projection `b'` an
> exponent clearing every pole above `b'` with ramification taken into account. The resulting
> polynomial `Q_R(z) = z^b ∏_{b' ≠ 0} (1 - z/b')^{m_{b'}}` satisfies
> `Q_R(π) υ ∈ 𝒪(closure S_R)` and `Q_R(z) = z^b (1 + O(z))`. Define
> `h_n = Q_R(π)^m Q_n(π, υ) = Σ q_{ij} πⁱ Q_R(π)^{m-j} (Q_R(π) υ)ʲ`,
> `B_R = max{1, sup |Q_R(π)|, sup |Q_R(π) υ|}`. Then `h_n` is holomorphic on a neighbourhood of
> `closure S_R`, has leading term `a z^{t+mb}` at `p`, and obeys
> `sup |h_n| ≤ M ht(Q_n) Rⁿ B_R^m`. Combining Lemma `lem:green` with (eq:aux-lower) gives
> `|a| ≤ M ht(Q_n) Rⁿ B_R^m e^{-(t+mb) r_R}`.

Main statement (proved): `combQX_surface_schwarz`, the statement of this passage for the data
`(S, π, υ, p)` of Lemma `lem:cover`: the sum `F` of the germ satisfies
`combQX_SurfaceSchwarz F` (`CombQXArith.lean`). No regularity of the radius and no condition
on the poles above the boundary circle is needed: the poles over the compact set
`π⁻¹(|z| ≤ R + 1)` are cleared and `combRS_lem_green` is applied on an open neighbourhood
`U' ⊆ S_{R+1}` of `closure S_R`.

## Proof

Take `R₀, c, C` from `combRS_lem_green hπ` and use `max R₀ 1` as the new `R₀`. Fix `R`.
1. *Local pole clearing* (`combQX_as_local`). In the chart `e` at `q`, `(z - e q)ⁿ υ(e⁻¹ z)` is
   analytic at `e q` (definition of `MeromorphicAt`) and `π(e⁻¹ z) - π q = (z - e q) ψ(z)` with
   `ψ = dslope (π ∘ e⁻¹) (e q)` analytic; so `(π - π q)ⁿ υ` equals, on a whole open
   neighbourhood `N_q` of `q`, a function holomorphic at `q`, and `υ` is holomorphic on
   `N_q \ {q}` (`MeromorphicAt.eventually_analyticAt`).
2. *The polynomial* (`combQX_as_poly`). For finitely many `q_k`: `b = Σ_{π q_k = 0} n_k`,
   `Q = ∏_{π q_k ≠ 0} (1 - X / π q_k)^{n_k}`, `Q(0) = 1`, and `(z - π q_k)^{n_k}` divides
   `P(z) = zᵇ Q(z)` for every `k`.
3. *Global pole clearing* (`combQX_as_glob`). `K = π⁻¹(|z| ≤ R + 1)` is compact (properness) and
   covered by finitely many `N_{q_k}`. Put `w x = limUnder (𝓝[≠] x) (P(π) υ)` (`𝓝[≠] x` is
   nontrivial, `combQX_as_neBot`). On `N_{q_k}`, `P(π) υ` equals a function `G_k` holomorphic on
   `N_{q_k}`, hence `w = G_k` there; so `w` is holomorphic on the open `U = ⋃ N_{q_k} ⊇ K`, and
   `w = P(π) υ` wherever `υ` is continuous (in particular near `p`, where `υ = F ∘ π`).
4. *Bounds.* `w` and `P ∘ π` are continuous on the compact `K`; `V` is the maximum of `1` and
   bounds of both.
5. *The auxiliary function.* `h = Σ_{i ≤ N} Σ_{j ≤ m} q_{ij} πⁱ P(π)^{m-j} wʲ` is holomorphic on
   `U' = U ∩ S_{R+1} ⊇ closure S_R`, with `‖h‖ ≤ (Σ ‖q_{ij}‖) (R + 1)^N V^m` there; near `p`,
   `w = P(π) F(π)`, hence `h = P(π)^m Σ q_{ij} πⁱ F(π)ʲ = π^τ g(π)`.
6. *Green.* `combRS_lem_green` at radius `R` gives `r ≥ c log R - C` and
   `‖g 0‖ ≤ M e^{-τ r} ≤ M e^{-τ (c log R - C)}` with `M = (Σ ‖q_{ij}‖) (R + 1)^N V^m ≥ 0`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff Polynomial

namespace Ising3D

noncomputable section

/-- **The pole-clearing polynomial.** For finitely many points `c k` (`k ∈ t`) with
multiplicities `n k` there are `b` and `Q` with `Q(0) = 1` such that `zᵇ Q(z)` is divisible by
`(z - c k)^{n k}` for every `k ∈ t`: `b = Σ_{c k = 0} n k` and
`Q = ∏_{c k ≠ 0} (1 - z / c k)^{n k}`. -/
theorem combQX_as_poly {ι : Type} (t : Finset ι) (c : ι → ℂ) (n : ι → ℕ) :
    ∃ (b : ℕ) (Q : ℂ[X]), Q.eval 0 = 1 ∧
      ∀ k ∈ t, ∃ R : ℂ[X], ∀ z : ℂ, z ^ b * Q.eval z = (z - c k) ^ n k * R.eval z := by
  classical
  refine ⟨∑ k ∈ t.filter (fun k ↦ c k = 0), n k,
    ∏ k ∈ t.filter (fun k ↦ c k ≠ 0), (1 - Polynomial.C (c k)⁻¹ * Polynomial.X) ^ n k,
    by simp [Polynomial.eval_prod], fun k hk ↦ ?_⟩
  have hdvd : (Polynomial.X - Polynomial.C (c k)) ^ n k ∣
      Polynomial.X ^ (∑ k ∈ t.filter (fun k ↦ c k = 0), n k) *
        ∏ k ∈ t.filter (fun k ↦ c k ≠ 0), (1 - Polynomial.C (c k)⁻¹ * Polynomial.X) ^ n k := by
    by_cases hck : c k = 0
    · rw [hck, map_zero, sub_zero]
      refine Dvd.dvd.mul_right (pow_dvd_pow _ ?_) _
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.2 ⟨hk, hck⟩)
    · refine Dvd.dvd.mul_left (dvd_trans (pow_dvd_pow_of_dvd ?_ _)
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hk, hck⟩))) _
      refine ⟨-Polynomial.C (c k)⁻¹, ?_⟩
      have h1 : Polynomial.C (c k)⁻¹ * Polynomial.C (c k) = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hck, Polynomial.C_1]
      linear_combination -h1
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨R, fun z ↦ ?_⟩
  have h := congrArg (Polynomial.eval z) hR
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C] at h
  exact h

section Helpers

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Points of a curve are not isolated: the punctured neighbourhood filter of every point of `S`
is nontrivial, because every neighbourhood is infinite. -/
theorem combQX_as_neBot (x : S) : (𝓝[≠] x).NeBot := by
  rw [Filter.neBot_iff, Ne, ← isOpen_singleton_iff_punctured_nhds]
  intro h
  exact combRS_surfMax_infinite_of_mem_nhds (h.mem_nhds rfl) (Set.finite_singleton x)

/-- A pointwise finite sum of functions holomorphic at `x` is holomorphic at `x`. -/
theorem combQX_as_mdiff_sum {ι : Type} (t : Finset ι) {f : ι → S → ℂ} {x : S}
    (hf : ∀ i ∈ t, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f i) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ ∑ i ∈ t, f i y) x := by
  have h := MDifferentiableAt.sum hf
  convert h using 1
  ext y
  simp [Finset.sum_apply]

variable [IsManifold 𝓘(ℂ) ω S]

/-- A function on `ℂ` differentiable at the chart image of `x`, composed with the preferred
chart at `q`, is holomorphic at `x` (for `x` in the chart source). -/
theorem combQX_as_mdiff_chart {G : ℂ → ℂ} {q x : S} (hx : x ∈ (chartAt ℂ q).source)
    (hG : DifferentiableAt ℂ G (chartAt ℂ q x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ chartAt ℂ q) x :=
  hG.mdifferentiableAt.comp x (mdifferentiableAt_atlas (chart_mem_atlas ℂ q) hx)

/-- **Local pole clearing.** Let `π` be holomorphic and `υ` meromorphic at `q`. There are an open
neighbourhood `N` of `q`, an exponent `n` and a function `H` holomorphic at `q` such that `υ` is
holomorphic at every point of `N` other than `q` and `(π - π q)ⁿ υ = H` on `N`. In the chart
`e` at `q`: `(z - e q)ⁿ υ(e⁻¹ z)` is analytic at `e q`, and `π(e⁻¹ z) - π q = (z - e q) ψ(z)`
with `ψ = dslope (π ∘ e⁻¹) (e q)` analytic. -/
theorem combQX_as_local {π υ : S → ℂ} (hπ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) π) {q : S}
    (hmer : combRS_MMeromorphicAt υ q) :
    ∃ (N : Set S) (n : ℕ) (H : S → ℂ), IsOpen N ∧ q ∈ N ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H q ∧
      (∀ x ∈ N, x ≠ q → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) υ x) ∧
      ∀ x ∈ N, (π x - π q) ^ n * υ x = H x := by
  have hq : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  have hev : ∀ᶠ z in 𝓝[≠] (chartAt ℂ q q), AnalyticAt ℂ (υ ∘ (chartAt ℂ q).symm) z :=
    MeromorphicAt.eventually_analyticAt hmer
  obtain ⟨n, hA⟩ := hmer
  have hf : AnalyticAt ℂ (π ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) :=
    combRS_surfMax_analyticAt_chart hπ q (mem_chart_target ℂ q)
  obtain ⟨B, hBdef⟩ : ∃ B : ℂ → ℂ, B = fun z ↦
      dslope (π ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) z ^ n *
        ((z - chartAt ℂ q q) ^ n • (υ ∘ (chartAt ℂ q).symm) z) := ⟨_, rfl⟩
  have hB : AnalyticAt ℂ B (chartAt ℂ q q) := by
    rw [hBdef]
    exact ((hf.dslope _).pow n).mul hA
  have hkey : ∀ z, (π ((chartAt ℂ q).symm z) - π q) ^ n * υ ((chartAt ℂ q).symm z) = B z := by
    intro z
    have h1 := sub_smul_dslope (π ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) z
    simp only [Function.comp_apply, smul_eq_mul, (chartAt ℂ q).left_inv hq] at h1
    rw [hBdef, ← h1, mul_pow]
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  have hev' : ∀ᶠ x in 𝓝 q, x ∈ (chartAt ℂ q).source ∧
      (x ≠ q → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) υ x) := by
    have ht : Tendsto (chartAt ℂ q) (𝓝 q) (𝓝 (chartAt ℂ q q)) :=
      (chartAt ℂ q).continuousAt hq
    have hev2 := ht.eventually (eventually_nhdsWithin_iff.1 hev)
    filter_upwards [hev2, (chartAt ℂ q).open_source.mem_nhds hq] with x hx hxs
    refine ⟨hxs, fun hxq ↦ ?_⟩
    have hne : chartAt ℂ q x ≠ chartAt ℂ q q := fun h ↦ hxq ((chartAt ℂ q).injOn hxs hq h)
    have hd := combQX_as_mdiff_chart hxs (hx (Set.mem_compl_singleton_iff.2 hne)).differentiableAt
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ q).open_source.mem_nhds hxs] with y hy
    simp [(chartAt ℂ q).left_inv hy]
  obtain ⟨N, hNsub, hNo, hqN⟩ := mem_nhds_iff.1 hev'
  refine ⟨N, n, B ∘ chartAt ℂ q, hNo, hqN, combQX_as_mdiff_chart hq hB.differentiableAt,
    fun x hx hxq ↦ (hNsub hx).2 hxq, fun x hx ↦ ?_⟩
  have h := hkey (chartAt ℂ q x)
  rwa [(chartAt ℂ q).left_inv (hNsub hx).1] at h

/-- **Global pole clearing over a compact set.** Let `π` be holomorphic and `υ` meromorphic on
`S`, and `K ⊆ S` compact. There are `b` and `Q` with `Q(0) = 1`, an open `U ⊇ K` and a function
`w` holomorphic on `U` with `w = πᵇ Q(π) υ` at every point where `υ` is continuous. Cover `K`
by finitely many neighbourhoods of `combQX_as_local`, clear all their poles with
`combQX_as_poly`, and let `w x` be the limit of `πᵇ Q(π) υ` along the punctured neighbourhoods
of `x`. -/
theorem combQX_as_glob {π υ : S → ℂ} (hπ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) π)
    (hmer : ∀ q, combRS_MMeromorphicAt υ q) {K : Set S} (hK : IsCompact K) :
    ∃ (b : ℕ) (Q : ℂ[X]) (w : S → ℂ) (U : Set S), Q.eval 0 = 1 ∧ IsOpen U ∧ K ⊆ U ∧
      (∀ x ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w x) ∧
      ∀ x, ContinuousAt υ x → w x = π x ^ b * Q.eval (π x) * υ x := by
  choose N n H hNo hqN hH hυ hNH using fun q : S ↦ combQX_as_local hπ (hmer q)
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover N (fun q _ ↦ (hNo q).mem_nhds (hqN q))
  obtain ⟨b, Q, hQ0, hdvd⟩ := combQX_as_poly t (fun k ↦ π k) n
  have hPπ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ π y ^ b * Q.eval (π y)) := fun y ↦
    ((hπ y).pow b).mul (Q.differentiable.differentiableAt.mdifferentiableAt.comp y (hπ y))
  have hlim : ∀ (x : S) (G : S → ℂ), ContinuousAt G x →
      (fun y ↦ π y ^ b * Q.eval (π y) * υ y) =ᶠ[𝓝[≠] x] G →
      limUnder (𝓝[≠] x) (fun y ↦ π y ^ b * Q.eval (π y) * υ y) = G x := by
    intro x G hG hEq
    have := combQX_as_neBot x
    exact ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm).limUnder_eq
  refine ⟨b, Q, fun x ↦ limUnder (𝓝[≠] x) (fun y ↦ π y ^ b * Q.eval (π y) * υ y),
    ⋃ k ∈ t, N k, hQ0, isOpen_biUnion fun k _ ↦ hNo k, hKt, fun x hx ↦ ?_,
    fun x hx ↦ hlim x (fun y ↦ π y ^ b * Q.eval (π y) * υ y)
      (((hPπ x).continuousAt).mul hx) EventuallyEq.rfl⟩
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨R, hR⟩ := hdvd k hk
  have hGeq : ∀ y ∈ N k, π y ^ b * Q.eval (π y) * υ y = R.eval (π y) * H k y := by
    intro y hy
    rw [hR, ← hNH k y hy]
    ring
  have hGd : ∀ y ∈ N k, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ R.eval (π y) * H k y) y := by
    intro y hy
    by_cases hyk : y = k
    · subst hyk
      exact (R.differentiable.differentiableAt.mdifferentiableAt.comp y (hπ y)).mul (hH y)
    · refine ((hPπ y).mul (hυ k y hy hyk)).congr_of_eventuallyEq ?_
      filter_upwards [(hNo k).mem_nhds hy] with y' hy'
      exact (hGeq y' hy').symm
  have hwG : ∀ y ∈ N k, limUnder (𝓝[≠] y) (fun y ↦ π y ^ b * Q.eval (π y) * υ y) =
      R.eval (π y) * H k y := by
    intro y hy
    refine hlim y (fun y ↦ R.eval (π y) * H k y) (hGd y hy).continuousAt ?_
    filter_upwards [nhdsWithin_le_nhds ((hNo k).mem_nhds hy)] with y' hy'
    exact hGeq y' hy'
  refine (hGd x hxk).congr_of_eventuallyEq ?_
  filter_upwards [(hNo k).mem_nhds hxk] with y hy
  exact hwG y hy

end Helpers

/-- **The Green-function step of `prop:arith`** (l.2529-2541). Let `π : S → ℂ`, `p` be as
in `lem:cover`, `υ` meromorphic on `S` with `υ = F ∘ π` near `p`, `F` analytic at `0`. Then
`F` satisfies the surface Schwarz bound `combQX_SurfaceSchwarz`: after clearing the poles of
`υ` over a disc by `Q_R(z) = z^b Q(z)`, Lemma `lem:green` bounds the leading coefficient of
`Q_R(π)^m Σ q_{ij} πⁱ υʲ` at `p`. -/
theorem combQX_surface_schwarz {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {υ : S → ℂ} {p : S}
    (hπ : combRS_CoverData π p) (hmer : ∀ q, combRS_MMeromorphicAt υ q) {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hexp : ∀ᶠ q in 𝓝 p, υ q = F (π q)) :
    combQX_SurfaceSchwarz F := by
  obtain ⟨R₀, c, hc, C, hgreen⟩ := combRS_lem_green hπ
  refine ⟨c, hc, C, max R₀ 1, fun R hR ↦ ?_⟩
  have hR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR
  have hR1 : (1 : ℝ) ≤ R + 1 := by linarith [le_trans (le_max_right R₀ 1) hR]
  obtain ⟨-, r, -, -, hlow, hschw⟩ := hgreen R hR₀
  have hK : IsCompact (π ⁻¹' closedBall (0 : ℂ) (R + 1)) :=
    hπ.proper.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨b, Q, w, U, hQ0, hUo, hKU, hw, hwυ⟩ := combQX_as_glob hπ.holo hmer hK
  have hPc : Continuous fun x ↦ π x ^ b * Q.eval (π x) :=
    (hπ.holo.continuous.pow b).mul (Q.continuous.comp hπ.holo.continuous)
  obtain ⟨V₁, hV₁⟩ := hK.exists_bound_of_continuousOn
    (fun x hx ↦ (hw x (hKU hx)).continuousAt.continuousWithinAt)
  obtain ⟨V₂, hV₂⟩ := hK.exists_bound_of_continuousOn hPc.continuousOn
  refine ⟨b, Q, max 1 (max V₁ V₂), hQ0, le_max_left _ _, ?_⟩
  intro N m q τ g hg hrel
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = max 1 (max V₁ V₂) := ⟨_, rfl⟩
  rw [← hVdef]
  have hV0 : 0 ≤ V := by rw [hVdef]; exact le_trans zero_le_one (le_max_left _ _)
  have hV1 : V₁ ≤ V := by rw [hVdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hV2 : V₂ ≤ V := by rw [hVdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  -- the auxiliary function `h = Σ q_{ij} πⁱ P(π)^{m-j} wʲ`, `P(z) = zᵇ Q(z)`
  obtain ⟨h, hhdef⟩ : ∃ h : S → ℂ, h = fun x ↦ ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (m + 1), q i j * π x ^ i * (π x ^ b * Q.eval (π x)) ^ (m - j) *
        w x ^ j := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
      ‖q i j‖) * (R + 1) ^ N * V ^ m := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      norm_nonneg _) (pow_nonneg (by linarith) _)) (pow_nonneg hV0 _)
  -- the open neighbourhood `U' = U ∩ S_{R+1}` of `closure S_R`
  have hU'o : IsOpen (U ∩ π ⁻¹' ball (0 : ℂ) (R + 1)) :=
    hUo.inter (isOpen_ball.preimage hπ.holo.continuous)
  have hclos : closure (combRS_sublevel π R) ⊆ U ∩ π ⁻¹' ball (0 : ℂ) (R + 1) := by
    have hsub : closure (combRS_sublevel π R) ⊆ π ⁻¹' closedBall (0 : ℂ) R :=
      closure_minimal (Set.preimage_mono ball_subset_closedBall)
        (isClosed_closedBall.preimage hπ.holo.continuous)
    intro x hx
    have hxR : ‖π x‖ ≤ R := by simpa using hsub hx
    refine ⟨hKU ?_, ?_⟩
    · simp only [Set.mem_preimage, mem_closedBall, dist_zero_right]
      linarith
    · simp only [Set.mem_preimage, mem_ball, dist_zero_right]
      linarith
  -- holomorphy of `h` on `U'`
  have hhd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h (U ∩ π ⁻¹' ball (0 : ℂ) (R + 1)) := by
    intro x hx
    have hPx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ π y ^ b * Q.eval (π y)) x :=
      ((hπ.holo x).pow b).mul
        (Q.differentiable.differentiableAt.mdifferentiableAt.comp x (hπ.holo x))
    rw [hhdef]
    refine (combQX_as_mdiff_sum _ fun i _ ↦ combQX_as_mdiff_sum _ fun j _ ↦ ?_)
      |>.mdifferentiableWithinAt
    exact (((mdifferentiableAt_const.mul ((hπ.holo x).pow i)).mul (hPx.pow (m - j))).mul
      ((hw x hx.1).pow j))
  -- the bound `‖h‖ ≤ M` on `U'`
  have hbd : ∀ x ∈ U ∩ π ⁻¹' ball (0 : ℂ) (R + 1), ‖h x‖ ≤ M := by
    intro x hx
    have hxK : x ∈ π ⁻¹' closedBall (0 : ℂ) (R + 1) := ball_subset_closedBall hx.2
    have hπx : ‖π x‖ ≤ R + 1 := by simpa using hxK
    have hwx : ‖w x‖ ≤ V := le_trans (hV₁ x hxK) hV1
    have hPx : ‖π x ^ b * Q.eval (π x)‖ ≤ V := le_trans (hV₂ x hxK) hV2
    have hMs : M = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
        ‖q i j‖ * (R + 1) ^ N * V ^ m := by
      rw [hMdef]
      simp only [Finset.sum_mul]
    rw [hMs, hhdef]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have h1 : ‖π x‖ ^ i ≤ (R + 1) ^ N :=
      (pow_le_pow_left₀ (norm_nonneg _) hπx i).trans (pow_le_pow_right₀ hR1 hi')
    have h2 : ‖π x ^ b * Q.eval (π x)‖ ^ (m - j) * ‖w x‖ ^ j ≤ V ^ m := by
      rw [← pow_sub_mul_pow V hj']
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hPx _)
        (pow_le_pow_left₀ (norm_nonneg _) hwx _) (by positivity) (pow_nonneg hV0 _)
    calc ‖q i j‖ * ‖π x‖ ^ i * ‖π x ^ b * Q.eval (π x)‖ ^ (m - j) * ‖w x‖ ^ j
        = ‖q i j‖ * ‖π x‖ ^ i * (‖π x ^ b * Q.eval (π x)‖ ^ (m - j) * ‖w x‖ ^ j) := by ring
      _ ≤ ‖q i j‖ * (R + 1) ^ N * V ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (by positivity)
          (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _))
  -- the leading term of `h` at `p`
  have hπp : Tendsto π (𝓝 p) (𝓝 0) := by
    have h0 := (hπ.holo p).continuousAt.tendsto
    rwa [hπ.over0] at h0
  have hwF : ∀ᶠ x in 𝓝 p, w x = π x ^ b * Q.eval (π x) * F (π x) := by
    filter_upwards [hexp.eventually_nhds, hπp.eventually hF.eventually_analyticAt]
      with x hx hFx
    have hcont : ContinuousAt υ x :=
      (hFx.continuousAt.comp (hπ.holo x).continuousAt).congr (hx.mono fun y hy ↦ hy.symm)
    rw [hwυ x hcont, hx.self_of_nhds]
  have hlead : ∀ᶠ x in 𝓝 p, h x = π x ^ τ * g (π x) := by
    filter_upwards [hwF, hπp.eventually hrel] with x hx hrx
    rw [← hrx, hhdef, Finset.mul_sum]
    simp only [hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← pow_sub_mul_pow (π x ^ b * Q.eval (π x)) hj']
    ring
  -- Lemma `lem:green`
  have hfin := hschw h _ hU'o hclos hhd M hbd τ g hg hlead
  rw [← hMdef]
  refine hfin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0)
  exact mul_le_mul_of_nonpos_left hlow (neg_nonpos.2 (Nat.cast_nonneg τ))

end

end Ising3D
