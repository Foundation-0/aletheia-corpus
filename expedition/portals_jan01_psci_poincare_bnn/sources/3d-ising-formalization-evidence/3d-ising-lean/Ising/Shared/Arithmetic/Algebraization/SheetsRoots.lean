import Ising.Shared.Arithmetic.Algebraization.Definitions

/-!
# Proposition 9.3, Stage S: local holomorphic roots

Helpers for Step 1 of Route P (`ArtAlgSheets.lean`). At a good point `z₀` every root `r` of
`P_{z₀}` is simple, so `∂_w P_z(w) ≠ 0` at `(z₀, r)` and the implicit function theorem over `ℂ`
(`ContDiffAt.implicitFunction` with smoothness `1`) gives a root function `ψ` with `ψ(z₀) = r`,
`C¹` at `z₀`, hence `C¹` (so complex differentiable) on a neighbourhood of `z₀`
(`ContDiffAt.eventually`), hence holomorphic there. The uniqueness half of the theorem shows that
every root function continuous at `z₀` with value `r` agrees with `ψ` near `z₀`.

* `artAlgS_ift`: existence and uniqueness of the root function through a simple root.
* `artAlgS_local_roots`: the `n` root functions through the `n` roots of `P_{z₀}`.
* `artAlgS_root_eventuallyEq`: two continuous root functions equal at `z₀` agree near `z₀`.
-/

noncomputable section

open Filter Topology
open scoped Polynomial

namespace Ising3D

/-- The function `(z, w) ↦ P_z(w)` on `ℂ × ℂ`. -/
def artAlgS_ev {n : ℕ} (a : Fin n → ℂ → ℂ) (v : ℂ × ℂ) : ℂ := (artAlgPoly a v.1).eval v.2

/-- `(z, w) ↦ P_z(w)` is analytic at `(z₀, w₀)` when all `a_j` are analytic at `z₀`. -/
theorem artAlgS_ev_analyticAt {n : ℕ} (a : Fin n → ℂ → ℂ) {z₀ : ℂ}
    (ha : ∀ j, AnalyticAt ℂ (a j) z₀) (w₀ : ℂ) : AnalyticAt ℂ (artAlgS_ev a) (z₀, w₀) := by
  have e : artAlgS_ev a = fun v : ℂ × ℂ ↦ v.2 ^ n + ∑ j : Fin n, a j v.1 * v.2 ^ (j : ℕ) :=
    funext fun v ↦ artAlgPoly_eval a v.1 v.2
  rw [e]
  have hs : AnalyticAt ℂ (fun v : ℂ × ℂ ↦ v.2) (z₀, w₀) := analyticAt_snd
  refine (hs.pow n).add ?_
  refine Finset.analyticAt_fun_sum (𝕜 := ℂ) _ fun j _ ↦ ?_
  exact ((ha j).comp (analyticAt_fst (p := (z₀, w₀)))).mul (hs.pow _)

/-- The derivative of `(z, w) ↦ P_z(w)` in the direction of `w` is multiplication by
`P_{z₀}'(w₀)`. -/
theorem artAlgS_fderiv_inr {n : ℕ} (a : Fin n → ℂ → ℂ) {z₀ : ℂ}
    (ha : ∀ j, AnalyticAt ℂ (a j) z₀) (w₀ : ℂ) :
    fderiv ℂ (artAlgS_ev a) (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((Polynomial.derivative (artAlgPoly a z₀)).eval w₀) := by
  have h1 := (artAlgS_ev_analyticAt a ha w₀).differentiableAt.hasFDerivAt
  have h2 := h1.comp w₀ (hasFDerivAt_prodMk_right z₀ w₀)
  have h3 : HasFDerivAt (fun w ↦ (artAlgPoly a z₀).eval w)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((Polynomial.derivative (artAlgPoly a z₀)).eval w₀)) w₀ :=
    (Polynomial.hasDerivAt _ w₀).hasFDerivAt
  exact h2.unique h3

/-- Multiplication by a nonzero complex number is an invertible continuous linear map. -/
theorem artAlgS_isInvertible {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).IsInvertible :=
  ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc), by ext; simp⟩

/-- **Implicit function theorem at a simple root.** If all `a_j` are analytic at `z₀` and `r` is
a simple root of `P_{z₀}`, there is `ψ` with `ψ(z₀) = r`, complex differentiable with
`P_z(ψ(z)) = 0` near `z₀`, and every root function continuous at `z₀` with value `r` agrees with
`ψ` near `z₀`. -/
theorem artAlgS_ift {n : ℕ} (a : Fin n → ℂ → ℂ) {z₀ r : ℂ} (ha : ∀ j, AnalyticAt ℂ (a j) z₀)
    (hr : (artAlgPoly a z₀).IsRoot r)
    (hd : (Polynomial.derivative (artAlgPoly a z₀)).eval r ≠ 0) :
    ∃ ψ : ℂ → ℂ, ψ z₀ = r ∧
      (∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ ψ z ∧ (artAlgPoly a z).IsRoot (ψ z)) ∧
      ∀ y : ℂ → ℂ, ContinuousAt y z₀ → y z₀ = r →
        (∀ᶠ z in 𝓝 z₀, (artAlgPoly a z).IsRoot (y z)) → y =ᶠ[𝓝 z₀] ψ := by
  have hcd : ContDiffAt ℂ 1 (artAlgS_ev a) (z₀, r) := (artAlgS_ev_analyticAt a ha r).contDiffAt
  have hinv : (fderiv ℂ (artAlgS_ev a) (z₀, r) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [artAlgS_fderiv_inr a ha r]
    exact artAlgS_isInvertible hd
  have h0 : artAlgS_ev a (z₀, r) = 0 := hr
  refine ⟨hcd.implicitFunction one_ne_zero hinv,
    hcd.implicitFunction_apply_self one_ne_zero hinv, ?_, ?_⟩
  · have h1 := (hcd.contDiffAt_implicitFunction one_ne_zero hinv).eventually (by simp)
    filter_upwards [h1, hcd.eventually_apply_implicitFunction one_ne_zero hinv] with z hz1 hz2
    refine ⟨hz1.differentiableAt one_ne_zero, ?_⟩
    rw [h0] at hz2
    exact hz2
  · intro y hy hy0 hry
    have ht : Tendsto (fun z ↦ (z, y z)) (𝓝 z₀) (𝓝 (z₀, r)) := by
      have := (continuousAt_id.prodMk hy).tendsto
      rwa [hy0] at this
    filter_upwards [ht.eventually (hcd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv),
      hry] with z hz hz'
    exact (hz.mp ((show artAlgS_ev a (z, y z) = 0 from hz').trans h0.symm)).symm

/-- At a good point `z₀` every root of `P_{z₀}` is simple: `P_{z₀}'(r) ≠ 0`. -/
theorem artAlgS_deriv_ne_zero {n : ℕ} (a : Fin n → ℂ → ℂ) {z₀ r : ℂ} (hz₀ : z₀ ∉ artAlgBad a)
    (hr : (artAlgPoly a z₀).IsRoot r) :
    (Polynomial.derivative (artAlgPoly a z₀)).eval r ≠ 0 := by
  classical
  have hnd : (artAlgPoly a z₀).roots.Nodup := (not_not.mp hz₀).2
  intro hd
  have h1 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot
    (artAlgPoly_monic a z₀).ne_zero).mpr ⟨hr, hd⟩
  rw [← Polynomial.count_roots] at h1
  have := Multiset.nodup_iff_count_le_one.mp hnd r
  omega

/-- A nonzero `p ∈ ℂ[X]` whose degree equals the size of a duplicate-free multiset `s` of its
roots has root multiset `s`. -/
theorem artAlgS_roots_eq {p : ℂ[X]} (hp : p ≠ 0) {s : Multiset ℂ} (hs : s.Nodup)
    (hroot : ∀ x ∈ s, p.IsRoot x) (hcard : Multiset.card s = p.natDegree) : p.roots = s := by
  have hle : s ≤ p.roots :=
    (Multiset.le_iff_subset hs).mpr fun x hx ↦ (Polynomial.mem_roots hp).mpr (hroot x hx)
  exact (Multiset.eq_of_le_of_card_le hle (hcard ▸ Polynomial.card_roots' p)).symm

/-- **Step 1 (local holomorphic roots).** Near a good point `z₀` the roots of `P_z` are the values
of `n` functions holomorphic on a disc around `z₀`, and the points of the disc are good. -/
theorem artAlgS_local_roots {n : ℕ} (a : Fin n → ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ∉ artAlgBad a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ y : Fin n → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (y i) (Metric.ball z₀ δ)) ∧
      ∀ z ∈ Metric.ball z₀ δ, z ∉ artAlgBad a ∧
        (artAlgPoly a z).roots = Multiset.map (fun i ↦ y i z) Finset.univ.val := by
  classical
  obtain ⟨ha, hnd⟩ : (∀ j, AnalyticAt ℂ (a j) z₀) ∧ (artAlgPoly a z₀).roots.Nodup :=
    not_not.mp hz₀
  have hcard : Fintype.card (artAlgPoly a z₀).roots.toFinset = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd, artAlgPoly_card_roots]
  let e := Fintype.equivFinOfCardEq hcard
  set r : Fin n → ℂ := fun i ↦ ((e.symm i : (artAlgPoly a z₀).roots.toFinset) : ℂ) with hrdef
  have hr : ∀ i, (artAlgPoly a z₀).IsRoot (r i) := fun i ↦ by
    have h := (e.symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (artAlgPoly_monic a z₀).ne_zero] at h
    exact h
  have hrinj : Function.Injective r := fun i j h ↦ e.symm.injective (Subtype.ext h)
  choose ψ hψ0 hψev _ using fun i ↦ artAlgS_ift a ha (hr i) (artAlgS_deriv_ne_zero a hz₀ (hr i))
  have hcont : ∀ i, ContinuousAt (ψ i) z₀ := fun i ↦ (hψev i).self_of_nhds.1.continuousAt
  have hne : ∀ᶠ z in 𝓝 z₀, ∀ i j, i ≠ j → ψ i z ≠ ψ j z := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · have hne0 : ψ i z₀ - ψ j z₀ ≠ 0 := by
        rw [hψ0, hψ0, sub_ne_zero]
        exact fun h ↦ hij (hrinj h)
      filter_upwards [((hcont i).sub (hcont j)).eventually_ne hne0] with z hz _
      exact sub_ne_zero.mp hz
  have hev := (eventually_all.2 hψev).and
    (hne.and (eventually_all.2 fun j ↦ (ha j).eventually_analyticAt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨δ, hδ, ψ, fun i ↦ ?_, fun z hz ↦ ?_⟩
  · exact DifferentiableOn.analyticOnNhd
      (fun w hw ↦ ((hball w hw).1 i).1.differentiableWithinAt) Metric.isOpen_ball
  · obtain ⟨h1, h2, h3⟩ := hball z hz
    have hinj : Function.Injective fun i ↦ ψ i z := fun i j h ↦ by
      by_contra hij
      exact h2 i j hij h
    have hnodup : (Multiset.map (fun i ↦ ψ i z) Finset.univ.val).Nodup :=
      Multiset.Nodup.map hinj Finset.univ.nodup
    have hroots : (artAlgPoly a z).roots = Multiset.map (fun i ↦ ψ i z) Finset.univ.val := by
      refine artAlgS_roots_eq (artAlgPoly_monic a z).ne_zero hnodup (fun x hx ↦ ?_) ?_
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
        exact (h1 i).2
      · simp [artAlgPoly_natDegree]
    exact ⟨fun hbad ↦ hbad ⟨h3, hroots ▸ hnodup⟩, hroots⟩

/-- **Step 1 (uniqueness of root functions).** Two root functions continuous at a good point
`z₀` and equal there agree near `z₀`. -/
theorem artAlgS_root_eventuallyEq {n : ℕ} (a : Fin n → ℂ → ℂ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ artAlgBad a) {y y' : ℂ → ℂ} (hy : ContinuousAt y z₀)
    (hy' : ContinuousAt y' z₀) (hry : ∀ᶠ z in 𝓝 z₀, (artAlgPoly a z).IsRoot (y z))
    (hry' : ∀ᶠ z in 𝓝 z₀, (artAlgPoly a z).IsRoot (y' z)) (h₀ : y z₀ = y' z₀) :
    y =ᶠ[𝓝 z₀] y' := by
  have ha : ∀ j, AnalyticAt ℂ (a j) z₀ := (not_not.mp hz₀).1
  have hr := hry.self_of_nhds
  obtain ⟨ψ, -, -, huniq⟩ := artAlgS_ift a ha hr (artAlgS_deriv_ne_zero a hz₀ hr)
  exact (huniq y hy rfl hry).trans (huniq y' hy' h₀.symm hry').symm

end Ising3D
