import Ising.PaperI.ComplexAnalysis.Coverings.Definitions

/-!
# Stage C2a, plane helpers: local root functions and the local structure of `S°`

Plane lemmas behind the topology of the Riemann surface of Lemma `lem:cover`
(`manuscript/ising_obstructions_combined.tex` l.2414-2422), used in `CombRSSpaceTop.lean`.

* `combRS_spaceTop_eventually_graph`: near a point `(z₀, w₀)` of the root set over a good point
  `z₀`, the root set is the graph of any root function through `(z₀, w₀)` continuous at `z₀`
  (the roots of `P_{z₀}` are simple, `artAlg_local_roots`, `artAlg_root_eventuallyEq`).
* `combRS_spaceTop_isLocalHomeomorph`: the projection `(z, w) ↦ z` of `S°` is a local
  homeomorphism, with local inverse `z ↦ (z, y(z))` for a local root function `y`.
* `combRS_spaceTop_rootInv`: a local inverse of `t ↦ c + tᵉ` at `t₀ ≠ 0`, continuous at
  `c + t₀ᵉ` (principal branch of `w ↦ w^{1/e}` near `w = 1`).
* `combRS_spaceTop_branch_inj`: the branch values `φ_i(t)` over one point are pairwise distinct
  (the roots in field `roots` of the Puiseux data are counted once each and are simple).
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

variable {n : ℕ} (a : Fin n → ℂ → ℂ)

/-- At a good point `z₀` the roots of `P_{z₀}` are simple. -/
theorem combRS_spaceTop_nodup {z₀ : ℂ} (hz₀ : z₀ ∉ artAlgBad a) :
    (artAlgPoly a z₀).roots.Nodup := by
  by_contra h
  exact hz₀ fun h' ↦ h h'.2

/-- A complex number is a root of `P_z` iff it lies in the multiset of roots (`P_z` is monic). -/
theorem combRS_spaceTop_mem_roots (z w : ℂ) :
    w ∈ (artAlgPoly a z).roots ↔ (artAlgPoly a z).IsRoot w :=
  Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero

/-- **Local graph property.** Let `z₀` be good, and let `y` be a root function, continuous at
`z₀`, with `y z₀ = w₀`. Then near `(z₀, w₀)` every point `(z, w)` with `P_z(w) = 0` satisfies
`w = y z`. -/
theorem combRS_spaceTop_eventually_graph {z₀ w₀ : ℂ} (hz₀ : z₀ ∉ artAlgBad a) {y : ℂ → ℂ}
    (hy : ContinuousAt y z₀) (hy₀ : y z₀ = w₀)
    (hry : ∀ᶠ z in 𝓝 z₀, (artAlgPoly a z).IsRoot (y z)) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z₀, w₀), (artAlgPoly a p.1).IsRoot p.2 → p.2 = y p.1 := by
  obtain ⟨δ, hδ, Y, hY, hroots⟩ := artAlg_local_roots a hz₀
  have hmem : ∀ z ∈ ball z₀ δ, ∀ w, (artAlgPoly a z).IsRoot w → ∃ j, Y j z = w := by
    intro z hz w hw
    have hw' := (combRS_spaceTop_mem_roots a z w).2 hw
    rw [(hroots z hz).2] at hw'
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hw'
    exact ⟨j, hj⟩
  have hYroot : ∀ j, ∀ z ∈ ball z₀ δ, (artAlgPoly a z).IsRoot (Y j z) := by
    intro j z hz
    rw [← combRS_spaceTop_mem_roots, (hroots z hz).2]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  have hz₀δ : z₀ ∈ ball z₀ δ := mem_ball_self hδ
  have hYc : ∀ j, ContinuousAt (Y j) z₀ := fun j ↦ (hY j z₀ hz₀δ).continuousAt
  obtain ⟨i, hi⟩ := hmem z₀ hz₀δ w₀ (hy₀ ▸ hry.self_of_nhds)
  have hball : ∀ᶠ z in 𝓝 z₀, z ∈ ball z₀ δ := isOpen_ball.mem_nhds hz₀δ
  have heq : y =ᶠ[𝓝 z₀] Y i := artAlg_root_eventuallyEq a hz₀ hy (hYc i) hry
    (hball.mono fun z hz ↦ hYroot i z hz) (hy₀.trans hi.symm)
  have hnd : ∀ j, Y j z₀ = Y i z₀ → j = i := by
    intro j hj
    have hnodup := combRS_spaceTop_nodup a hz₀
    rw [(hroots z₀ hz₀δ).2] at hnodup
    exact Multiset.inj_on_of_nodup_map hnodup j (Finset.mem_univ_val j) i
      (Finset.mem_univ_val i) hj
  have hsep : ∀ᶠ p : ℂ × ℂ in 𝓝 (z₀, w₀), ∀ j, j ≠ i → p.2 ≠ Y j p.1 := by
    refine eventually_all.2 fun j ↦ ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · have hc : ContinuousAt (fun p : ℂ × ℂ ↦ p.2 - Y j p.1) (z₀, w₀) :=
        continuousAt_snd.sub (ContinuousAt.comp (g := Y j) (hYc j) continuousAt_fst)
      have hne : (fun p : ℂ × ℂ ↦ p.2 - Y j p.1) (z₀, w₀) ≠ 0 := by
        intro h
        apply hj (hnd j _)
        rw [hi]
        exact (sub_eq_zero.1 h).symm
      filter_upwards [hc.eventually_ne hne] with p hp _ h
      exact hp (sub_eq_zero.2 h)
  filter_upwards [hsep, (continuous_fst.tendsto (z₀, w₀)).eventually hball,
    (continuous_fst.tendsto (z₀, w₀)).eventually heq] with p hp hpb hpe hroot
  obtain ⟨j, hj⟩ := hmem p.1 hpb p.2 hroot
  by_cases hji : j = i
  · rw [hpe, ← hj, hji]
  · exact absurd hj.symm (hp j hji)

/-- Through a point `(z₀, w₀)` of the root set over a good point there is a root function `y`,
analytic on a disc about `z₀`, with `y z₀ = w₀`; the points of the disc are good. -/
theorem combRS_spaceTop_exists_rootFn {z₀ w₀ : ℂ} (hz₀ : z₀ ∉ artAlgBad a)
    (hw₀ : (artAlgPoly a z₀).IsRoot w₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ y : ℂ → ℂ, AnalyticOnNhd ℂ y (ball z₀ δ) ∧ y z₀ = w₀ ∧
      ∀ z ∈ ball z₀ δ, z ∉ artAlgBad a ∧ (artAlgPoly a z).IsRoot (y z) := by
  obtain ⟨δ, hδ, Y, hY, hroots⟩ := artAlg_local_roots a hz₀
  have hw' := (combRS_spaceTop_mem_roots a z₀ w₀).2 hw₀
  rw [(hroots z₀ (mem_ball_self hδ)).2] at hw'
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hw'
  refine ⟨δ, hδ, Y i, hY i, hi, fun z hz ↦ ⟨(hroots z hz).1, ?_⟩⟩
  rw [← combRS_spaceTop_mem_roots, (hroots z hz).2]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)

/-- **`S°` is locally a graph over `ℂ`.** The projection `(z, w) ↦ z` of the unramified part
`S° = {(z, w) : z good, P_z(w) = 0}` is a local homeomorphism: near `(z₀, w₀)` its inverse is
`z ↦ (z, y(z))` for the local root function `y` through `(z₀, w₀)`. -/
theorem combRS_spaceTop_isLocalHomeomorph :
    IsLocalHomeomorph (fun x : combRS_Good a ↦ x.1.1) := by
  classical
  intro x₀
  obtain ⟨δ, hδ, y, hy, hy₀, hyr⟩ := combRS_spaceTop_exists_rootFn a x₀.2.1 x₀.2.2
  have hball : ball x₀.1.1 δ ∈ 𝓝 x₀.1.1 := isOpen_ball.mem_nhds (mem_ball_self hδ)
  have hgraph := combRS_spaceTop_eventually_graph a x₀.2.1
    (hy _ (mem_ball_self hδ)).continuousAt hy₀
    (Filter.mem_of_superset hball fun z hz ↦ (hyr z hz).2)
  obtain ⟨N, hNg, hNo, hx₀N⟩ := _root_.mem_nhds_iff.1 hgraph
  have hgc : ContinuousOn (fun z : ℂ ↦ (z, y z)) (ball x₀.1.1 δ) :=
    continuousOn_id.prodMk hy.continuousOn
  have hVo : IsOpen (ball x₀.1.1 δ ∩ (fun z : ℂ ↦ (z, y z)) ⁻¹' N) :=
    hgc.isOpen_inter_preimage isOpen_ball hNo
  let g : ℂ → combRS_Good a := fun z ↦
    if h : z ∈ ball x₀.1.1 δ then ⟨(z, y z), hyr z h⟩ else x₀
  have hg : ∀ z (hz : z ∈ ball x₀.1.1 δ), g z = ⟨(z, y z), hyr z hz⟩ := fun z hz ↦ by
    simp only [g, hz, ↓reduceDIte]
  refine ⟨{
    toFun := fun x ↦ x.1.1
    invFun := g
    source := (fun x : combRS_Good a ↦ x.1.1) ⁻¹' (ball x₀.1.1 δ ∩ (fun z : ℂ ↦ (z, y z)) ⁻¹' N) ∩
      Subtype.val ⁻¹' N
    target := ball x₀.1.1 δ ∩ (fun z : ℂ ↦ (z, y z)) ⁻¹' N
    map_source' := fun x hx ↦ hx.1
    map_target' := fun z hz ↦ by
      refine ⟨?_, ?_⟩ <;> simp only [Set.mem_preimage, hg z hz.1]
      · exact hz
      · exact hz.2
    left_inv' := fun x hx ↦ by
      rw [hg _ hx.1.1]
      exact Subtype.ext (Prod.ext rfl (hNg hx.2 x.2.2).symm)
    right_inv' := fun z hz ↦ by simp only [hg z hz.1]
    open_source := (hVo.preimage (continuous_fst.comp continuous_subtypeVal)).inter
      (hNo.preimage continuous_subtypeVal)
    open_target := hVo
    continuousOn_toFun := (continuous_fst.comp continuous_subtypeVal).continuousOn
    continuousOn_invFun := by
      have hind : Topology.IsInducing (Subtype.val : combRS_Good a → ℂ × ℂ) := ⟨rfl⟩
      rw [hind.continuousOn_iff]
      refine (hgc.mono Set.inter_subset_left).congr fun z hz ↦ ?_
      simp only [Function.comp_apply, hg z hz.1] }, ⟨?_, hx₀N⟩, rfl⟩
  simp only [Set.mem_preimage, Set.mem_inter_iff]
  exact ⟨mem_ball_self hδ, by rw [hy₀]; exact hx₀N⟩

/-- **A local inverse of `t ↦ c + tᵉ`** at `t₀ ≠ 0`: `τ(z) = t₀ ((z - c)/t₀ᵉ)^{1/e}` (principal
branch) satisfies `c + τ(z)ᵉ = z` for all `z`, `τ(c + t₀ᵉ) = t₀`, and is continuous at
`c + t₀ᵉ`. -/
theorem combRS_spaceTop_rootInv (c t₀ : ℂ) (ht₀ : t₀ ≠ 0) {e : ℕ} (he : e ≠ 0) :
    ∃ τ : ℂ → ℂ, ContinuousAt τ (c + t₀ ^ e) ∧ τ (c + t₀ ^ e) = t₀ ∧
      ∀ z, c + τ z ^ e = z := by
  have hpow : t₀ ^ e ≠ 0 := pow_ne_zero e ht₀
  have h1 : (c + t₀ ^ e - c) / t₀ ^ e = 1 := by
    rw [add_sub_cancel_left, div_self hpow]
  refine ⟨fun z ↦ t₀ * ((z - c) / t₀ ^ e) ^ ((e : ℂ)⁻¹), ?_, ?_, ?_⟩
  · refine continuousAt_const.mul (ContinuousAt.comp_of_eq (g := fun w : ℂ ↦ w ^ ((e : ℂ)⁻¹))
      (continuousAt_cpow_const Complex.one_mem_slitPlane)
      ((continuousAt_id.sub continuousAt_const).div_const _) h1)
  · simp only [h1, Complex.one_cpow, mul_one]
  · intro z
    rw [mul_pow, Complex.cpow_nat_inv_pow _ he, mul_div_cancel₀ _ hpow]
    ring

/-- **Branch values over one point are distinct.** At a bad point `c`, if `t ≠ 0` lies in the
parameter disc of the cycle `i`, `t'ᵉʲ = tᵉⁱ` and `φ_i(t) = φ_j(t')`, then `i = j` and `t = t'`:
the values `φ_k(s)`, `sᵉᵏ = z - c`, are the roots of `P_z` counted once each (field `roots`),
and these roots are simple (`z` is good). -/
theorem combRS_spaceTop_branch_inj (D : combRS_PuiseuxData a) {c : ℂ} (hc : c ∈ artAlgBad a)
    {i j : Fin (D.m c)} {t t' : ℂ} (ht : t ≠ 0) (htr : ‖t‖ ^ D.e c i < D.rad c)
    (hpow : t' ^ D.e c j = t ^ D.e c i) (hφ : D.φ c i t = D.φ c j t') : i = j ∧ t = t' := by
  have hz : c + t ^ D.e c i - c = t ^ D.e c i := add_sub_cancel_left _ _
  have hpos : 0 < ‖c + t ^ D.e c i - c‖ := by
    rw [hz, norm_pow]
    exact pow_pos (norm_pos_iff.2 ht) _
  have hlt : ‖c + t ^ D.e c i - c‖ < D.rad c := by
    rwa [hz, norm_pow]
  obtain ⟨hgood, hroots⟩ := D.roots c hc _ hpos hlt
  have hnodup := combRS_spaceTop_nodup a hgood
  rw [hroots, hz] at hnodup
  have hti : t ∈ Polynomial.nthRoots (D.e c i) (t ^ D.e c i) :=
    (Polynomial.mem_nthRoots (D.e_pos c i)).2 rfl
  have htj : t' ∈ Polynomial.nthRoots (D.e c j) (t ^ D.e c i) :=
    (Polynomial.mem_nthRoots (D.e_pos c j)).2 hpow
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    have hle : (Polynomial.nthRoots (D.e c i) (t ^ D.e c i)).map (D.φ c i) ≤
        ∑ k, (Polynomial.nthRoots (D.e c k) (t ^ D.e c i)).map (D.φ c k) :=
      Finset.single_le_sum
        (f := fun k ↦ (Polynomial.nthRoots (D.e c k) (t ^ D.e c i)).map (D.φ c k))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    exact Multiset.inj_on_of_nodup_map (Multiset.nodup_of_le hle hnodup) t hti t' htj hφ
  · exfalso
    have hle : (Polynomial.nthRoots (D.e c i) (t ^ D.e c i)).map (D.φ c i) +
        (Polynomial.nthRoots (D.e c j) (t ^ D.e c i)).map (D.φ c j) ≤
        ∑ k, (Polynomial.nthRoots (D.e c k) (t ^ D.e c i)).map (D.φ c k) := by
      have h2 := Finset.sum_le_sum_of_subset
        (f := fun k ↦ (Polynomial.nthRoots (D.e c k) (t ^ D.e c i)).map (D.φ c k))
        (Finset.subset_univ {i, j})
      rwa [Finset.sum_pair hij] at h2
    have hdisj := (Multiset.nodup_add.1 (Multiset.nodup_of_le hle hnodup)).2.2
    exact Multiset.disjoint_left.1 hdisj (Multiset.mem_map_of_mem _ hti)
      (hφ ▸ Multiset.mem_map_of_mem _ htj)

end

end Ising3D
