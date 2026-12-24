/- Reading edition
Relates fibres near a degenerate value to local branches of ramification indices eᵢ,
computes root multiplicity from a nonzero limit of D(β+t)/tⁿ, and deduces multiplicity
plus branch count equals k.
-/

import P.GeometricBounds.B.BranchVanishingAndFiberDivisibility
import P.GeometricBounds.A.AnalyticExtensionAlongLocalBranches

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : WeightedPlaneAndMonicCoefficients k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}


theorem HasLocalBranchCharts.separable_and_fiber_sum_eq_branch_sum (hE : HasLocalBranchCharts u Δ β e σ r) (H : FiberBasisData φ f b u x) {t : ℂ} (ht : t ≠ 0)
    (hr : ‖t‖ < r) (g : (B →ₐ[ℂ] ℂ) → ℂ) : (u.F (β + t)).Separable ∧
      ∑ᶠ w ∈ algHomFiber φ (β + t), g w = ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = t}, g (x (σ i s)) := by
  have hd : ∀ i s, s ^ e i = t → s ∈ puncturedRootDisc (e i) r := fun i s hs =>
    ⟨fun h => ht (by rw [← hs, h, zero_pow (hE.index_pos i).ne']), by rwa [← norm_pow, hs]⟩
  have hm : ∀ i s, s ^ e i = t → σ i s ∈ u.separableRootLocus {β + t} := fun i s hs =>
    ⟨(hE.mem i s (hd i s hs)).2.trans (congrArg (β + ·) hs), (hE.mem i s (hd i s hs)).1.2⟩
  have hsep : (u.F (β + t)).Separable := by
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hE.sum.trans_ne H.pos.ne')
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (hE.index_pos i)
    exact (hm i s hs).1 ▸ (hm i s hs).2.1
  have hb : ∀ z ∈ u.separableRootLocus {β + t}, z ∈ u.separableRootLocus (ball β r) := fun z hz =>
    ⟨by rw [mem_ball, show z.1 = β + t from hz.1, dist_self_add_left]; exact hr, hz.2⟩
  have hσ : BijOn (fun p : ι × ℂ => σ p.1 p.2) (⋃ i, Prod.mk i '' {s | s ^ e i = t}) (u.separableRootLocus {β + t}) := by
    refine ⟨?_, ?_, fun z hz => ?_⟩
    · simp only [mapsTo_iUnion]
      rintro i _ ⟨s, hs, rfl⟩
      exact hm i s hs
    · simp only [InjOn, mem_iUnion]
      rintro _ ⟨i, s, hs, rfl⟩ _ ⟨i', s', hs', rfl⟩ h
      exact (hE.unique _ (hb _ (hm i s hs))).unique ⟨hd i s hs, rfl⟩ ⟨hd i' s' hs', h.symm⟩
    · obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z (hb z hz)
      exact ⟨(i, s), mem_iUnion.2 ⟨i, s, add_left_cancel ((hE.mem i s hs).2.symm.trans hz.1), rfl⟩, rfl⟩
  have hfin : ∀ i, (Prod.mk i '' {s : ℂ | s ^ e i = t}).Finite := fun i =>
    ((nthRoots (e i) t).finite_toSet.subset fun s hs => (mem_nthRoots (hE.index_pos i)).2 hs).image _
  refine ⟨hsep, ?_⟩
  rw [← finsum_mem_eq_of_bijOn _ ((H.bijOn_chart_fiber hsep).comp hσ) (f := fun p => g (x (σ p.1 p.2))) fun _ _ => rfl,
    finsum_mem_iUnion _ hfin, finsum_eq_sum_of_fintype]
  · exact Finset.sum_congr rfl fun i _ => finsum_mem_image (Prod.mk_right_injective i).injOn
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨s, -, rfl⟩ ⟨s', -, h⟩
    exact hij (congrArg Prod.fst h).symm

theorem root_multiplicity_eq_of_tendsto_div_pow {D : ℂ[X]} {β c : ℂ} {n : ℤ} (hc : c ≠ 0)
    (h : Tendsto (fun t : ℂ => D.eval (β + t) / t ^ n) (𝓝[≠] 0) (𝓝 c)) : (D.rootMultiplicity β : ℤ) = n := by
  have hD : D ≠ 0 := by
    rintro rfl
    exact hc (tendsto_nhds_unique h (by simp))
  obtain ⟨E, hE, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD β
  generalize D.rootMultiplicity β = m at hE
  have hEEvalNe : E.eval β ≠ 0 := fun e => hdvd (dvd_iff_isRoot.2 e)
  have hlim : Tendsto (fun t : ℂ => E.eval (β + t)) (𝓝[≠] 0) (𝓝 (E.eval β)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by rw [add_zero])).mono_left nhdsWithin_le_nhds
  have hPowTendsto : ∀ j : ℕ, Tendsto (fun t : ℂ => t ^ (j + 1)) (𝓝[≠] 0) (𝓝 0) := fun j =>
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have hDEval : ∀ t : ℂ, D.eval (β + t) = t ^ (m : ℤ) * E.eval (β + t) := fun t => by simp [hE]
  simp only [hDEval] at h
  rcases lt_trichotomy (m : ℤ) n with hlt | heq | hlt
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = m + (j + 1 : ℕ) := ⟨(n - m - 1).toNat, by omega⟩
    refine absurd (tendsto_nhds_unique hlim ?_) hEEvalNe
    refine (mul_zero c ▸ h.mul (hPowTendsto j)).congr' (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) => ?_)
    simp only [zpow_add₀ ht, zpow_natCast]
    field_simp
  · exact heq
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (m : ℤ) = n + (j + 1 : ℕ) := ⟨(m - n - 1).toNat, by omega⟩
    refine absurd (tendsto_nhds_unique h ?_) hc
    refine (zero_mul (E.eval β) ▸ (hPowTendsto j).mul hlim).congr' (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) => ?_)
    have := zpow_ne_zero n ht
    simp only [hj, zpow_add₀ ht, zpow_natCast]
    field_simp

theorem HasLocalBranchCharts.root_multiplicity_add_card_branches_eq (hE : HasLocalBranchCharts u Δ β e σ r) (H : RegularPlaneModel φ f b u Δ x)
    (hM : RegularFunctionFacts) (hD : Count2.RootSumDeterminantAsymptotic) {D : ℂ[X]} {c : ℂ} (hc : c ≠ 0)
    (hg : ∀ T, (algHomFiber φ T).ncard = k → traceGramDet φ b T = c * D.eval T) : D.rootMultiplicity β + Fintype.card ι = k := by
  obtain ⟨c', hc', hlim⟩ := hD ι (Fin k) e (fun _ => 0) (fun a i s => x (σ i s) (b a)) hE.index_pos
    ((Fintype.card_fin k).trans hE.sum.symm) (fun a i => by
      obtain ⟨G, hG, hF⟩ := hE.exists_analytic_extension_at_zero H i (b a)
      refine ⟨order_bound_of_derivs_eq_zero (n := 0) hG hF fun m hm => absurd hm m.not_lt_zero, ?_⟩
      filter_upwards [hG.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin,
        eventually_eventually_nhdsWithin.2 hF] with s h₁ h₂ h₃
      rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds h₂)] at h₃
      exact h₁.differentiableAt.congr_of_eventuallyEq (EventuallyEq.symm h₃))
    fun c₀ h => hE.projector_eq_zero_of_radius_lt H hM fun i => by
      have := h i
      rw [zero_add] at this
      convert this using 2 with s
      simp
  have hn : ∑ i, (2 * (0 : ℤ) + e i - 1) = (k : ℤ) - Fintype.card ι := by
    simp [Finset.sum_sub_distrib, ← hE.sum]
  have hNormLt : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < r :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (ball_mem_nhds 0 hE.pos) fun t ht => mem_ball_zero_iff.1 ht)
  have h := root_multiplicity_eq_of_tendsto_div_pow (D := D) (β := β) (n := k - Fintype.card ι) (div_ne_zero hc' hc) <| by
    refine (hlim.div_const c).congr' ?_
    filter_upwards [hNormLt, eventually_mem_nhdsWithin] with t hr ht
    have hs := hE.separable_and_fiber_sum_eq_branch_sum H.toFiberBasisData ht hr
    have hd := hg _ (H.fiber_ncard_of_separable (hs 0).1)
    rw [traceGramDet] at hd
    simp only [(hs _).2, mem_ofPred_eq] at hd
    rw [hn, hd]
    field_simp
  omega

end ArithmeticCore.MilnorWood2.LaurentBasics
