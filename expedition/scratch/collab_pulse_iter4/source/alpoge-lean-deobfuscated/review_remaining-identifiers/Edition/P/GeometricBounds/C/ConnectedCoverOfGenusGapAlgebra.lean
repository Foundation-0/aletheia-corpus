/- Reading edition
Constructs a connected finite cover with an injective, cofinite evaluation map and a
polynomial basis for an integrally closed genus gap algebra under the arithmetic
hypotheses.
-/

import P.GeometricBounds.I.ImplicitDifferentiationOfRepresentations
import P.GeometricBounds.P.PlaneCurveChartConstructionAndContinuity
import P.GeometricBounds.H.HolomorphicRegularClosureLemmas

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials.DifferentialNormInvariance
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type} [TopologicalSpace Y]

structure IsEvaluationCover (φ : A) (U : BranchedDomain Y 1) (x : Y → A →ₐ[ℂ] ℂ) : Prop where
  smooth_chart : U.IsConnectedFiniteCover
  proj : ∀ z ∈ U.Ω, x z φ = U.p z 0
  injOn : InjOn x U.Ω
  cofinite : (x '' U.Ω)ᶜ.Finite
  exists_ne_zero : ∀ y : A, y ≠ 0 → ∃ z ∈ U.Ω, x z y ≠ 0
  hData27 : ∀ y : A, U.IsRegularFunction fun z => x z y
  finite_zero_set_of_ne_zero : ∀ h, U.IsRegularFunction h → (∃ z ∈ U.Ω, h z ≠ 0) → {z ∈ U.Ω | h z = 0}.Finite

private theorem preconnected_of_holomorphic_binary {n : ℕ} {U : BranchedDomain Y n}
    (H : ∀ h : Y → ℂ, U.IsRegularAlong h → (∀ z, h z = 0 ∨ h z = 1) → (∀ z ∈ U.Ω, h z = 0) ∨ ∀ z ∈ U.Ω, h z = 1) :
    IsPreconnected U.Ω := by
  classical
  intro U₁ U₂ hU₁ hU₂ hsub ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
  by_contra hNonzero
  have hIndicator8 : U.IsRegularAlong fun z => if z ∈ U₁ then 1 else 0 := by
    intro O σ hσ ξ hξ
    have hcont : ContinuousAt σ ξ := hσ.2.1.continuousAt (hσ.1.mem_nhds hξ)
    have key : ∀ᶠ η in 𝓝 ξ, (σ η ∈ U₁ ↔ σ ξ ∈ U₁) := by
      rcases hsub (hσ.2.2 ξ hξ).1 with h | h
      · filter_upwards [hcont.preimage_mem_nhds (hU₁.mem_nhds h)] with η hη using iff_of_true hη h
      · filter_upwards [hcont.preimage_mem_nhds (hU₂.mem_nhds h), hσ.1.mem_nhds hξ] with η hη hO
        exact iff_of_false (fun h' => hNonzero ⟨σ η, (hσ.2.2 η hO).1, h', hη⟩) fun h' => hNonzero ⟨σ ξ, (hσ.2.2 ξ hξ).1, h', h⟩
    refine ((differentiableAt_const (if σ ξ ∈ U₁ then (1 : ℂ) else 0)).congr_of_eventuallyEq
      (key.mono fun η hη => ?_)).differentiableWithinAt
    simp only [Function.comp, hη]
  rcases H _ hIndicator8 (fun z => by split_ifs <;> simp) with h | h
  · simpa [h₁] using h z₁ hz₁
  · have n : z₂ ∉ U₁ := fun h' => hNonzero ⟨z₂, hz₂, h', h₂⟩
    simpa [n] using h z₂ hz₂

private theorem exists_local_weighted_bound {U : BranchedDomain Y 1} {h : Y → ℂ} (hh : U.IsRegularFunction h) : ∃ a : ℕ, ∀ β : ℂ, ∃ M : ℝ,
    ∀ z ∈ U.Ω, U.p z 0 ∈ ball β 1 → ‖MvPolynomial.eval (U.p z) U.Δ ^ a * h z‖ ≤ M := by
  obtain ⟨a, C, hC, H⟩ := (ChartCover2.regular_bound_eventually hh).exists
  refine ⟨a, fun β => ⟨C * (1 + (‖β‖ + 1) ^ 2) ^ (a * (U.Δ.totalDegree + 1)), fun z hz hβ => ?_⟩⟩
  have hn : ‖U.p z 0‖ ≤ ‖β‖ + 1 := (norm_lt_of_mem_ball hβ).le
  have hq : normSq2 (U.p z) ≤ (‖β‖ + 1) ^ 2 := by
    rw [normSq2, Fin.sum_univ_one]
    gcongr
  have h0 := ChartCover2.sum_norm_sq_nonneg19 (U.p z)
  rw [norm_mul, norm_pow]
  refine (H z hz).trans ?_
  gcongr

theorem exists_connected_evaluation_cover (E : FieldArithmeticInputs) {γ : ℕ} (hA : HasGapCount A γ) (hc : IsIntegrallyClosed A) :
    ∃ (k : ℕ) (φ : A) (b : Fin k → A) (U : BranchedDomain (ℂ × ℂ) 1) (x : ℂ × ℂ → A →ₐ[ℂ] ℂ),
      φ.1.order < 0 ∧ IsPolyBasis φ b ∧ IsEvaluationCover φ U x := by
  obtain ⟨k, hk, hγ⟩ : ∃ k, 0 < k ∧ 2 * γ ≤ k := ⟨2 * γ + 1, by omega, by omega⟩
  obtain ⟨hj, -⟩ := E.coordinates3.2 A γ hA
  obtain ⟨φ, hφA, hφ⟩ := hj k hγ
  obtain ⟨f, hfA, hf⟩ := hj (k + 1) (by omega)
  lift φ to A using hφA
  lift f to A using hfA
  obtain ⟨⟨b, hb⟩, ⟨c, hc0, -⟩, hfin, hF⟩ := E.equationData A γ k φ f hA hk hφ hf
  let u : WeightedPlaneAndMonicCoefficients k 0 := (c, fun i => i.elim0)
  obtain ⟨Δ, x, hDelta, -, hx, hinj, hxSpec⟩ := E.latticeData2 A γ k 0 φ f u hA hk hφ hf hc0 hc
  have H := isChart_of_basis_and_points E.equationData hA hk hφ hf (u := u) hc0 hb hx
  have hsep := (hF 0 u hc0).1
  have hNonzero : ∀ y : A, y ≠ 0 → ∃ z ∈ u.separableRootLocus univ, x z y ≠ 0 := fun y hy => by
    by_contra! h
    exact hy (hinj y h)
  have hxi : InjOn x (u.separableRootLocus univ) := fun z hz z' hz' e =>
    Prod.ext (by rw [← (hx z hz).1, ← (hx z' hz').1, e]) (by rw [← (hx z hz).2, ← (hx z' hz').2, e])
  refine ⟨k, φ, b, planeCurvePropagation u Δ, x, by rw [hφ.order_eq_neg]; omega, hb, ⟨hDelta, ?_, ?_⟩, fun z hz => (hx z hz).1, hxi, ?_, hNonzero,
    fun y => ((hxSpec _).1 ⟨y, fun _ _ => rfl⟩).1, fun h hh ⟨z₀, hz₀, h₀⟩ => ?_⟩
  · obtain ⟨z, hz, -⟩ := hNonzero 1 one_ne_zero
    exact ⟨z, hz⟩
  · refine preconnected_of_holomorphic_binary fun h hIndicator8 hOneOrZero => ?_
    have hle : ∀ z, ‖h z‖ ≤ 1 := fun z => by rcases hOneOrZero z with e | e <;> simp [e]
    obtain ⟨e, he⟩ := (hxSpec h).2 ⟨⟨hIndicator8, 0, 1, fun z _ => by simpa using hle z⟩,
      fun β => ⟨1, one_pos, 1, fun z _ => hle z⟩⟩
    have hee : e * (e - 1) = 0 := hinj _ fun z hz => by
      rw [map_mul, map_sub, map_one, ← he z hz]
      rcases hOneOrZero z with e | e <;> simp [e]
    refine (mul_eq_zero.1 hee).imp (fun h0 z hz => ?_) fun h1 z hz => ?_
    · rw [he z hz, h0, map_zero]
    · rw [he z hz, sub_eq_zero.1 h1, map_one]
  · refine ((eventually_cofinite.1 hsep).biUnion fun T _ => hfin T).subset fun w hw => ?_
    exact mem_biUnion (x := w φ) (fun hs => hw ⟨_, H.point_mem_and_chart_eq hs⟩) rfl
  · obtain ⟨a, ha⟩ := exists_local_weighted_bound hh
    obtain ⟨y, hy⟩ := (hxSpec fun z => MvPolynomial.eval ((planeCurvePropagation u Δ).p z) Δ ^ a * h z).2
      ⟨ChartCover2.regular_mul2 (ChartCover2.regular_pow (ChartCover2.regular_eval_proj Δ) a) hh, fun β =>
        (ha β).elim fun M hM => ⟨1, one_pos, M, fun z hz => hM z ⟨mem_univ _, hz.2⟩ hz.1⟩⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact mul_ne_zero (pow_ne_zero a (hDelta.2.1 z₀ hz₀)) h₀ ((hy z₀ hz₀).trans (map_zero _))
    refine Finite.of_finite_image (f := x) ((finite_zero_set_of_ne_zero hb hfin y hy0).subset ?_) (hxi.mono fun z hz => hz.1)
    rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩
    exact (hy z hz).symm.trans (by rw [h0, mul_zero])

end ArithmeticCore.MilnorWood2.FiltrationDifferentials.DifferentialNormInvariance
