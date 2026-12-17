/- Reading edition
Shows that section evaluations along a normalized exponential admit local analytic
quotient representations and constructs compact representatives for translations by a
spanning additive subgroup.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.B.BaseChangeMorphismTransport
import P.AdditionalResults.B.BaseChangeAndAlgebraicMatrices
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.L.LocalAnalyticQuotientPredicate
import P.AdditionalResults.A.AnalyticityFromComplexLineDerivatives

namespace ThetaFunctions.B.G

open AbelianVarietyArithmetic Hypotheses Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : ComplexSubfield} {A : AbelianVariety3 K} {σ : K →+* ℂ} {V : A.X.left.Opens}

open TorsionInertia ComplexUniformization in
theorem exists_ball_section_quotient {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ CoordinateFamily A σ} (k : IsNormalizedExponential t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).schemeHom ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).schemeHom ⁻¹ᵁ V ∧ p z = q z * ev (u z).schemeHom V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).schemeHom (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := exists_open_of_affine_open_immersion (S := R) θ
  obtain ⟨r, hRNe7, hr⟩ := Metric.isOpen_iff.1 (k.holomorphic U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) := ⟨(exists_factorization_of_range_subset (R := R) θ (u a).schemeHom (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self hRNe7) (Set.mem_univ x)))).choose⟩
  choose! Z hDataZ using fun z (m : z ∈ Metric.ball a r) => exists_factorization_of_range_subset (R := R) θ (u z).schemeHom (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have hAnalytic : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((Transcendence.K.analyticOnNhd_of_differentiableOn2 (k.holomorphic U s').1 (k.holomorphic U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [hDataZ z m]
        exact (top_le_preimage_and_ev_spec_map h₁ _).2 s'
  refine ⟨r, hRNe7, fun b m v => ?_⟩
  obtain ⟨f, g, hfg, e⟩ := exists_local_fraction_for_section (S := R) θ (z₀ := Z b) (hDataZ b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨hAnalytic g z n, hAnalytic f z n, fun q => hfg
    ((hAnalytic f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [hDataZ z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem analytic_quotient_section_eval {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ CoordinateFamily A σ} (k : IsNormalizedExponential t u)
    (s : Γ(A.X.left, V)) : IsLocallyAnalyticQuotient fun z => ev (u z).schemeHom V s := by
  choose r hRNe7 h using exists_ball_section_quotient k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).schemeHom ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a), ⊤ ≤ (u b).schemeHom ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (hRNe7 a))
  have c : closure {z | ⊤ ≤ (u z).schemeHom ⁻¹ᵁ V} = Set.univ := IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, hRNe7 a, fun z q => by
      obtain ⟨b, hStep63, hNormSub3⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b hStep63 hNormSub3
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, hStep63, hNormSub3⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b hStep63 hNormSub3
  have := e a (Metric.mem_ball_self (hRNe7 a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (hRNe7 a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem exists_compact_reps_of_span_eq_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end ThetaFunctions.B.G
