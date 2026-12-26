/- Reading edition
Establishes that proportional complex vectors have equal coordinate ratios and matching
nonzero patterns, then uses proportionality under a field automorphism to lift maps to
complex linear matrices.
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
import P.AdditionalResults.P.PeriodicAnalyticQuotientDependence
import P.AdditionalResults.S.SectionQuotientsAndCompactRepresentatives
import P.AdditionalResults.C.ComplexLinearLiftsFromRatioRelations
import P.AdditionalResults.F.FiniteFieldDataForGeometricPoints

namespace diagonalEqualizer.FixingAutomorphisms

open ThetaFunctions ThetaFunctions.B.G
open AbelianVarietyArithmetic Hypotheses Filter Topology Matrix CategoryTheory AlgebraicGeometry
open Model4 (IsProportional)
variable {K : ComplexSubfield} {A : AbelianVariety3 K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type} [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ CoordinateFamily A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : CoordinateFamily A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem div_eq_div_of_proportional {x y : ι → ℂ} (h : IsProportional x y) (i j : ι) : x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem ne_zero_iff_of_proportional2 {x y : ι → ℂ} (h : IsProportional x y) (j : ι) : x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem exists_polynomial_relation2 (k : IsNormalizedExponential t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : Coordinates5.CoordinateRankEmbedding π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : CoordinateFamily A σ, ⊤ ≤ Q.schemeHom ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r => ev Q.schemeHom V (t r)) P = 0 := by
  classical
  have hMulVecDiff : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have hCompDiff : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp hMulVecDiff) i
  have hCompAnalytic : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    Transcendence.K.analyticOnNhd_of_differentiableOn2 isOpen_univ (hCompDiff i).differentiableOn a trivial
  obtain ⟨C, hC, hCBound⟩ := exists_compact_reps_of_span_eq_top s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).schemeHom V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).schemeHom V (t r)) P = 0 := fun p => by
    refine exists_relation_of_cocompact_periods (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact analytic_quotient_of_div (hCompAnalytic p.1) (hCompAnalytic p.2)
      | some r => exact analytic_quotient_section_eval k (t r)
    · obtain ⟨y, hy, m⟩ := hCBound z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, div_eq_div_of_proportional b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, div_eq_div_of_proportional b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none => exact (hCompAnalytic i z).continuousAt.div (hCompAnalytic j z).continuousAt ((ne_zero_iff_of_proportional2 b j).1 n)
  | some r => exact ((k.holomorphic V (t r)).2.differentiableAt ((k.holomorphic V (t r)).1.mem_nhds hQ)).continuousAt

theorem exists_matrix_of_proportional_images (k : IsNormalizedExponential t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : Coordinates5.CoordinateRankEmbedding π f)
    (e' : Coordinates5.CoordinateRankEmbedding π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ} (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → IsProportional (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, CoordinateFamily.map A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := exists_polynomial_relation2 k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ := exists_matrix_lift_of_ratio_relation e' (m.comp (κ.comp ((CoordinateFamily.map A _ c').comp u)))
    (τ := fun z r => ev (u z).schemeHom V (t r)) (analyticAt_pi_iff.2 fun j =>
      Transcendence.K.analyticOnNhd_of_differentiableOn2 (k.holomorphic V (t j)).1 (k.holomorphic V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.holomorphic V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := ComplexUniformization.top_le_preimage_and_ev_spec_map hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.jet_block_map_eq_top (κ (CoordinateFamily.map A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (ne_zero_iff_of_proportional2 p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (CoordinateFamily.map A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (div_eq_div_of_proportional p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : CoordinateFamily.map A _ c' (u x) = Q := by
    rw [← hx, map_map_of_comp_eq2 (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply CoordinateFamily.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.schemeHom = _
    simp
  rw [← this]
  rfl

end diagonalEqualizer.FixingAutomorphisms
