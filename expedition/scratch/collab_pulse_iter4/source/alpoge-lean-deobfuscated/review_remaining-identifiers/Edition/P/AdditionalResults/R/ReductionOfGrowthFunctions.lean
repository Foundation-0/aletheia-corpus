/- Reading edition
Shows growth-function bounds for submodules descend through a local residue map at a
distinguished uniformizing coordinate, yielding a uniform dimension witness bound.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts
import P.AdditionalResults.R.ResidueReductionModPrimes
import P.AdditionalResults.R.ResidueBasisTraceCompatibility
import P.AdditionalResults.C.CartierOperatorFrameReduction
import P.AdditionalResults.V.ValuationAdaptedBasisProperties
import P.AdditionalResults.P.PrimeValuationsAndPolynomialDegreeBounds
import P.AdditionalResults.S.SeparableRootReductionModPrimes
import P.AdditionalResults.P.PrimitiveElementIntegrality

set_option autoImplicit false
namespace UniformBounds2.AdaptedBasisBounds
open IntermediateField Submodule Set Filter Comparison6
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis Good reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

theorem prob [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {u : σ → L} {i : σ} (d : IsValuationAdaptedBasis k O u i) :
    pairConsistencyIndicator u (MvPolynomial.X i : MvPolynomial σ k) O := by
  have le : ∀ a : MvPolynomial σ k, O.valuation (MvPolynomial.aeval u a) ≤ 1 := fun a =>
    (O.valuation_le_one_iff _).2 (aeval_mem (algebraMap_mem_center d) (mem_hom_iff_intertwines d) a)
  refine ⟨le, by rw [MvPolynomial.aeval_X]; exact d.2.1, fun a n => ?_⟩
  obtain ⟨Q, P, rfl⟩ := AdaptedBasisBounds.split i a
  have h : O.valuation (MvPolynomial.aeval u (MvPolynomial.rename Subtype.val P)) = 1 := by
    rw [MvPolynomial.aeval_rename]
    exact scaleParameter d P fun z => n (by rw [z, map_zero, add_zero]; exact dvd_mul_right _ _)
  rw [map_add, ← h]
  refine O.valuation.map_add_eq_of_lt_right (LT.lt.trans_eq ?_ h.symm)
  rw [map_mul, map_mul, MvPolynomial.aeval_X]
  exact (mul_le_of_le_one_right' (le Q)).trans_lt d.2.1

theorem eventuallyMultiplicative_reduceInteger {W : ValuationFamily k} (R : IntegralChangeOfBasis W) (L : Type) [Field L] [Algebra k L] [boundedStrip k L] : EventuallyMultiplicative primesAtTop fun p => residueImage2 (W L p) :=
  ⟨fun _ => reduce_zero3, fun _ => reduce_one3, fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => reduce_add4 h.1 h.2,
    fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => reduce_mul4 h.1 h.2⟩

theorem isGrowthFunction_span_image [CharZero k] [Algebra.IsAlgebraic ℚ k] (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (derivation_eq_zero_of_algebraic_image : UniformBounds2.LocalSeparationAndMonogenicity) {W : ValuationFamily k} (R : IntegralChangeOfBasis W) [g : boundedStrip k L] [Fintype σ] [DecidableEq σ]
    (u : σ → L) (s r : ℕ) (G H : Submodule k L) (hGFg : G.FG) (hHFg : H.FG) (S : Type) [Field S] [Algebra k S] [boundedStrip k S] (O : ValuationSubring L) (i : σ)
    (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule k L) (d : IsValuationAdaptedBasis k O u i) (un : IsValuationUniformizer O (u i)) (hLocalHom2 : IsLocalHom φ)
    (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) (hw : ∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) (hMFg : M.FG) (mG : ∀ g ∈ G, g ∈ O)
    (hMulMemO : ∀ g ∈ H ⊔ M, u i * g ∈ O) (hGrowth50 : DerivationHeights.ModPReduction.Good W u s G {r} (fun _ => H) M) :
    DerivationHeights.ModPReduction.Good W w s (span k (endoRange φ G)) {r} (fun _ => span k (endoRange φ ((u i * ·) '' H))) (endoRange φ ((u i * ·) '' M)) := by
  obtain rfl : w = fun j => φ ⟨u j.1, mem_hom_iff_intertwines d j.1⟩ := funext fun j => (hw j).2.symm
  have : boundedStrip k k := { fg := fg_top_iff.2 inferInstance, reg := fun a _ => ⟨a, rfl⟩ }
  have : boundedStrip k (adjoin k (range u)) := DerivationHeights.ModPReduction.ResidueBasis.regular_adjoin u
  obtain ⟨⟨D, f, -⟩, -⟩ := hDualDerivations k L g.fg σ u d.1
  have := fg_top_iff.1 g.fg
  have := d.1.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) L
  have fr : Frame2 (k := k) u D := ⟨f.dual, d.1.1, Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
  obtain ⟨θ, χ, top, hThetaSpec⟩ := (derivation_eq_zero_of_algebraic_image k L g.fg σ O u i d).2 un
  obtain ⟨t0, t1, t2, hTSpec⟩ := integral_generator_properties O θ χ hThetaSpec.1 hThetaSpec.2.1 hThetaSpec.2.2.1 hThetaSpec.2.2.2 top
  have hMinpoly := eq_monicPoly_coeff (minpoly.monic (A := adjoin k (range u)) (x := θ) ⟨χ, hThetaSpec.1, hThetaSpec.2.1⟩)
  obtain ⟨n₁, g₁, a₁, e₁, rfl, i₁⟩ := gen φ hc hGFg 1 fun g m => (one_mul g).symm ▸ mG g m
  obtain ⟨n₂, g₂, a₂, e₂, rfl, i₂⟩ := gen φ hc hHFg (u i) fun g m => hMulMemO g (mem_sup_left m)
  obtain ⟨n₃, g₃, a₃, e₃, rfl, i₃⟩ := gen φ hc hMFg (u i) fun g m => hMulMemO g (mem_sup_right m)
  simp only [one_mul, image_id'] at i₁
  have hIndep := reduction_main φ hc (eventuallyMultiplicative_reduceInteger R L) (eventuallyMultiplicative_reduceInteger R S) (fun j => ⟨u j, mem_hom_iff_intertwines d j⟩) (range (algebraMap (adjoin k (range u)) L))
    (fun l : Fin (minpoly (adjoin k (range u)) θ).natDegree => ⟨_, t1 l⟩) ⟨θ, t0⟩ (fun l => ⟨_, rfl⟩) (by
      rintro _ ⟨a, rfl⟩ o
      obtain ⟨P, Q, -, e, q⟩ := exists_fraction_avoiding_regular_primes d.1.1 a.2
      exact ⟨P, Q, (prob d).2.2 Q (q _ O MvPolynomial.X_prime (prob d) o), e⟩)
    ((aeval_monicPoly _ θ).symm.trans ((congrArg _ hMinpoly.symm).trans (minpoly.aeval _ _)))
    ((congrArg O.valuation ((aeval_derivative_monicPoly _ θ).symm.trans (congrArg (fun q => Polynomial.aeval θ (Polynomial.derivative q)) hMinpoly.symm))).trans t2) hTSpec
    (Sum.elim a₁ (Sum.elim a₂ a₃))
  have z : φ ⟨u i, mem_hom_iff_intertwines d i⟩ = 0 := by_contra fun n =>
    d.2.1.ne ((O.valuation_eq_one_iff _).1 (hLocalHom2.map_nonunit _ (Ne.isUnit n)))
  unfold endoRange
  rw [← i₁, ← i₂, ← i₃, span_eq, span_eq]
  have hBoundL := reductionAxioms_holds W R k L
  have hBoundS := reductionAxioms_holds W R k S
  filter_upwards [hGrowth50, hIndep, hBoundL.1, (reductionAxioms_holds W R (adjoin k (range u)) L).1, R.ind (adjoin k (range u)) L _ _ (linearIndependent_pow θ),
    (residue_degree_trace_compat W R L L).2 σ u D fr, hBoundL.2.2.1 _ (finite_range g₁), hBoundL.2.2.1 _ (finite_range g₂), hBoundL.2.2.1 _ (finite_range g₃),
    hBoundS.2.2.1 _ (finite_range (φ ∘ a₁)), hBoundS.2.2.1 _ (finite_range (φ ∘ a₂)), hBoundS.2.2.1 _ (finite_range (φ ∘ a₃)),
    (mem_inf_of_right (mem_principal_self _) : {p : ℕ | p.Prime} ∈ primesAtTop), R.mem L θ, eventually_all.2 fun l => (eventuallyMultiplicative_reduceInteger R L).mul (u i) (g₂ l),
    eventually_all.2 fun l => (eventuallyMultiplicative_reduceInteger R L).mul (u i) (g₃ l)] with p hGrowth50 hIndep ⟨⟨o⟩, ch, pf⟩ ⟨⟨o'⟩, _⟩ li hShiftedCoeffMem b₁ b₂ b₃ c₁ c₂ c₃ hp hpLarge3 m₂ m₃ hThird15 C' hC' j r' hr' e y hy
  obtain ⟨D', fr', -⟩ := hShiftedCoeffMem
  obtain ⟨C, hC⟩ := DerivationHeights.Frame2.exists_cartier_operator p (upperThreshold (W k p)) _ σ _ D' hp fr'
  obtain ⟨B, hBasis, cs, hCs, mu, ge⟩ := hIndep (upperThreshold (W k p)) hp (fun c => ⟨residueImage2 _ c, reduce_algebraMap2 c, reduce_algebraMap2 c⟩) fr'.ind
    (algebraMap (upperThreshold (W (adjoin k (range u)) p)) (upperThreshold (W L p))).fieldRange (fun c => by
      obtain ⟨c, -, rfl⟩ := reduce_surjective2 c
      exact ⟨residueImage2 _ (algebraMap k _ c), (reduce_algebraMap2 _).symm.trans (reduce_algebraMap2 c)⟩)
    (fun j => ⟨residueImage2 _ ⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩, (reduce_algebraMap2 _).symm⟩) fun b m q l => by
      choose b' hb using m
      rw [← hb l, Fintype.linearIndependent_iff.1 li b' (Eq.trans (Finset.sum_congr rfl fun l _ => by
        rw [Algebra.smul_def, hb l, Function.comp_apply, reduce_pow3 hpLarge3]) q) l, map_zero]
  have t : residueImage2 (W L p) (u i) ≠ 0 := fr'.ind.ne_zero i
  have hCongrBound := mul_cartier_div_mem (U := fun j => (residueImage2 (W L p) (u j), residueImage2 (W S p) (φ ⟨u j, mem_hom_iff_intertwines d j⟩))) hp.pos hC.lin hC.mon hC'.lin hC'.mon t
    ((congrArg _ z).trans reduce_zero3) mu ge
  rw [c₁.1, c₂.1, ← range_comp, ← range_comp] at hy
  have la := map_span_pow_mul_mem_span (F := upperThreshold (W k p)) hBasis cs t hCongrBound (a := residueImage2 (W L p) ∘ g₁) (b := residueImage2 (W L p) ∘ g₂) (d := residueImage2 (W L p) ∘ g₃) (d' := residueImage2 (W S p) ∘ φ ∘ a₃)
    (fun l => by
      have q := hCs (.inl l)
      rw [Sum.elim_inl, e₁, one_mul] at q
      rw [one_mul]
      exact q) (fun l => by
      have q := hCs (.inr (.inl l))
      rw [Sum.elim_inr, Sum.elim_inl, e₂, m₂] at q
      exact q) (fun l => by
      have q := hCs (.inr (.inr l))
      rw [Sum.elim_inr, Sum.elim_inr, e₃, m₃] at q
      exact q) j (fun x m => by
      rw [range_comp, range_comp, ← b₁.1, ← b₂.1] at m
      rw [range_comp, ← b₃.1]
      exact subset_span (hGrowth50 C hC j r' hr' e x m)) y hy
  rw [range_comp, ← c₃.1] at la
  obtain ⟨x, m, -, q⟩ := mem_reduceSpan_iff.1 la
  exact ⟨x, m, q⟩

theorem uniform_dimension_witness_bound2 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (derivation_eq_zero_of_algebraic_image : UniformBounds2.LocalSeparationAndMonogenicity) : UniformBounds2.ModPReductionGrowth := by
  intro W R L σ _ _ _ _ _ u s r G H _ hGFg hHFg S _ _ _ O i φ w M d un _ hLocalHom2
  have : Algebra.IsAlgebraic ℚ Coordinates4.Qbar := AlgebraicClosure.isAlgebraic ℚ
  exact isGrowthFunction_span_image hDualDerivations derivation_eq_zero_of_algebraic_image R u s r G H hGFg hHFg S O i φ w M d un hLocalHom2

end UniformBounds2.AdaptedBasisBounds
