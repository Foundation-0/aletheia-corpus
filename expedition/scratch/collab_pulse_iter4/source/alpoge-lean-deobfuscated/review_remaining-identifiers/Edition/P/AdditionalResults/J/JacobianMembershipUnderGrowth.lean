/- Reading edition
Shows a Jacobian-scaled element lies in a target submodule under growth-function
hypotheses, proves invariance of Cartier operators and growth conditions under reindexing,
and assembles a local chart retraction.
-/

import P.AdditionalResults.R.ResidueJacobianLiftingCriterion
import P.AdditionalResults.R.ResidueMultiplierForwardStep
set_option autoImplicit false

namespace UniformBounds2.LocalChartRetraction
open IntermediateField Set DerivationHeights.Frame2.J BoundContext Submodule Filter UniformBounds2.ValuationDescent2.ForwardStep
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan base_scale_input)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)

theorem jacobian_mul_mem_of_growthFunction {W : ValuationFamily Qbar} (red : IntegralChangeOfBasis W) {S σ : Type} [Field S] [Algebra Qbar S] [boundedStrip Qbar S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation Qbar S S}
    (f : TranscendenceBasisWithDualDerivations w Δ) {A : S} {n r : ℕ} {G H N : Submodule Qbar S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (hGrowth46 : DerivationHeights.ModPReduction.Good W w n G {r} (fun _ => H) U)
    (z : map_log_jacobian_det Δ h ≠ 0) (n0 : 0 < n) (hRMod : r % n = 1 % n) {P : MvPolynomial σ Qbar} {γ : σ →₀ ℕ} (hγ : γ ∈ P.support) (a : (A * ∏ j, h j) ^ n ∈ G)
    (b : (A * ∏ j, h j) ^ r * MvPolynomial.aeval h P / (∏ i, h i ^ (γ i + 1)) * map_log_jacobian_det Δ h ∈ H) : A * map_log_jacobian_det Δ h ∈ N := by
  have h0 : ∀ i, h i ≠ 0 := fun i e => z (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _))
  obtain ⟨c, c1, b⟩ : ∃ c : (σ →₀ ℕ) → Qbar, c γ = 1 ∧ (A * ∏ j, h j) ^ r * (∑ α ∈ P.support, algebraMap Qbar S (c α) * ∏ i, h i ^ α i) *
      (∏ i, (h i)⁻¹ ^ (γ i + 1)) * map_log_jacobian_det Δ h ∈ H := by
    refine ⟨fun α => (P.coeff γ)⁻¹ * P.coeff α, inv_mul_cancel₀ (MvPolynomial.mem_support_iff.1 hγ), ?_⟩
    convert H.smul_mem (P.coeff γ)⁻¹ b using 1
    simp only [map_mul, mul_assoc (algebraMap Qbar S _), ← Finset.mul_sum, inv_pow, Finset.prod_inv_distrib]
    rw [Algebra.smul_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    ring
  have : boundedStrip Qbar Qbar := hFlatRep (fg_top_iff.2 inferInstance)
  obtain ⟨hAdjPairs, -, hAddTwo, hRest⟩ := DerivationHeights.ModPReduction.reductionAxioms_holds W red Qbar S
  have e0 : ∃ᶠ p in primesAtTop, p.Prime ∧ p ≡ 1 [MOD n] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one n0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in primesAtTop, r ≤ p ∧ P.totalDegree < p := mem_inf_of_left ((eventually_ge_atTop _).and (eventually_gt_atTop _))
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨l, l'⟩, ⟨o⟩, _, _⟩, ⟨hDefinable, hScalars⟩, ⟨hEvalNeg, hTensor⟩, ⟨m1, hRhoInv, hCanonHeight⟩, hMul, hStep⟩ := (e0.and_eventually ((e1.and hAdjPairs).and (((hAddTwo {A * map_log_jacobian_det Δ h} (finite_singleton _)).and
    (hRest _ N (fg_span_singleton (A * map_log_jacobian_det Δ h)) fN).1).and ((((DerivationHeights.ModPReduction.residue_degree_trace_compat W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (finiteDimensional_and_separable_over_adjoin f).1, (finiteDimensional_and_separable_over_adjoin f).2⟩).and hGrowth46).and
      (((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (map_log_jacobian_det Δ h)⁻¹))).and
        ((eventually_all.2 fun j => red.mem S (h j)⁻¹).and ((eventually_all_finset P.support).2 fun α _ => red.mem S (algebraMap Qbar S (c α))))))))).exists
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l).1 (Nat.ModEq.trans hRMod p1.symm)
  replace hj : p = n * j + r := by omega
  obtain ⟨D, fr, d⟩ := hEvalNeg
  obtain ⟨C, cc⟩ := DerivationHeights.Frame2.exists_cartier_operator _ _ _ σ _ D pp fr
  have J : LevelFunction (limitForm _) (map_log_jacobian_det Δ h) (base_scale_input D (residueImage2 (W S p) ∘ h)) := LevelFunction.det fun a b => (level_reduce_of_mem (d a _ (hRhoInv b)).1).imp fun _ q => q.trans (d a _ (hRhoInv b)).2.symm
  have T : LevelFunction (limitForm _) (∏ i, h i) (∏ i, (residueImage2 (W S p) ∘ h) i) := LevelFunction.abelianProd fun i => level_reduce_of_mem (hRhoInv i)
  have I : LevelFunction (limitForm _) (∏ i, (h i)⁻¹ ^ (γ i + 1)) (∏ i, residueImage2 (W S p) (h i)⁻¹ ^ (γ i + 1)) := LevelFunction.abelianProd fun i => (level_reduce_of_mem (hMul i)).pow _
  have Y : LevelFunction (limitForm (W S p)) (∑ α ∈ P.support, algebraMap Qbar S (c α) * ∏ i, h i ^ α i)
      (∑ α ∈ P.support, algebraMap (upperThreshold (W Qbar p)) _ (residueImage2 (W Qbar p) (c α)) * ∏ i, (residueImage2 (W S p) ∘ h) i ^ α i) := by
    rw [← Finset.sum_attach, ← Finset.sum_attach P.support]
    exact Finset.sum_hom_rel (r := LevelFunction (limitForm (W S p))) ⟨zero_mem _, map_zero _⟩ fun α _ _ => LevelFunction.add
      (LevelFunction.mul ((level_reduce_of_mem (hStep _ α.2)).imp fun _ q => q.trans (o.bounded_of_le9.2 _).symm) (LevelFunction.abelianProd fun i => (level_reduce_of_mem (hRhoInv i)).pow _))
  have hJMul := J.mul (level_reduce_of_mem hCanonHeight)
  rw [mul_inv_cancel₀ z] at hJMul
  obtain ⟨C', c', e⟩ := DerivationHeights.Frame2.segre_closed_of_polynomial_maps _ _ _ σ _ D pp fr C _ cc (left_ne_zero_of_mul_eq_one (hJMul.2.symm.trans (map_one _)))
  have bounded_of_le9 : ∀ (X : Submodule Qbar S) a b, a ∈ X → LevelFunction (limitForm _) a b → b ∈ residueImageSpan (W Qbar p) (W S p) X := fun X a b m q => subset_span ⟨a, m, reduce_eq_of_level q⟩
  have x := hTensor C cc j _ (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (bounded_of_le9 _ _ _ a (((level_reduce_of_mem m1).mul T).pow n)) j)
    (bounded_of_le9 _ _ _ b ((((((level_reduce_of_mem m1).mul T).pow r).mul Y).mul I).mul J)))
  have := Fact.mk pp
  have y := mono (k := upperThreshold (W Qbar p)) (fun c => surjective_frobenius _ p c) c'.lin c'.mon pp.pos (u' := fun i => residueImage2 (W S p) (h i)⁻¹) (fun i => by
      have := (level_reduce_of_mem (hRhoInv i)).mul (level_reduce_of_mem (hMul i))
      rw [mul_inv_cancel₀ (h0 i)] at this
      exact this.2.symm.trans (map_one _)) (fun α => residueImage2 (W Qbar p) (c α)) hγ ((congrArg _ c1).trans (reduce_eq_of_level LevelFunction.one2))
    fun α hα i => ((MvPolynomial.monomial_le_degreeOf i hα).trans (MvPolynomial.degreeOf_le_totalDegree _ _)).trans_lt l'
  rw [show ∀ a T Y I J : upperThreshold (W S p), ((a * T) ^ n) ^ j * ((a * T) ^ r * Y * I * J) = a ^ (n * j + r) * (T ^ (n * j + r) * Y * I) * J from fun _ _ _ _ _ => by ring,
    ← hj, e, c'.lin, y, mul_one, ← reduce_eq_of_level ((level_reduce_of_mem m1).mul J)] at x
  exact hScalars.2.2 (hDefinable.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem isCartierOperator_comp_equiv {S σ σ' : Type} [Field S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {p : ℕ} {u : σ → S} {C : S →+ S}
    (c : IsCartierOperator2 p u C) : IsCartierOperator2 p (u ∘ ε) C := ⟨fun g => exists_pow_expansion_comp_equiv ε (c.gen g), c.lin, prod_X_pow_eq_monomial2 ε c.mon⟩
theorem growthFunction_of_comp_equiv {W : ValuationFamily Qbar} {S σ σ' : Type} [Field S] [Algebra Qbar S] [boundedStrip Qbar S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {w : σ → S}
    {n : ℕ} {G : Submodule Qbar S} {I : Finset ℕ} {H : ℕ → Submodule Qbar S} {U : Set S} (hGrowth46 : DerivationHeights.ModPReduction.Good W (w ∘ ε) n G I H U) : DerivationHeights.ModPReduction.Good W w n G I H U := by
  refine Eventually.mono hGrowth46 ?_
  intro p h _ C c
  exact h C (isCartierOperator_comp_equiv (u := residueImage2 (W S p) ∘ w) ε c)

theorem residue_lift_criterion_of_frame_axioms (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (lim : UniformBounds2.ExistsGrowthSubmodule) (hres : UniformBounds2.ModPReductionGrowth) : ResidueJacobianLifting := by
  intro L S σ σ' _ _ _ _ _ _ _ _ O φ i ε u E w Δ hWDelta lo cs f hCoordWeight un hw f' v P A n r g η z n0 hRMod γ hγ hg hη
  obtain ⟨W, red⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  have := hFlatRep f.fg
  have := hFlatRep f'.fg
  obtain ⟨M, hMSpec, hGrowth46, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, hDSpec, -⟩ := hAdaptedBasisProps Qbar L f.fg σ O u i hCoordWeight
  have hSpanMul : ∀ a b, a * b ∈ O → ∀ b' ∈ span Qbar {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have hMulMem : ∀ m ∈ M, u i * m ∈ O := fun m q => exists_prime_valuation_of_not_integral hLocalJacobian f d hCoordWeight un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', of_mem_span ⟨u, hDSpec, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := commutant_bound_of_pow_sub cs hMSpec hMulMem
  have hRes := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M hCoordWeight un hWDelta lo cs hw hMSpec
      (fun b q => one_mul b ▸ hSpanMul 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (hSpanMul _ _ hη.1 a p) (hMulMem a' p')) hGrowth46
  obtain ⟨m, q, e⟩ := (hN _).1 (jacobian_mul_mem_of_growthFunction (A := A) (h := v) (U := endoRange φ ((u i * ·) '' M)) (G := span Qbar (endoRange φ (span Qbar {g} : Submodule Qbar L)))
    (H := span Qbar (endoRange φ ((u i * ·) '' (span Qbar {η} : Submodule Qbar L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, hMulMem m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (growthFunction_of_comp_equiv ε hRes) z n0 hRMod hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  exact ⟨m, e, fun U hUMem a β hBeta x y => l U hUMem a β hBeta (.inr ⟨of_mem_span x hUMem.2, of_mem_span y hUMem.2⟩) m q⟩

theorem energy (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (log : UniformBounds2.JacobianOrPowerRatioBasis) (lim : UniformBounds2.ExistsGrowthSubmodule) (hres : UniformBounds2.ModPReductionGrowth) : UniformBounds2.ReductionOfTaggedSpaces :=
  retraction_for_local_charts_proof hDualDerivations hLocalJacobian rel log (residue_lift_criterion_of_frame_axioms hAdaptedBasisProps hLocalJacobian lim hres)
end UniformBounds2.LocalChartRetraction
