/- Reading edition
Shows that products and powers of residue image spans lie in the spans of the corresponding
products and powers. Uses reduction and valuation estimates to bound the residue basis degree.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.R.ResidueMultiplierConstruction
import P.AdditionalResults.R.ReductionOfDeterminantsAndSpans
import P.AdditionalResults.R.ResidueMultiplierForwardStep
set_option autoImplicit false

namespace UniformPoints2.ResidueMultipliers.C
open IntermediateField Set Submodule Filter UniformBounds2
open UniformBounds2.ValuationDescent2.ForwardStep (LevelFunction exists_prime_valuation_of_not_integral commutant_bound_of_pow_sub of_mem_span)
open UniformBounds2.ResidueReductionTransfer (hFlatRep survives nz hMeasB reduced_span_mono)
open DerivationHeights.Frame2 (primesAtTop residueImage2 residueImageSpan Corresponds)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (reduce_of_not_mem2 reduce_zero3 reduce_one3 reduce_mul4 reduce_sub3 mem_reduceSpan_iff)
open Fintype (card)
open Coordinates4 (Qbar)

theorem residueImageSpan_mul_le {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [Corresponds W W'] (U U' : Submodule K K') :
    residueImageSpan W W' U * residueImageSpan W W' U' ≤ residueImageSpan W W' (U * U') := mul_le.2 fun _ a _ b => by
  obtain ⟨g, m, w, rfl⟩ := mem_reduceSpan_iff.1 a
  obtain ⟨g', m', w', rfl⟩ := mem_reduceSpan_iff.1 b
  rw [← reduce_mul4 w w']
  exact hMeasB (Submodule.mul_mem_mul m m')
theorem residueImageSpan_pow_le {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [Corresponds W W'] (U : Submodule K K') (n : ℕ) :
    residueImageSpan W W' U ^ n ≤ residueImageSpan W W' (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le, ← reduce_one3 (W := W')]
    exact hMeasB (Submodule.one_le.1 le_rfl)
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' q le_rfl).trans (residueImageSpan_mul_le W W' _ _)
theorem eventually_lift_common_multiplier {W : ValuationFamily Qbar} (red : IntegralChangeOfBasis W) {S : Type} [Field S] [Algebra Qbar S] [boundedStrip Qbar S] {N : Submodule Qbar S} (fN : N.FG) (T : Finset S) :
    ∀ᶠ p in primesAtTop, ∀ c ≠ 0, c ∈ residueImage2 (W S p) '' N → (∀ y ∈ T, residueImage2 (W S p) y * c ∈ residueImage2 (W S p) '' N) → ∃ h ∈ N, (∀ y ∈ T, y * h ∈ N) ∧ residueImage2 (W S p) h = c := by
  classical
  have : boundedStrip Qbar Qbar := hFlatRep (fg_top_iff.2 inferInstance)
  obtain ⟨P, hP⟩ := exists_linear_map_eq_zero_iff_mem N
  induction T using Finset.induction_on with
  | empty => exact .of_forall fun p c _ ⟨h, m, e⟩ _ => ⟨h, m, fun _ n => (Finset.notMem_empty _ n).elim, e⟩
  | insert y T _ ih =>
    obtain ⟨U, fU, hU⟩ := sub2 fN T
    filter_upwards [ih, DerivationHeights.ModPReduction.Preliminaries12.ratio_scalar_descends red fU (P ∘ₗ LinearMap.mulLeft Qbar y), DerivationHeights.ModPReduction.Preliminaries12.ratio_scalar_descends red ((fN.map (LinearMap.mulLeft Qbar y)).sup fN) P, red.mem S y] with p a b d my c c0 m k
    obtain ⟨h, h1, h2, rfl⟩ := a c c0 m fun y' q => k y' (Finset.mem_insert_of_mem q)
    have w : h ∈ W S p := by_contra fun n => c0 (reduce_of_not_mem2 n)
    obtain ⟨n, n1, hnMem3, hReduceMul⟩ : ∃ n ∈ N, n ∈ W S p ∧ residueImage2 (W S p) n = residueImage2 (W S p) y * residueImage2 (W S p) h := by
      obtain ⟨n, n1, hReduceMul⟩ := k y (Finset.mem_insert_self _ _)
      by_cases o : n ∈ W S p
      · exact ⟨n, n1, o, hReduceMul⟩
      · exact ⟨0, zero_mem _, zero_mem _, reduce_zero3.trans ((reduce_of_not_mem2 o).symm.trans hReduceMul)⟩
    have z := (d (y * h - n) (sub_mem (mem_sup_left ⟨h, h1, rfl⟩) (mem_sup_right n1)) (sub_mem (mul_mem my w) hnMem3)).2 (by rw [reduce_sub3 (mul_mem my w) hnMem3, reduce_mul4 my w, hReduceMul, sub_self])
    rw [map_sub, (hP n).2 n1, sub_zero] at z
    obtain ⟨h', u, z', e⟩ := (b h ((hU h).2 ⟨h1, h2⟩) w).1.2 z
    exact ⟨h', ((hU _).1 u).1, (Finset.forall_mem_insert _ _ _).2 ⟨(hP _).1 z', ((hU _).1 u).2⟩, e⟩

theorem exists_multiplier_of_reduction_growth {W : ValuationFamily Qbar} (red : IntegralChangeOfBasis W) {S σ ι τ : Type} [Field S] [Algebra Qbar S] [boundedStrip Qbar S] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {w : σ → S} {Δ : σ → Derivation Qbar S S} (f : TranscendenceBasisWithDualDerivations w Δ) {t : ι → S} {z : τ → S} {Δ' : ι ⊕ τ → Derivation Qbar S S} (f' : TranscendenceBasisWithDualDerivations (Sum.elim t z) Δ') {s : ℕ} (s0 : 0 < s)
    {G H N : Submodule Qbar S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (hGrowth46 : DerivationHeights.ModPReduction.Good W w s G {s + 1} (fun _ => H) U) {q y : S} (q0 : q ≠ 0) (hyPos : y ≠ 0) (my : y ∈ H)
    (le : span Qbar {q} * (span Qbar (insert 1 (range t)) ^ (card ι * (2 * s)) * span Qbar (insert 1 (range z)) ^ ((card τ + 2) * s)) ≤ G) : ∃ h ≠ 0, h ∈ N ∧ ∀ j, z j * h ∈ N := by
  classical
  have : boundedStrip Qbar Qbar := hFlatRep (fg_top_iff.2 inferInstance)
  have e0 : ∃ᶠ p in primesAtTop, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in primesAtTop, (card τ + 2) * (s + 1) ≤ p := mem_inf_of_left (eventually_ge_atTop _)
  obtain ⟨p, ⟨pp, p1⟩, l, ⟨⟨o⟩, _, _⟩, hRedDeriv, hSlope, hTraceCompat, n1, hyRedNeZero, hLiftMult⟩ := (e0.and_eventually (e1.and ((reductionAxioms_holds W red Qbar S).1.and (((residue_degree_trace_compat W red S S).2 σ w Δ (survives f)).and
    (((residue_degree_trace_compat W red S S).2 _ _ Δ' (survives f')).and (Eventually.and hGrowth46 ((nz red q0).and ((nz red hyPos).and (eventually_lift_common_multiplier red fN (Finset.univ.image z)))))))))).exists
  have l' : s + 1 ≤ p := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans l
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l').1 (Nat.ModEq.trans (Nat.add_mod_left s 1) p1.symm)
  replace hj : p = s * j + (s + 1) := by omega
  obtain ⟨D, r, -⟩ := hRedDeriv
  obtain ⟨D', r', -⟩ := hSlope
  obtain ⟨C, c⟩ := DerivationHeights.Frame2.exists_cartier_operator _ _ _ σ _ D pp r
  obtain ⟨C', c'⟩ := DerivationHeights.Frame2.exists_cartier_operator _ _ _ _ _ D' pp r'
  have hOneMem : ∀ A : Set S, 1 ∈ residueImageSpan (W Qbar p) (W S p) (span Qbar (insert 1 A)) := fun A => by
    rw [← reduce_one3 (W := W S p)]
    exact hMeasB (subset_span (mem_insert _ _))
  obtain ⟨a, a0, a1, a2⟩ := exists_nonzero_common_multiplier C (residueImage2 (W S p) ∘ Sum.elim t z) c'.gen c.lin ((c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le))
    (hOneMem (range t)) (fun i => hMeasB (subset_span (.inr ⟨i, rfl⟩))) (hOneMem (range z)) (fun i => hMeasB (subset_span (.inr ⟨i, rfl⟩))) n1 hyRedNeZero (hMeasB (mem_span_singleton_self q)) (hMeasB my)
    (((mul_le_mul' le_rfl ((mul_le_mul' (residueImageSpan_pow_le _ _ _ _) (residueImageSpan_pow_le _ _ _ _)).trans (residueImageSpan_mul_le _ _ _ _))).trans (residueImageSpan_mul_le _ _ _ _)).trans (reduced_span_mono _ _ le)) hj l (hTraceCompat C c j _ (Finset.mem_singleton_self _) hj)
  obtain ⟨h, h1, h2, rfl⟩ := hLiftMult a a0 (image_mono u a1) fun y m => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
    exact image_mono u (a2 i)
  exact ⟨h, fun e => a0 (e ▸ reduce_zero3), h1, fun j => h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

theorem residue_multiplier_criterion (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (lim : UniformBounds2.ExistsGrowthSubmodule) (hres : UniformBounds2.ModPReductionGrowth) : ResidueMultiplierCriterion := by
  intro L S σ ι τ _ _ _ _ _ _ _ _ O φ i u E w t z s G η q y hSurj21 lo cs f coordWeight un hw hTransBasis16 s0 hSuccLevel hValuation q0 hyPos hη hG
  classical
  obtain ⟨W, red⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  obtain ⟨d, hd, -, -, -, k⟩ := hAdaptedBasisProps Qbar L f.fg σ O u i coordWeight
  obtain ⟨hFgS, hwTransBasis⟩ := k S φ w hSurj21 lo cs hw
  have := hFlatRep f.fg
  have := hFlatRep hFgS
  obtain ⟨Δ, f₁, -⟩ := (hDualDerivations Qbar S hFgS _ w hwTransBasis).1
  obtain ⟨Δ', f₂, -⟩ := (hDualDerivations Qbar S hFgS _ _ hTransBasis16).1
  obtain ⟨M, hM, hGrowth46, -, l⟩ := lim W red L σ u s (s + 1) _ _ s0 hSuccLevel (fg_span_singleton η) E f
  have hMulMem : ∀ m ∈ M, u i * m ∈ O := fun m q => exists_prime_valuation_of_not_integral hLocalJacobian f d coordWeight un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) s0.ne', fun g a => heightConductorBound_zero_iff.2 ((O.valuation_le_one_iff g).2 (hValuation g a))⟩) m q)
  obtain ⟨N, fN, hN⟩ := commutant_bound_of_pow_sub cs hM hMulMem
  have hResult := hres W red L σ u s (s + 1) _ _ s0 hSuccLevel (fg_span_singleton η) S O i φ w M coordWeight un hSurj21 lo cs hw hM hValuation (fun b q => by
    obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
    rw [mul_add, mul_smul_comm, Algebra.smul_def]
    exact add_mem (mul_mem (d.2 c) hη.1) (hMulMem a' p')) hGrowth46
  obtain ⟨h, h0, h1, h2⟩ := exists_multiplier_of_reduction_growth red f₁ f₂ s0 fN (U := endoRange φ ((u i * ·) '' M)) (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, hMulMem m q, (congrArg φ (Subtype.ext e)).trans e'⟩) hResult q0 hyPos
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩) (mul_le.2 fun a p x m => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
      obtain ⟨g, b, e⟩ := hG x m
      rw [smul_mul_assoc]
      exact smul_mem _ c (subset_span ⟨⟨g, e.1⟩, b, e.2⟩))
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨m, a, e⟩ := (hN (h * p)).1 (by
    rcases mp with rfl | ⟨j, rfl⟩
    · rwa [mul_one]
    · rw [mul_comm]
      exact h2 j)
  exact ⟨m, e, fun U hUMem n β hBetaPos x y => l U hUMem n β hBetaPos (.inr ⟨x, of_mem_span y hUMem.2⟩) m a⟩

theorem bounded_residue_basis_degree_of_reduction (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) (lim : UniformBounds2.ExistsGrowthSubmodule) (hres : UniformBounds2.ModPReductionGrowth) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) : UniformPoints2.C.BoundedResidueBasisDegree := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ hSurj21 lo cs f coordWeight un hv f' μ z g c a w m m0 hMData hMuNeZero μ1 hTransBasis16 hRegular c0 hw hc
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap Qbar k).injective
  have e : ∀ x b, b ∈ UniformPoints2.C.residueImage2 φ (u i) E μ x ↔ AdmissibleSubspaceSequence φ (u i) E μ x b := fun x b =>
    ⟨fun ⟨a, ⟨g, p, q⟩, r⟩ => ⟨g, (((weighted_section_properties k L f.fg σ u E f).1 μ x).1 g).1 p, (show u i ^ x * g = a from q).symm ▸ a.2, (congrArg φ (Subtype.ext q)).trans r⟩,
      fun ⟨g, p, q⟩ => ⟨⟨_, q.1⟩, ⟨g, (((weighted_section_properties k L f.fg σ u E f).1 μ x).1 g).2 p, rfl⟩, q.2⟩⟩
  simp only [e] at hw hc ⊢
  exact exists_controlled_residue_multiplier hDualDerivations rel control_assignment_properties_proof (residue_multiplier_criterion hDualDerivations hAdaptedBasisProps hLocalJacobian lim hres) ε hSurj21 lo cs f un hv f'.tb m0 hMData hMuNeZero μ1 hTransBasis16 hRegular c0 hw hc
end UniformPoints2.ResidueMultipliers.C
