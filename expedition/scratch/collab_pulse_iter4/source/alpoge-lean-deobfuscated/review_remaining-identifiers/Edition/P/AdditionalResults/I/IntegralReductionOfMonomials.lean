/- Reading edition
Shows that reduction of integral elements respects monomial products, and proves that
suitably growing submodules containing scaled monomials span the whole field over a base.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.R.ReductionOfDeterminantsAndSpans
import P.AdditionalResults.Z.ZeroCharacteristicInputInstances
import P.AdditionalResults.C.CartierOperatorFrameReduction
import P.AdditionalResults.V.ValuationMonomialReductionTools
set_option autoImplicit false

namespace UniformBounds2.ReductionMonomialBounds
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (reduce_coe2 reduce_one3)
open UniformBounds2.ResidueReductionTransfer (hFlatRep survives nz hMeasB)
open Coordinates4 (Qbar)

theorem chartOperator_smul {K σ : Type} [Field K] [Fintype σ] {W : ValuationSubring K} {a ν : K} {Z : σ → K} (ha : a ∈ W) (hν : ν ∈ W) (hDataZ : ∀ i, Z i ∈ W) (s : ℕ) (α : σ → ℕ) :
    residueImage2 W (a ^ s * (∏ i, Z i ^ α i) * ν) = residueImage2 W a ^ s * (∏ i, residueImage2 W (Z i) ^ α i) * residueImage2 W ν := by
  have e := (congrArg (residueImage2 W) (co ⟨a, ha⟩ ⟨ν, hν⟩ (fun i => ⟨Z i, hDataZ i⟩) s α)).symm.trans (reduce_coe2 _)
  simp only [map_mul, map_pow, map_prod, ← reduce_coe2] at e
  exact e

theorem family_congr {W : ValuationFamily Qbar} (red : IntegralChangeOfBasis W) {E K σ ι : Type} [Field E] [Field K] [Algebra Qbar E] [Algebra Qbar K] [boundedStrip Qbar E] [boundedStrip Qbar K] [Algebra E K]
    [IsScalarTower Qbar E K] [Fintype σ] [DecidableEq σ] [Finite ι] {z : σ → E} {D₀ : σ → Derivation Qbar E E} {D : σ → Derivation Qbar K K} (f₀ : TranscendenceBasisWithDualDerivations z D₀)
    (f : TranscendenceBasisWithDualDerivations (algebraMap E K ∘ z) D) {μ : ι → K} (top : span E (range μ) = ⊤) {ω : K} (hOmegaNe3 : ω ≠ 0) {s : ℕ} (s0 : 0 < s) {G H M : Submodule Qbar K} (hMFG : M.FG)
    (hFiltration10 : DerivationHeights.ModPReduction.Good W (algebraMap E K ∘ z) s G {1} (fun _ => H) M) (hH : ω ∈ H)
    (hG : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ o : Option ι, ω ^ s * (∏ i, algebraMap E K (z i) ^ α i) * o.elim 1 μ ∈ G) : span E (M : Set K) = ⊤ := by
  have : boundedStrip Qbar Qbar := hFlatRep (fg_top_iff.2 inferInstance)
  obtain ⟨hChartPairs, -, hKAddTwo, hLower⟩ := reductionAxioms_holds W red E K
  have e0 : ∃ᶠ p in primesAtTop, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨o⟩, -⟩, ⟨⟨o₁⟩, _, _⟩, ⟨⟨o₂⟩, -⟩, hBoundedPreds, hFormulaScalars, hEvalAdNeg, hFourCoord, hJacobianCert, m1, n1, hRhoInvMul, hCanonHeight⟩ := (e0.and_eventually (hChartPairs.and ((reductionAxioms_holds W red Qbar K).1.and ((reductionAxioms_holds W red Qbar E).1.and
    ((hKAddTwo _ (finite_range μ)).and ((hLower _ _ (fg_span (finite_range μ)) (fg_span_of_fg hMFG)).1.and (((residue_degree_trace_compat W red E E).2 σ z D₀ (survives f₀)).and (((residue_degree_trace_compat W red K K).2 σ _ D (survives f)).and
      (Eventually.and hFiltration10 ((red.mem K ω).and ((nz red hOmegaNe3).and ((eventually_all.2 fun i => red.mem K (algebraMap E K (z i))).and
        (eventually_all.2 fun i => red.mem K (μ i)))))))))))))).exists
  obtain ⟨j, hj⟩ : ∃ j, p = s * (j + 1) + 1 := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' pp.one_le).1 p1.symm
    have := pp.two_le
    rcases j with _ | j
    · omega
    · exact ⟨j, by omega⟩
  obtain ⟨adWitness, hAdSpec, -⟩ := hEvalAdNeg
  obtain ⟨D', fr', -⟩ := hFourCoord
  obtain ⟨C₀, c₀⟩ := DerivationHeights.Frame2.exists_cartier_operator _ _ _ σ _ adWitness pp hAdSpec
  obtain ⟨C, c⟩ := DerivationHeights.Frame2.exists_cartier_operator _ _ _ σ _ D' pp fr'
  refine top_le_iff.1 (top.ge.trans (hFormulaScalars.2.2 (le_top.trans (of_mem_span (residueImage2 (W E p) ∘ z) (residueImage2 (W K p) ∘ μ) C c₀.gen c.lin
    ⟨_, (c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le)⟩ ?_
      (c := (residueImage2 (W K p) ω ^ s) ^ (j + 1) * residueImage2 (W K p) ω) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ n1)) n1) _ fun α i => ?_))))
  · rw [range_comp, ← hBoundedPreds.1, top]
    intro x _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := W K p) x
    exact subset_span ⟨a, trivial, reduce_coe2 a⟩
  have hb : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ u : Option ι, u.elim 1 μ ∈ W K p →
      residueImage2 (W K p) ω ^ s * (∏ i, residueImage2 (W K p) (algebraMap E K (z i)) ^ α i) * residueImage2 (W K p) (u.elim 1 μ) ∈ residueImageSpan (W Qbar p) (W K p) G := fun α l u q => by
    rw [← chartOperator_smul m1 q hRhoInvMul]
    exact hMeasB (hG α l u)
  have x := hJacobianCert C c (j + 1) 1 (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (mul_prod_mem_pow (residueImageSpan (W Qbar p) (W K p) G) (residueImage2 (W K p) ω ^ s) (residueImage2 (W K p) (μ i))
    (fun i => residueImage2 (W K p) (algebraMap E K (z i))) s (fun α l => by rw [← reduce_one3 (W := W K p)]; exact hb α l none (one_mem _)) (fun α l => hb α l (some i) (hCanonHeight i)) j (fun i => α i)
    fun i => Nat.le_of_lt_succ ((α i).2.trans_eq hj)) (hMeasB (W := W Qbar p) (W' := W K p) hH))
  refine subset_span (image_mono subset_span (mem_of_eq_of_mem (congrArg C ?_) x))
  rw [Finset.prod_congr rfl fun j _ => congrArg (· ^ (α j).1)
    (show algebraMap (upperThreshold (W E p)) (upperThreshold (W K p)) ((residueImage2 (W E p) ∘ z) j) = residueImage2 (W K p) (algebraMap E K (z j)) from o.bounded_of_le9.2 _), Function.comp_apply]
  ring

theorem form_homogeneous_quotient (lim : UniformBounds2.ExistsGrowthSubmodule) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (level2 : UniformBounds2.uniformGeneralTypeBound) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformBounds2.CubicResidualsSpan := by
  intro k K _ _ _ _ hFactorialForms σ _ _ z D f _ hfSpec m g hgSpec hFiltration10
  classical
  let _ : Algebra Qbar K := ((algebraMap k K).comp (algebraMap Qbar k)).toAlgebra
  have : IsScalarTower Qbar k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, hTrBasis⟩ := vertexProduct hfSpec
  obtain ⟨hFinGenAdj, hBound⟩ := UniformBounds2.ReductionMonomialBounds.sub2 f.tb
  have := f.fin
  have : IsScalarTower Qbar (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have hFinGenAdjoin : FinitelyGeneratedExtension Qbar (adjoin k (range z)) := FinitelyGeneratedExtension.trans hfSpec hFinGenAdj
  have fK' : FinitelyGeneratedExtension Qbar K := FinitelyGeneratedExtension.trans hfSpec hFactorialForms
  have := hFlatRep hFinGenAdjoin
  have := hFlatRep fK'
  obtain ⟨Z, hTrBasis2, hInlEq, hInrSpec⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis Qbar Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, isTranscendenceBasis_sum_elim hTrBasis hBound, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (hDualDerivations Qbar _ hFinGenAdjoin _ Z hTrBasis2).1
  obtain ⟨D₁, f₁, -⟩ := (hDualDerivations Qbar K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨hInlEq, congrFun hInrSpec⟩)]
    exact isTranscendenceBasis_sum_elim hTrBasis f.tb)).1
  have r := (rel Qbar k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [hInrSpec]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (hInlEq i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := level2 k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  obtain ⟨M, hMFG, hMSpec, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span Qbar (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((family_congr red f₀ f₁ (span_scaled_basis_eq_top b d0) (pow_ne_zero _ hgSpec) l.succ_pos hMFG hMSpec (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x hxMem => mem_weightedDerivationSpace_iff.2 fun O o => ?_))
  have o' : IsDiscreteValuationRingOver Qbar O := o.dropUnit
  have h1 := one_le_height7 z O
  have w : HasLogJacobianValuationBound D₁ O ((Fintype.card σ + 1) * m) (g ^ (Fintype.card σ + 1)) ((ht z O)⁻¹ ^ (Fintype.card σ + 1)) := ((r O o _ _ _).2 (hFiltration10 O o)).pow _
  have hG := (span_le (p := boundedSubmodule2 D₁ ((l + 1) * ((Fintype.card σ + 1) * m)) (ht z O)⁻¹ Qbar o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show HasLogJacobianValuationBound D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      simp only [map_mul, map_prod, map_pow]
      refine prod_pow_mul_inv_pow_le_inv h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (hInlEq i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun hInrSpec i)).trans_le (valuation_le_inv_height z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (valuation_le_inv_height b O i))).trans (hl O o.2))
  refine (r O o _ _ _).1 ((lm O o' ((Fintype.card σ + 1) * m) 1 one_ne_zero ?_ x hxMem).mono (map_one _).le)
  rw [map_one, one_pow, one_pow, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, inv_lt_one_of_one_lt₀ h, fun y q => hG q⟩
  refine .inr ⟨fun y q => HasLogJacobianValuationBound.mono (hG q) (inv_le_one_of_one_le₀ h1), fun y q => (span_le (p := boundedSubmodule2 D₁ _ 1 Qbar o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u : HasLogJacobianValuationBound D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((valuation_le_inv_height z O i).trans h.ge), by
    rw [show map_log_jacobian_det D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u)
  rw [mul_one, mul_one, ← h, inv_one, one_pow] at v
  exact v
end UniformBounds2.ReductionMonomialBounds
