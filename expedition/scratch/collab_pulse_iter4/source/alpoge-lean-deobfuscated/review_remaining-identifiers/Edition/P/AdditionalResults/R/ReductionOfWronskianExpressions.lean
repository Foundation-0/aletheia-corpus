/- Reading edition
Shows reduction modulo a valuation respects quotients and Wronskian-type determinant
expressions, so eventual reduction preserves scaled membership in submodule powers,
yielding scaled initial submodules.
-/

import P.AdditionalResults.M.ModPReductionAndFiberPowerSteps
import P.AdditionalResults.R.ReductionOfDeterminantsAndSpans

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ModularReductionTransfer
open IntermediateField GT BoundContext Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (reduce_zero3 reduce_one3 reduce_mul4 reduce_pow3 reduce_prod2 reduce_algebraMap2)
open UniformBounds2.ResidueReductionTransfer (hFlatRep survives lead_mono reduce_det_of_entries_mem hMeasB reduced_span_mono reduce2 nz b2 base_specialization b1)
open Coordinates4 (Qbar)
section
variable {K : Type} [Field K] {W : ValuationSubring K}
theorem reduce_inv4 {a : K} (m : a ∈ W) (m' : a⁻¹ ∈ W) : residueImage2 W a⁻¹ = (residueImage2 W a)⁻¹ := by
  by_cases z : a = 0
  · rw [z, inv_zero, reduce_zero3, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← reduce_mul4 m m', mul_inv_cancel₀ z, reduce_one3])
theorem instDiv {a b : K} (haMap : a ∈ W) (m : b ∈ W) (m' : b⁻¹ ∈ W) : residueImage2 W (a / b) = residueImage2 W a / residueImage2 W b := by
  rw [div_eq_mul_inv, reduce_mul4 haMap m', reduce_inv4 m m', div_eq_mul_inv]
theorem div_mem_of_inv_mem {a b : K} (haMap : a ∈ W) (m' : b⁻¹ ∈ W) : a / b ∈ W := by
  rw [div_eq_mul_inv]; exact mul_mem haMap m'
theorem reduce_wronskian_monomial_pow {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → upperThreshold W → upperThreshold W}
    (hD : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (residueImage2 W a) = residueImage2 W (D i a)) {l : ℕ} {e : Fin l → K} {h : κ → K} (hEMem12 : ∀ j, e j ∈ W)
    (hMemW12 : ∀ c, h c ∈ W) (hInvProdMem : (∏ c, h c)⁻¹ ∈ W) (hDetMem2 : (Matrix.of fun a c => D a (h c)).det ∈ W) (m : ℕ) :
    residueImage2 W ((∏ j, e j) * ((Matrix.of fun a c => D a (h c)).det / ∏ c, h c) ^ m) =
      (∏ j, residueImage2 W (e j)) * ((Matrix.of fun a c => D' a (residueImage2 W (h c))).det / ∏ c, residueImage2 W (h c)) ^ m := by
  have q := div_mem_of_inv_mem hDetMem2 hInvProdMem
  have e1 : (Matrix.of fun a c => D a (h c)).map (residueImage2 W) = Matrix.of fun a c => D' a (residueImage2 W (h c)) :=
    Matrix.ext fun a c => (hD a _ (hMemW12 c)).2.symm
  rw [reduce_mul4 (prod_mem fun j _ => hEMem12 j) (pow_mem q m), reduce_pow3 q, instDiv hDetMem2 (prod_mem fun c _ => hMemW12 c) hInvProdMem, reduce_prod2 _ hEMem12, reduce_prod2 _ hMemW12,
    reduce_det_of_entries_mem (Matrix.of fun a c => D a (h c)) fun a c => (hD a _ (hMemW12 c)).1, e1]
end
theorem eventually_reduce_mem_span_pow {W : ValuationFamily Qbar} (hW : IntegralChangeOfBasis W) {K K' ι σ : Type} [Field K] [Algebra Qbar K] [boundedStrip Qbar K] [Field K'] [Algebra Qbar K'] [boundedStrip Qbar K']
    [Algebra K K'] [IsScalarTower Qbar K K'] [Finite ι] [Fintype σ] (x : ι → K') (u : K') {l : ℕ} (e : Fin l → K') (h : σ → K') (d : K')
    {P : MvPolynomial σ K} {γ : σ →₀ ℕ} {A B n : ℕ} (hγ : γ ∈ P.support)
    (m : u ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a)) ∈ toFamily2 K x ^ A) :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], ∃ Q : MvPolynomial σ (upperThreshold (W K p)), γ ∈ Q.support ∧ Q.totalDegree < p ∧
      residueImage2 (W K' p) u ^ A * (∏ j, residueImage2 (W K' p) (e j)) ^ B * (residueImage2 (W K' p) u ^ n * MvPolynomial.aeval (residueImage2 (W K' p) ∘ h) Q /
        (residueImage2 (W K' p) d * ∏ a, residueImage2 (W K' p) (h a) ^ γ a)) ∈ toFamily2 (upperThreshold (W K p)) (residueImage2 (W K' p) ∘ x) ^ A := by
  have eq : MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a) = u ^ n * MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [eq] at m
  filter_upwards [(eventually_gt_atTop P.totalDegree).filter_mono (inf_le_left : primesAtTop ≤ atTop), base_specialization hW K x A,
    nz hW (MvPolynomial.mem_support_iff.1 hγ), (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s),
    eventually_all.2 fun i => hW.mem K' (h i), eventually_all.2 fun i => hW.mem K' (e i), hW.mem K' d, hW.mem K' u,
    hW.mem K' (MvPolynomial.aeval h P), hW.mem K' (d * ∏ a, h a ^ γ a)⁻¹] with p a b c f g hEMem12 hDetMem2 mu hFactorMem8 hInvScaledProdMem _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, quotOfSize_one, hDvd28⟩ := reduce2 (W' := W K' p) P f' (x := h) g
  have sub : Q.support ⊆ P.support := fun s hs => MvPolynomial.mem_support_iff.2 fun z =>
    MvPolynomial.mem_support_iff.1 hs (by rw [quotOfSize_one, z, reduce_zero3])
  have dg : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) sub
  refine ⟨Q, MvPolynomial.mem_support_iff.2 fun z => c ((quotOfSize_one γ).symm.trans z), dg.trans_lt a, ?_⟩
  have hProdMem : ∏ j, e j ∈ W K' p := prod_mem fun j _ => hEMem12 j
  have hPowProdMem : ∏ a, h a ^ γ a ∈ W K' p := prod_mem fun a _ => pow_mem (g a) _
  have hReduceProd : residueImage2 (W K' p) (∏ a, h a ^ γ a) = ∏ a, residueImage2 (W K' p) (h a) ^ γ a := by
    rw [reduce_prod2 _ fun a => pow_mem (g a) (γ a)]
    exact Finset.prod_congr rfl fun a _ => reduce_pow3 (g a) _
  have := hMeasB (W := W K p) (W' := W K' p) m
  rw [b, reduce_mul4 (mul_mem (pow_mem mu A) (pow_mem hProdMem B)) (div_mem_of_inv_mem (mul_mem (pow_mem mu n) hFactorMem8) hInvScaledProdMem), reduce_mul4 (pow_mem mu A) (pow_mem hProdMem B),
    instDiv (mul_mem (pow_mem mu n) hFactorMem8) (mul_mem hDetMem2 hPowProdMem) hInvScaledProdMem, reduce_mul4 (pow_mem mu n) hFactorMem8, reduce_mul4 hDetMem2 hPowProdMem, hReduceProd, ← hDvd28, reduce_pow3 hProdMem B, reduce_prod2 _ hEMem12] at this
  simp only [reduce_pow3 mu] at this
  exact this
theorem exists_scaled_init_submodule_proof (cartier_trace_bound_proof : UniformBounds2.CharPOperatorInitBound) (frame_from_controlled_generators_proof : UniformBounds2.FrameFromControlledGenerators) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.BoundedSeminormKernelGenerators) : UniformBounds2.ExistsScaledInitSubmodule := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ hMu ht hD _ _ W hW m hm n s hs hk hg
  have hR : FinitelyGeneratedExtension Qbar R := FinitelyGeneratedExtension.trans hMu hD.fg
  haveI := hFlatRep hMu
  haveI := hFlatRep hR
  obtain ⟨M, b, l, N, c, x, X, e, h, θ, ⟨a1, a2, a3⟩, top, hBound, c0, hθ, hl⟩ := frame_from_controlled_generators_proof Ω R hD.fg κ y D hD m hm n s hs hk hg
  obtain ⟨a, ha⟩ : ∃ a, a = l + 2 + N := ⟨_, rfl⟩
  refine ⟨M, a, c, x, θ, a1, top, hBound, by omega, c0, hθ, fun q d d0 K hK => ?_⟩
  choose hXNe6 xm hRel32 o s0 hCoeffMem50 hReduceEq6 using a2
  choose P γ A B hγ hP using fun i => hl i (d / X i ^ (m * (c * a + 1) * q)) (div_ne_zero d0 (pow_ne_zero _ (hXNe6 i)))
  obtain ⟨D₀, h₀⟩ := (hDualDerivations Qbar Ω hMu τ t ht).1.exists
  obtain ⟨D', h'⟩ := (hDualDerivations Qbar R hR (τ ⊕ κ) _ (isTranscendenceBasis_sum_elim ht hD.tb)).1.exists
  have hDRestrict : ∀ i a, D' (.inr i) a = D i a := (rel Qbar Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have f1 : (toFamily2 Ω (X ^ (l + 2))).FG := span_range_fg _
  have f2 : (span Ω {θ ^ a} * toFamily2 Ω s).FG := (fg_span_singleton _).mul (span_range_fg _)
  have le : primesAtTop ≤ atTop := inf_le_left
  unfold CartierCompatible consistentBlockSum
  filter_upwards [eventually_all.2 fun i => eventually_reduce_mem_span_pow hW x (X i) (e i) (h i) d (hγ i) (hP i), (reductionAxioms_holds W hW Qbar Ω).1, (reductionAxioms_holds W hW Qbar R).1, DerivationHeights.ModPReduction.GradedModuleValuations.eventually_prime2,
    (residue_degree_trace_compat W hW Ω R).2 τ t D₀ (survives h₀), (residue_degree_trace_compat W hW R R).2 _ _ D' (survives h'),
    (eventually_gt_atTop (m * (c * a + 1) * (m * q) + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_gt_atTop (m * (c * a + 1) * B i + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_ge_atTop (A i + m * (c * a + 1) * q)).filter_mono le,
    eventually_all.2 fun i => hW.mem R (x i), eventually_all.2 fun i => hW.mem R (s i), eventually_all.2 fun i => hW.mem R (s i)⁻¹,
    eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (e i j), eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (h i j),
    eventually_all.2 fun i => hW.mem R (∏ c, h i c)⁻¹, eventually_all.2 fun i => hW.mem R (Matrix.of fun a c => D a (h i c)).det,
    hW.mem R θ, hW.mem R d, nz hW d0, eventually_all.2 fun i => nz hW (hXNe6 i), eventually_all.2 fun i => nz hW (s0 i),
    base_specialization hW Ω x (l + 2 + N), b1 hW f1 x N, base_specialization hW Ω (X ^ (l + 2)) 1, base_specialization hW Ω s c, b1 hW f2 x a,
    b1 hW (fg_span_singleton (R := Ω) (θ ^ a)) s 1, b2 hW Ω (θ ^ a)]
    with p hI one_mem_pow2 hIntegral80 pp hStable14 hStableAux2 hundred_le_lam hIndexLt3 hDegBound35 hMax2 ms hFormula8 hEMem12 hMemW12 hMatrix3 hDerivBound10 hQMem22 hDenomMem2 d1 degBound7 s1 c1 c2 finiteness_branch_of_auxiliary_results hAuxBound29 hCoeffBound44 hScale45 hFinal42 _ C j J hC hp hIndexJ
  obtain ⟨⟨_⟩, _, _⟩ := one_mem_pow2
  obtain ⟨⟨_⟩, -⟩ := hIntegral80
  obtain ⟨E₀, f₀, -⟩ := hStable14
  obtain ⟨E, f, hE⟩ := hStableAux2
  haveI : IsScalarTower (upperThreshold (W Qbar p)) (upperThreshold (W Ω p)) (upperThreshold (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := DerivationHeights.ModPReduction.GradedModuleValuations.reduce_surjective2 _ c
    rw [← reduce_algebraMap2, ← reduce_algebraMap2, ← reduce_algebraMap2, ← IsScalarTower.algebraMap_apply]
  have hReduceComp : residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W R p)) ∘ residueImage2 (W Ω p) ∘ t) (residueImage2 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact reduce_algebraMap2 _
    · rfl
  rw [hReduceComp] at f hC
  have hDE : ∀ i, ∀ g ∈ W R p, D i g ∈ W R p ∧ E (.inr i) (residueImage2 (W R p) g) = residueImage2 (W R p) (D i g) := fun i g m => by
    have := hE (.inr i) g m
    rw [hDRestrict] at this
    exact this
  have hXMem : ∀ i, X i ∈ W R p := fun i => by
    obtain ⟨k, hk⟩ := xm i
    rw [← hk]
    exact hMax2 k
  have rr : ∀ g ∈ range x, residueImage2 (W R p) g ∈ range (residueImage2 (W R p) ∘ x) := fun g ⟨k, hk⟩ => ⟨k, congrArg (residueImage2 (W R p)) hk⟩
  have hReducePow : residueImage2 (W R p) ∘ (X ^ (l + 2)) = (residueImage2 (W R p) ∘ X) ^ (l + 2) := funext fun i => reduce_pow3 (hXMem i) _
  have hFamilyEq : residueImageSpan (W Ω p) (W R p) (toFamily2 Ω (X ^ (l + 2))) = toFamily2 (upperThreshold (W Ω p)) ((residueImage2 (W R p) ∘ X) ^ (l + 2)) := by
    rw [← hReducePow, ← pow_one (toFamily2 Ω (X ^ (l + 2))), finiteness_branch_of_auxiliary_results, pow_one]
  have hProductMap : residueImageSpan (W Ω p) (W R p) (span Ω {θ ^ a} * toFamily2 Ω s) = span (upperThreshold (W Ω p)) {residueImage2 (W R p) θ ^ a} * toFamily2 (upperThreshold (W Ω p)) (residueImage2 (W R p) ∘ s) := by
    rw [← pow_one (toFamily2 Ω s), hScale45, pow_one, hFinal42, reduce_pow3 hQMem22]
  have relationCode : FactoredFrameData (k := upperThreshold (W Ω p)) (residueImage2 (W R p) ∘ y) (E <| .inr ·) (residueImage2 (W R p) ∘ x) m (residueImage2 (W R p) ∘ s) (residueImage2 (W R p) ∘ X)
      (fun i => residueImage2 (W R p) ∘ e i) (fun i => residueImage2 (W R p) ∘ h i) N := by
    refine ⟨?_, fun i => ⟨degBound7 i, rr _ (xm i), fun j => ?_, o i, s1 i, fun j => ?_, ?_⟩, ?_⟩
    · have := image_mono (f := residueImage2 (W R p)) a1
      rwa [image_insert_eq, reduce_one3, ← range_comp, ← range_comp] at this
    · have := rr _ (hRel32 i j)
      rw [reduce_mul4 (hXMem i) (hEMem12 i j)] at this
      exact this
    · have := rr _ (hCoeffMem50 i j)
      rw [instDiv (mul_mem (hXMem i) (ms j)) (ms _) (hFormula8 _), reduce_mul4 (hXMem i) (ms j)] at this
      exact this
    · exact (congrArg (residueImage2 (W R p)) (hReduceEq6 i)).trans (reduce_wronskian_monomial_pow (D := (D ·)) (D' := (E <| .inr ·)) hDE (hEMem12 i) (hMemW12 i) (hMatrix3 i) (hDerivBound10 i) m)
    · have := reduced_span_mono (W Ω p) (W R p) a3
      rwa [c1, c2, hFamilyEq] at this
  have hScaledMem : ∀ i, residueImage2 (W R p) θ * (residueImage2 (W R p) ∘ x) i ∈ toFamily2 (upperThreshold (W Ω p)) (residueImage2 (W R p) ∘ s) ^ c := fun i => by
    have := hMeasB (W := W Ω p) (W' := W R p) (hθ i)
    rw [hAuxBound29, reduce_mul4 hQMem22 (hMax2 i)] at this
    exact this
  have hj : m * q < j := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (hundred_le_lam.trans_eq hp))
  have hq : m * q ≤ a * j := hj.le.trans (Nat.le_mul_of_pos_left j (by omega))
  have hB : ∀ i, B i ≤ j := fun i => (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right ((hIndexLt3 i).trans_eq hp))).le
  beta_reduce
  rw [hCoeffBound44, hProductMap]
  refine lead_mono (cartier_trace_bound_proof p (upperThreshold (W Qbar p)) (upperThreshold (W Ω p)) (upperThreshold (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M n b l N _ _ _ _ _ (residueImage2 _ θ) (residueImage2 _ d) m c a q j J
    relationCode hScaledMem d1 hm ha hp hIndexJ hq fun i => ?_) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  · obtain ⟨Q, quotOfSize_one, hDvd28, hBSpec⟩ := hI i
    exact ⟨Q, γ i, A i, B i, quotOfSize_one, hDvd28, hB i, hDegBound35 i, hBSpec⟩
  · rw [← reduce_pow3 hQMem22, ← reduce_mul4 (pow_mem hQMem22 _) hDenomMem2]
    exact hMeasB hK
end UniformBounds2.ModularReductionTransfer
