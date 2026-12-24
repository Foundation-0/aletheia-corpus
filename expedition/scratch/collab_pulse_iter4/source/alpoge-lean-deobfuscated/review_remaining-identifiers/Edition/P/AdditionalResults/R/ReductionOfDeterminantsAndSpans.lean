/- Reading edition
Shows that residue reduction respects integral determinants and compatible derivations,
and transfers span powers and homogeneous polynomial identities to residue fields for
sufficiently large primes.
-/

import P.AdditionalResults.C.CartierReductionChains
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.R.ResidueReductionModPrimes
import P.AdditionalResults.R.ResidueBasisTraceCompatibility
import P.AdditionalResults.F.FrameReductionAssembly

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ResidueReductionTransfer
open IntermediateField GT BoundContext Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (limitForm reduce_of_mem2 reduce_coe2 reduce_zero3 reduce_one3 reduce_mul4 reduce_pow3 reduce_sum3 reduce_prod2 reduce_eq_zero_iff_inv_not_mem2 reduce_algebraMap2 algebraMap_mem_iff2)
open Coordinates4 (Qbar)
theorem hFlatRep {K : Type} [Field K] [Algebra Qbar K] (h : FinitelyGeneratedExtension Qbar K) : boundedStrip Qbar K :=
  { charZero_of_algebra Qbar K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem survives {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : TranscendenceBasisWithDualDerivations z D) : Frame2 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.sector_and_auxiliary_inputs⟩
theorem lead_mono {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {p : ℕ} {y : κ → R} {C : R →+ R} {Θ biggerSpace F : Submodule Ω R} (h : CartierImageCondition p y C Θ F)
    (l : Θ ≤ biggerSpace) : CartierImageCondition p y C biggerSpace F := fun a m => (h a m).imp fun _ q => ⟨l q.1, q.2⟩
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}
theorem reduce_det_of_entries_mem {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ W) : residueImage2 W A.det = (A.map (residueImage2 W)).det := by
  let B : Matrix n n W := .of fun i j => ⟨A i j, h i j⟩
  have e : A.det = (B.det : K) := (W.subtype.map_det B).symm
  rw [e, reduce_coe2, (limitForm W).map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => (reduce_of_mem2 (h i j)).symm)
theorem reduce_augmented_det {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → upperThreshold W → upperThreshold W} (h : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (residueImage2 W a) = residueImage2 W (D i a))
    {f : Option κ → K} (m : ∀ b, f b ∈ W) : residueImage2 W (wronskian9 D f) = wronskian9 D' (residueImage2 W ∘ f) := by
  rw [wronskian9, wronskian9, reduce_det_of_entries_mem]
  · refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    rcases a with _ | a
    · rfl
    · exact (h a _ (m b)).2.symm
  · rintro (_ | a) b
    · exact m b
    · exact (h a _ (m b)).1
variable [Algebra K K'] [Corresponds W W'] {U U' : Submodule K K'}
theorem hMeasB {g : K'} (h : g ∈ U) : residueImage2 W' g ∈ residueImageSpan W W' U := subset_span (mem_image_of_mem _ h)
variable (W W') in
theorem reduced_span_mono (h : U ≤ U') : residueImageSpan W W' U ≤ residueImageSpan W W' U' := span_mono (image_mono h)
theorem reduce2 {σ : Type} (P : MvPolynomial σ K) (h : ∀ s, P.coeff s ∈ W) {x : σ → K'} (m : ∀ i, x i ∈ W') :
    ∃ Q : MvPolynomial σ (upperThreshold W), (∀ s, Q.coeff s = residueImage2 W (P.coeff s)) ∧ MvPolynomial.aeval (residueImage2 W' ∘ x) Q = residueImage2 W' (MvPolynomial.aeval x P) := by
  classical
  refine ⟨∑ s ∈ P.support, MvPolynomial.monomial s (residueImage2 W (P.coeff s)), fun s => ?_, ?_⟩
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with e
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 e, reduce_zero3]
  · conv_rhs => rw [P.as_sum]
    have q : ∀ s : σ →₀ ℕ, (s.prod fun i k => x i ^ k) ∈ W' := fun s => prod_mem fun i _ => pow_mem (m i) _
    have r : ∀ s, algebraMap K K' (P.coeff s) ∈ W' := fun s => algebraMap_mem_iff2.2 (h s)
    simp only [map_sum, MvPolynomial.aeval_monomial]
    rw [reduce_sum3 _ fun s => mul_mem (r s) (q s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [reduce_mul4 (r s) (q s), reduce_algebraMap2 (W := W), Finsupp.prod, Finsupp.prod, reduce_prod2 _ fun i => pow_mem (m i) _]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (reduce_pow3 (m i) _).symm)
end
section
variable {W : ValuationFamily Qbar} (hW : IntegralChangeOfBasis W) {K K' ι : Type} [Field K] [Algebra Qbar K] [boundedStrip Qbar K]
include hW
theorem nz {a : K} (h : a ≠ 0) : ∀ᶠ p in primesAtTop, residueImage2 (W K p) a ≠ 0 := by
  filter_upwards [hW.mem K a, hW.mem K a⁻¹] with p m m' e
  exact ((reduce_eq_zero_iff_inv_not_mem2 m).1 e).elim h fun n => n m'
variable [Field K'] [Algebra Qbar K'] [boundedStrip Qbar K'] [Algebra K K'] [IsScalarTower Qbar K K']
variable (K) in
theorem b2 (a : K') : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], residueImageSpan (W K p) (W K' p) (span K {a}) = span _ {residueImage2 (W K' p) a} := by
  filter_upwards [(reductionAxioms_holds W hW K K').2.2.1 {a} (finite_singleton a)] with p h _
  rw [h.1, image_singleton]
variable [Finite ι]
variable (K) in
theorem base_specialization (x : ι → K') (j : ℕ) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], residueImageSpan (W K p) (W K' p) (toFamily2 K x ^ j) = toFamily2 _ (residueImage2 (W K' p) ∘ x) ^ j := by
  filter_upwards [DerivationHeights.ModPReduction.GradedModuleValuations.eventually_reduceSpan_span_pow reductionAxioms_holds hW K (finite_range x) j] with p a _
  rw [toFamily2, toFamily2, range_comp, a]
theorem b1 {U : Submodule K K'} (f : U.FG) (x : ι → K') (j : ℕ) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)],
    residueImageSpan (W K p) (W K' p) (U * toFamily2 K x ^ j) = residueImageSpan (W K p) (W K' p) U * toFamily2 _ (residueImage2 (W K' p) ∘ x) ^ j := by
  filter_upwards [base_specialization hW K x j, ((reductionAxioms_holds W hW K K').2.2.2 _ _ f ((span_range_fg x).pow j)).1] with p a b _
  rw [b.1, a]
theorem right_base_of_compatible_forms {σ : Type} (x : ι → K') (I : σ → ι) {d d' : K'} {l n : ℕ} {P : MvPolynomial σ K} (m : d' ∈ toFamily2 K x ^ l) (P0 : P ≠ 0) (hP : P.IsHomogeneous n)
    (e : d * d' = MvPolynomial.aeval (x ∘ I) P) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)], n < p ∧ ∃ d' ∈ toFamily2 (upperThreshold (W K p)) (residueImage2 (W K' p) ∘ x) ^ l,
      ∃ P ≠ (0 : MvPolynomial σ (upperThreshold (W K p))), P.IsHomogeneous n ∧ residueImage2 (W K' p) d * d' = MvPolynomial.aeval ((residueImage2 (W K' p) ∘ x) ∘ I) P := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 P0
  filter_upwards [(eventually_gt_atTop n).filter_mono (inf_le_left : primesAtTop ≤ atTop), base_specialization hW K x l, nz hW hs,
    (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s), eventually_all.2 fun i => hW.mem K' (x i), hW.mem K' d, hW.mem K' d'] with p a b c f g m1 hgMem10 _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, hEvenPart, hOddPart⟩ := reduce2 (W' := W K' p) P f' (x := x ∘ I) fun i => g _
  refine ⟨a, residueImage2 _ d', ?_, Q, MvPolynomial.ne_zero_iff.2 ⟨s, fun z => c ((hEvenPart s).symm.trans z)⟩, fun s h => hP fun z => h (by rw [hEvenPart, z, reduce_zero3]), ?_⟩
  · rw [← b]; exact hMeasB m
  · rw [← reduce_mul4 m1 hgMem10, e, ← hOddPart]; rfl
end
theorem derive_from_key_vanishing (key : UniformBounds2.PrimeReductionKey) (multiplierStatement_holds : UniformBounds2.HomogeneousCompletionOfMinor) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.BoundedSeminormKernelGenerators) : UniformBounds2.CertificateSameWeightHeight := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hDSpec ht hD _ _ W hW M x θ e N l K hKSpec m hm d hd d0 hK
  have hR : FinitelyGeneratedExtension Qbar R := FinitelyGeneratedExtension.trans hDSpec hD.fg
  haveI := hFlatRep hDSpec
  haveI := hFlatRep hR
  obtain ⟨D₀, h₀⟩ := (hDualDerivations Qbar Ω hDSpec τ t ht).1.exists
  obtain ⟨D', h'⟩ := (hDualDerivations Qbar R hR (τ ⊕ κ) _ (isTranscendenceBasis_sum_elim ht hD.tb)).1.exists
  have hDRestrict : ∀ i a, D' (.inr i) a = D i a := (rel Qbar Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have hI : ∀ I : Option κ → Fin M, ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)], residueImage2 (W R p) (wronskian9 (D ·) (x ∘ I)) ≠ 0 → ∃ l', m * l + l' < p ∧
      ∃ d' ∈ toFamily2 (upperThreshold (W Ω p)) (residueImage2 (W R p) ∘ x) ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) (upperThreshold (W Ω p))), P.IsHomogeneous (m * l + l') ∧
        residueImage2 (W R p) d * d' = MvPolynomial.aeval ((residueImage2 (W R p) ∘ x) ∘ I) P := fun I => by
    by_cases z : wronskian9 (D ·) (x ∘ I) = 0
    · exact .of_forall fun p _ h => absurd (by rw [z, reduce_zero3]) h
    · obtain ⟨l', d', a, P, b, c, f⟩ := multiplierStatement_holds Ω R hD.fg κ y D hD M x (m * l) I z d hd d0
      filter_upwards [right_base_of_compatible_forms hW x I a b c f] with p h _ _
      exact ⟨l', h⟩
  have hFG : (HasUniformBound Ω (D ·) x).FG := span_range_fg _
  unfold CartierCompatible consistentBlockSum
  filter_upwards [eventually_all.2 hI, (reductionAxioms_holds W hW Qbar Ω).1, (reductionAxioms_holds W hW Qbar R).1, DerivationHeights.ModPReduction.GradedModuleValuations.eventually_prime2, (residue_degree_trace_compat W hW Ω R).2 τ t D₀ (survives h₀), (residue_degree_trace_compat W hW R R).2 _ _ D' (survives h'),
    (eventually_gt_atTop (m * (N + e * l + l + 1) + 1)).filter_mono (inf_le_left : primesAtTop ≤ atTop), eventually_all.2 fun i => hW.mem R (x i), hW.mem R θ, hW.mem R d,
    nz hW hKSpec.ne, (reductionAxioms_holds W hW Ω R).2.2.1 _ (finite_range x), b1 hW (fg_span_singleton (R := Ω) θ) x (N + e * (Fintype.card κ + 1) + 1), b2 hW Ω θ, b1 hW (hFG.pow e) x N,
    base_specialization hW Ω (fun I : Option κ → Fin M => wronskian9 (D ·) (x ∘ I)) e,
    b1 hW ((fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))).mul (hFG.pow 1)) x (Fintype.card κ + 2 - 1 * (Fintype.card κ + 1)),
    b1 hW (fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))) (fun I : Option κ → Fin M => wronskian9 (D ·) (x ∘ I)) 1, b2 hW Ω (θ ^ (Fintype.card κ + 2))]
    with p hI one_mem_pow2 hIntegral80 pp hStable14 hStableAux2 hundred_le_lam hMax2 hQMem22 hDenomMem2 hPeriodModel htPos2 c1 c2 finiteness_branch_of_auxiliary_results hAuxBound29 hCoeffBound44 hScale45 hFinal42 _ C j J hC hp hIndexJ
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
  have hReduceComm : ∀ I : Option κ → Fin M, residueImage2 (W R p) (wronskian9 (D ·) (x ∘ I)) = wronskian9 (E <| .inr ·) ((residueImage2 (W R p) ∘ x) ∘ I) := fun I =>
    reduce_augmented_det (fun i a m => by have := hE (.inr i) a m; rw [hDRestrict] at this; exact this) fun b => hMax2 _
  have hBoundEq : toFamily2 (upperThreshold (W Ω p)) (residueImage2 (W R p) ∘ fun I : Option κ → Fin M => wronskian9 (D ·) (x ∘ I)) = HasUniformBound (upperThreshold (W Ω p)) (E <| .inr ·) (residueImage2 (W R p) ∘ x) := congrArg (toFamily2 _) (funext hReduceComm)
  have md' : UniformBoundCertificate (upperThreshold (W Ω p)) (residueImage2 (W R p) ∘ y) (E <| .inr ·) (residueImage2 (W R p) ∘ x) (residueImage2 (W R p) θ) e N := by
    refine ⟨?_, ?_, hPeriodModel, hKSpec.pos, ?_⟩
    · have := image_mono (f := residueImage2 (W R p)) hKSpec.mem
      rwa [image_insert_eq, reduce_one3, ← range_comp, ← range_comp] at this
    · rw [range_comp]; exact htPos2.2 hKSpec.top
    · have := reduced_span_mono (W Ω p) (W R p) hKSpec.cert
      rwa [c1, c2, finiteness_branch_of_auxiliary_results, HasUniformBound, hAuxBound29, hBoundEq] at this
  have hSubFamilyEq : residueImageSpan (W Ω p) (W R p) (SubFamily Ω (D ·) x θ (Fintype.card κ + 2) 1) = SubFamily (upperThreshold (W Ω p)) (E <| .inr ·) (residueImage2 (W R p) ∘ x) (residueImage2 (W R p) θ) (Fintype.card κ + 2) 1 := by
    rw [SubFamily, hCoeffBound44, HasUniformBound, hScale45, hFinal42, hBoundEq, reduce_pow3 hQMem22, SubFamily]
  have hj : N + e * l + l + 1 < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have hJ' : J + e * l = e * (Fintype.card κ + 2) * j + 1 := by rw [hIndexJ, hm, Nat.add_sub_cancel]
  have h1 : j ≤ (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (by omega)
  have h2 : j ≤ e * (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (Nat.mul_pos hKSpec.pos (by omega))
  beta_reduce
  rw [hSubFamilyEq]
  refine lead_mono (key p (upperThreshold (W Qbar p)) (upperThreshold (W Ω p)) (upperThreshold (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M _ _ e N _ m l j J (residueImage2 _ d) md' rfl hm hp hJ' (by omega) (by omega) (by omega)
    fun I h => hI I (by rwa [hReduceComm])) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  rw [← reduce_pow3 hQMem22, ← reduce_mul4 (pow_mem hQMem22 _) hDenomMem2]
  exact hMeasB hK
end UniformBounds2.ResidueReductionTransfer
