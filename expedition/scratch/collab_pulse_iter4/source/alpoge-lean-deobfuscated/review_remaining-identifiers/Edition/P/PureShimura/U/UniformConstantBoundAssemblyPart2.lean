/- Reading edition
Converts conditional descent and auxiliary statements into explicit uniform constants, for
example n!·(1+n²) or sums of component constants, and combines them into bounds for the
main finiteness branch.
-/

import P.SpecialPoints.U.UniformConstantSchedule
import P.SpecialPoints.U.UniformBoundPredicate

set_option autoImplicit false
open PureShimuraBounds2.UniformConstantBounds (ExistsAckBounded hPos13 add_le_pow_add_succ2 mul_le_pow_add9 pow_le_pow_mul7 le_add_two_pow_one le_add_two_pow_self)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds2.ScaleAtLeast65536 R₀)

section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.shift_invariant_of_le
open Matrix Module PureShimura2.L PureShimura2.LT.A.K PureShimura2.EffectiveLieBound.B Filter
open Algebra (adjoin)
open Transfer4 (RulePiece queryKey Lower2)
open E (ComplexSubfield toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers (spectrumCard EntriesBounded2 hHeightAux4 SpectrumCardAlgebraic Ext)
open PadicLevelBounds (RationalPeriodMap padicVal)
open EffectiveLieBound (CompatibleLAdicSystem hgLe2 EffectiveBoundStatement NumberFieldGaloisIndex BoundedIndexNonvanishingSubgroup UnipotentCriterion LocalAlignmentMatrices CentralizerSeparabilityBound CentralIdempotentDecomposition CompatibleSystemsExist)
open SubdataAndModularForms (hMem8)
theorem bounds_of_trace_descent (hIndex2 : NumberFieldGaloisIndex) {c : ℕ} (h : PureShimuraBounds2.Setup6.globalConst c) : PureShimuraBounds2.UniformConstantBounds.shiftAuxConst c := fun k _ A τ r p₀ n hrZeroCond ⟨k', _, o⟩ u u' => by
  have := binaryEquiv k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (hgLe2 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, fixing_antitone le_sup_left m⟩, o _ (fixing_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) hrZeroCond
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (hIndex2 k).1] using f⟩
end PureShimura2.BinaryPolynomial2.shift_invariant_of_le
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.shift_invariant_of_le
open Matrix Module PureShimura2.L PureShimura2.LT.A.K PureShimura2.EffectiveLieBound.B Filter
open Algebra (adjoin)
open Transfer4 (RulePiece queryKey Lower2)
open E (ComplexSubfield toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers (spectrumCard EntriesBounded2 hHeightAux4 SpectrumCardAlgebraic Ext)
open PadicLevelBounds (RationalPeriodMap padicVal)
open EffectiveLieBound (CompatibleLAdicSystem hgLe2 EffectiveBoundStatement NumberFieldGaloisIndex BoundedIndexNonvanishingSubgroup UnipotentCriterion LocalAlignmentMatrices CentralizerSeparabilityBound CentralIdempotentDecomposition CompatibleSystemsExist)
open SubdataAndModularForms (hMem8)
variable {S : Scheme2} (coordWeight : BoundedIndexNonvanishingSubgroup) (ne : SpectrumCardAlgebraic) (unipotentCriterion_holds : UnipotentCriterion)
include coordWeight ne unipotentCriterion_holds
theorem bound_of_galois_descent (binaryEncode : PureShimuraBounds2.Setup6.traceDescentBounds) (D : Datum2) (l : ℕ) [Fact l.Prime] {c : ℕ} (h : PureShimuraBounds2.Setup6.torsionFiberConst (Fin D.n) l (2 * D.n ^ 2) 1 c) :
    PureShimuraBounds2.UniformConstantBounds.primeShiftConst D l c := by
  have q := binaryEncode D.n 1
  simp only [PureShimuraBounds2.Setup6.rowSchedule, one_mul, sub_self, add_zero] at q
  intro C k y R i G p hEvMem
  obtain ⟨τ, u, v⟩ := exists_max_of_bounded (S := K R (l ^ 2)) (ev R i) (fun _ => spectrum_card_le_dimension _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hEvMem τ
  obtain ⟨Q, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, ack_iterate_bound, e0, hGen15, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => coeffValLe_of_mem_kernel_prime_pow (p g.2)) inferInstance
    (by simp) fun _ => ⟨cartanForm_map_one, ⟨_, w⟩, complement_mul_add⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, hGen15 _ trivial fun u v => (coeffValLe_of_mem_kernel_prime_pow b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ ack_iterate_bound)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (ev_pow_eq i unipotentCriterion_holds u o).ge).trans (theta_structure_properties ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
end PureShimura2.BinaryPolynomial2.shift_invariant_of_le
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.B
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open SubdataAndModularForms (hMem8)
variable {S : Scheme2}
theorem uniform_bound_of_descent_bound {D : Datum2} {c n : ℕ} (h : PureShimuraBounds2.Setup6.conductorInertiaConst S D c n) : PureShimuraBounds2.UniformConstantBounds.tensorBoxConst S D (c + 4 * (n ^ 2 + 1) + 1) := by
  intro y k η R N X a b hPos13 p q
  obtain ⟨r, hrZeroCond, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_matrix_zmod n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos hrZeroCond o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (mem_kernel_iff_sameValueAt (pow_pos hPos13 j) m).2 (h _ q O σ γ (pow_pos hPos13 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, hPos13.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (mem_fixing_subgroup_iff2.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine add_le_pow_succ_add (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (pow_le_pow_mul5 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd hPos13 N.prod_primeFactors_dvd) _)
end PureShimura2.EffectiveLieBound.B
end
end
section

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.IsAdStable
open Matrix Complex PureShimura2.L PureShimura2.HasPermutationExpansion Polynomial Submodule
open Lie (monoElt)
open scoped ComplexOrder
variable {D : Datum2} {y : Vec2 D.n ℝ} {T U V A B : RationalSubspace D.n} {v : Vec2 D.n ℚ}
theorem factorial_constant_bound (a2 : Siegel2.F.GaloisTransitivity) (D : Datum2) : PureShimuraBounds2.UniformConstantBounds.binaryTransferConst D (D.n.factorial * (1 + D.n ^ 2)) := by
  intro y hy
  obtain ⟨a, hAMem, b, hBMem, e⟩ := mem_sup.1 (realSpan_sup.le (realSpan_le_realSpan_iff.2 (reduce2 hy).ge (admissible_minimal_subspace hy).2.2))
  have k := ad_bounded_eigen_scaled hy hAMem hBMem e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := embed2 (span ℂ {z ∈ degreeBlock (traceOrthogonalCenter y) | residualTerm2 c (ad D.L ℂ z)})
  have l : Q ≤ traceOrthogonalCenter y := fun x m => cast_mem_realSpan_iff.1 (complexify_mem_iff_mem_real.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ degreeBlock Q := dual_apply_sum_mul_eval (fun _ => PureShimura2.scaleFactor5.SpecialPointStructure.rational_of_galois_fixed a2) (W := span ℂ {z ∈ degreeBlock (traceOrthogonalCenter y) | residualTerm2 c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨galois_mem_complexBlock τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], residualTerm2,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : Vec2 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← complexify_ratCast2] at m ⊢; exact genericFiberMap ((q x).2 m)
  have l' : Q ⊔ D.shiftDerivation (D.partner y) ≤ D.partner y := sup_le (l.trans inf_le_left) (complexDimension2 hy)
  have s : D.partner y ≤ Q ⊔ D.shiftDerivation (D.partner y) := sInf_le ⟨fun _ a _ b => mem_sup_right (ad_mem_bracketSpan (l' a) (l' b)),
    realSpan_sup.ge (mem_sup.2 ⟨a, complexify_mem_iff_mem_real.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (complexify_mem_iff_mem_real.2 hAMem)), k⟩)))), b, hBMem, e⟩)⟩
  refine span_le_of_real_mem fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, hWidthBound, rfl⟩ := mem_sup.1 (s m.1)
  rwa [eq_zero_of_bracketSpan_center hy hWidthBound ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]
end PureShimura2.BinaryPolynomial2.IsAdStable
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex PureShimura2.L PureShimura2.BinaryPolynomial2 Polynomial
open scoped Kronecker
variable {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n}
theorem power_constant_bound (w : WeylCompleteReducibility) (a2 : Siegel2.F.GaloisTransitivity) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (D : Datum2) :
    True ∧ PureShimuraBounds2.UniformConstantBounds.binaryHeightConst D (4 * ((D.n + 1) ^ D.n * 2)) := ⟨trivial, fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, hOneLeZ2, dvd_of_hat_eq_zero, hDetNe22, p⟩ := pre w a2 overflow_le_bucket_capacity minLie h
    obtain ⟨E, -⟩ := copyIndex S S' hOneLeZ2 dvd_of_hat_eq_zero hDetNe22
    obtain ⟨τ, -, u⟩ := p.exists_period E
    obtain ⟨r, c⟩ := center2 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩
end PureShimura2.HasPermutationExpansion
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.InFundamentalDomain
open Matrix Complex PureShimura2.L W HasPermutationExpansion
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : LieLattice2 n} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ρ : Vec2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
variable {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n}
theorem constant_bound_implies {S : Scheme2} (pl : CoordinateDenominatorBound) (ge : PrimeToPTorsionGeneration S) {D : Datum2} {U₀ : RationalSubspace D.n} {c : ℕ} (hc : PureShimuraBounds2.UniformConstantBounds.subspaceFirstConst S D U₀ c) : PureShimuraBounds2.UniformConstantBounds.subspaceSecondConst S D U₀ c := by
  intro y hy k η i ho U 𝔢 g ρ τ d r
  obtain ⟨p, b, T, pp, -, hTSpec, le, hs, h⟩ := hc y hy k η i ho 0
  refine ⟨p * b, ⟨Nat.mul_pos pp.pos hTSpec, fun A m cm a sp q O σ qp nd v s => ?_⟩, by exact_mod_cast le⟩
  have := Fact.mk qp
  obtain ⟨P⟩ := (pl q).1
  obtain ⟨e, ⟨e1, -, 𝔱, t1, t2, hT2⟩, e2⟩ := h q P fun z => nd (z ▸ dvd_mul_right _ _)
  obtain ⟨k1_2, -, -, k2⟩ := ge D y k q P i U 𝔢 d
  obtain ⟨C, c1, c2⟩ := (disjoint_center d.2.1).exists_isCompl
  obtain ⟨ρ', r1, r2⟩ : ∃ ρ' : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ, (∀ x : C, ρ' x = 0) ∧ ∀ x : U, ρ' x = ρ x :=
    ⟨LinearMap.ofIsCompl c2 0 (ρ ∘ₗ U.subtype), by simp, by simp⟩
  replace r1 : ∀ x ∈ 𝔢, ρ' x = 0 := fun x m => r1 ⟨x, c1 (d.2.2.2.1 m)⟩
  replace r2 : ∀ x ∈ U, ρ' x = ρ x := fun x m => r2 ⟨x, m⟩
  have x1 := guardedPhi_bracket_complex (L := D.L) ρ' (V := 𝔢 ⊔ U) ((Submodule.forall_mem_sup _ _).2 fun a p b q => (Submodule.forall_mem_sup _ _).2
    fun a' p' b' q' => by
      rw [ad_add, add_mulVec, mulVec_add, mulVec_add, mem_centralizer_iff2.1 (d.2.2.2.1 p') b q, ad_mul_vec_antisymm a b', mem_centralizer_iff2.1 (d.2.2.2.1 p) b' q']
      simp only [map_add, neg_zero, map_zero, r1 _ p, r1 _ p', r1 _ (d.1.1.1.2.1 a p a' p'), r2 _ q, r2 _ q',
        r2 _ (d.2.1.1.2.1 b q b' q'), zero_add, (r.2.2.2.1 b q).2 b' q'])
  have sl : hSignSq (S.C D) k y P ≤ degreeBlock (𝔢 ⊔ U) := d.2.2.1 ▸ inf_le_left
  have ul : degreeBlock U ≤ degreeBlock (𝔢 ⊔ U) := Submodule.span_mono (Set.image_mono (le_sup_right (a := 𝔢)))
  let R := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))
  have ch : ∀ a : ℂ, a ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ↔ Polynomial.aeval a A.charpoly = 0 := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  refine is_galois_of_algebraic_alg_closed v s P hs (fun z => nd (z.mul_left _)) (t := fun x : Fin D.n × Fin D.n × Fin D.n => e x.1 x.2.1 x.2.2)
    (fun x => e2 _ _ _) A.charpoly_monic.ne_zero (fun φ f1 f2 a ha => map_eq_self_of_mem_spectrum k1_2 e1 t1 t2
      (fun s m => hT2 s (Submodule.mem_sup_left m)) (guardedPhi ρ' ℂ) (fun x p z q => x1 x (sl p) z (sl q)) (rep_ext_ring_equiv ρ') φ
      (fun x m => ⟨diagonal_equalizer_stable f1 m, diagonal_equalizer_stable (fun x => φ.symm_apply_eq.2 (f1 x).symm) m⟩) (fun χ => Matrix.ext fun i j => f2 (χ, i, j))
      (A := (Algebra.ofId ℚ ℂ).mapMatrix A) ?_ (fun x p => ?_) (Matrix.ext fun i j => map_ratCast φ.symm _) ((ch a).2 ha))
    ((ch a).1 sp)
  · refine Algebra.adjoin_le (S := ((Algebra.adjoin ℂ _).restrictScalars ℚ).comap (Algebra.ofId ℚ ℂ).mapMatrix) ?_ m
    rintro _ ⟨x, p, rfl⟩
    have := Algebra.adjoin_le (S := (Algebra.adjoin ℂ (guardedPhi ρ' ℂ '' hSignSq (S.C D) k y P)).comap R.symm.toAlgHom) ?_
      (k2 _ (R.toLinearMap ∘ₗ guardedPhi ρ' ℂ) (fun x p => ⟨fun z q => (congrArg R (x1 x (ul p) z (ul q))).trans (by
        rw [map_sub, map_mul, map_mul]; rfl), fun q τ => (map_pow R (guardedPhi ρ' ℂ (τ ∘ x)) 2).symm.trans (by
          rw [← rep_ext_ring_equiv, ← RingEquiv.mapMatrix_apply, ← map_pow, exists_lattice_matrix_factorization r r2 p q, map_zero, map_zero])⟩) _
        (Submodule.subset_span ⟨x, p, rfl⟩))
    · rw [← r2 x p]
      change R.symm (R (guardedPhi ρ' ℂ (permutationTags (countable_algebraicClosure_rat x)))) ∈ Algebra.adjoin ℂ _ at this
      rwa [R.symm_apply_apply, guardedPhi_rat_cast] at this
    rintro _ ⟨_, ⟨-, u⟩, rfl⟩
    obtain ⟨z, q, w, q', rfl⟩ := Submodule.mem_sup.1 u
    refine Algebra.subset_adjoin ⟨z, q, .symm ((R.symm_apply_apply (guardedPhi ρ' ℂ (z + w))).trans ?_)⟩
    rw [map_add, show guardedPhi ρ' ℂ w = 0 from span_le_of_real_mem (W := LinearMap.ker _) (fun x m => by
      rw [LinearMap.mem_ker, guardedPhi_rat_cast, r1 x m, map_zero]) q', add_zero]
  · refine span_le_of_real_mem (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ _ ∘ₗ guardedPhi ρ' ℂ) (LinearMap.mulRight ℂ _ ∘ₗ guardedPhi ρ' ℂ))
      ((Submodule.forall_mem_sup _ _).2 fun a p b q => show _ * guardedPhi ρ' ℂ _ = guardedPhi ρ' ℂ _ * _ from ?_) (sl p)
    rw [guardedPhi_rat_cast, ← map_mul, ← map_mul, map_add, r1 a p, r2 b q, zero_add, cm b q]
end PureShimura2.BinaryPolynomial2.InFundamentalDomain
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2
open Matrix
theorem combined_bound_of_center_and_height {S : Scheme2} (hPlaces3 : CoordinateDenominatorBound) {D : Datum2} {U₀ : RationalSubspace D.n} {c0 height_bound_of_offdiag : ℕ} (hc0 : PureShimuraBounds2.UniformConstantBounds.binaryDegreeConst D c0) (hct : PureShimuraBounds2.UniformConstantBounds.subspaceFirstConst S D U₀ height_bound_of_offdiag) :
    PureShimuraBounds2.UniformConstantBounds.subspaceThirdConst S D U₀ (2 * projectionDenominatorBound D.L c0 + 4 * height_bound_of_offdiag) := by
  have hdk := killing_det_ne_zero5 D.L D.y₀ D.mem
  intro y hy k η hBounds2 hSmall29
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η hBounds2 hSmall29 1
  obtain ⟨p', b', s', hp', hpp', hb', hBSpec2, -, hP'⟩ := hct y hy k η hBounds2 hSmall29 p
  have hV := (hc0 y hBounds2.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ wronskianProductTerm, (wronskianProductTerm = b ∨ wronskianProductTerm = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → SquareMatrix D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, IsIntegralMatrix2 O ((wronskianProductTerm : ℂ) • e χ)) ∧ ∀ s ∈ degreeBlock (traceOrthogonalCenter y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (hPlaces3 l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases hLEqP : l = p
    · obtain ⟨e, ⟨he, hIntegral61, 𝔱, -, -, hMinRank⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans hLEqP))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, hIntegral61, fun s hs => hMinRank s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, hIntegral61, 𝔱, -, -, hMinRank⟩, -⟩ := hP l P hLEqP
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, hIntegral61, fun s hs => hMinRank s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, hNPos, hNBound24, hNSpec⟩ := exists_bounded_projection_scale D.L hdk (traceOrthogonalCenter y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨hNPos, hNSpec⟩, ?_⟩
  have hη : 0 ≤ η := hSmall29.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have hPrimeBound : ∀ (q wronskianProductTerm : ℕ), q.Prime → (q : ℝ) * wronskianProductTerm ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ height_bound_of_offdiag →
      (wronskianProductTerm : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ height_bound_of_offdiag := by
    intro q wronskianProductTerm hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) wronskianProductTerm]
  have hK : (projectionDenominatorBound D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ projectionDenominatorBound D.L c0 := by
    calc (projectionDenominatorBound D.L c0 : ℝ) ≤ 2 ^ projectionDenominatorBound D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (projectionDenominatorBound D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast hNBound24
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ projectionDenominatorBound D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ height_bound_of_offdiag) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ height_bound_of_offdiag) ^ 2 := by
        gcongr
        · exact hPrimeBound p b hp (by exact_mod_cast hpb)
        · exact hPrimeBound p' b' hp' (by exact_mod_cast hBSpec2)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * projectionDenominatorBound D.L c0 + 4 * height_bound_of_offdiag) := by ring

end PureShimura2.BinaryPolynomial2
end
end
section

set_option autoImplicit false
namespace PureShimura2.BinaryPolynomial2
theorem total_bound_of_components {S : Scheme2} {D : Datum2} {U₀ : RationalSubspace D.n} {sizeConst3 ce cc cast_ad_eq_ad : ℕ} (hcs : PureShimuraBounds2.UniformConstantBounds.binaryDegreeConst D sizeConst3) (hce : PureShimuraBounds2.UniformConstantBounds.periodWitnessBound S D ce)
    (hcc : PureShimuraBounds2.UniformConstantBounds.subspaceThirdConst S D U₀ cc) (hca : PureShimuraBounds2.UniformConstantBounds.subspaceFourthConst S D U₀ cast_ad_eq_ad) : PureShimuraBounds2.UniformConstantBounds.domainConstantCondition S D U₀ (cc + ce + cast_ad_eq_ad) := by
  intro y hy k η hBounds2 hSmall29
  obtain ⟨⟨𝔢, U, hDecomp⟩, -, -, hDecompConclusion⟩ := hcs y hBounds2.1
  obtain ⟨N, hN, hNBound24⟩ := hcc y hy k η hBounds2 hSmall29
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 hBounds2 hSmall29 hDecomp.1
  obtain ⟨N'', hAuxNSpec, hAuxNLe⟩ := hca y hy k η hBounds2 hSmall29 U 𝔢 hDecomp
  refine ⟨N * N' * N'', (hDecompConclusion 𝔢 U hDecomp).2.2 N N' N'' hN hN' hAuxNSpec, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := hSmall29.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul hNBound24 hN'le (by positivity) (pow_nonneg hX _)) hAuxNLe (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))


end PureShimura2.BinaryPolynomial2
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.shift_invariant_of_le
open Matrix Module PureShimura2.L PureShimura2.LT.A.K PureShimura2.EffectiveLieBound.B Filter
open Algebra (adjoin)
open Transfer4 (RulePiece queryKey Lower2)
open E (ComplexSubfield toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers (spectrumCard EntriesBounded2 hHeightAux4 SpectrumCardAlgebraic Ext)
open PadicLevelBounds (RationalPeriodMap padicVal)
open EffectiveLieBound (CompatibleLAdicSystem hgLe2 EffectiveBoundStatement NumberFieldGaloisIndex BoundedIndexNonvanishingSubgroup UnipotentCriterion LocalAlignmentMatrices CentralizerSeparabilityBound CentralIdempotentDecomposition CompatibleSystemsExist)
open SubdataAndModularForms (hMem8)
variable {S : Scheme2} (coordWeight : BoundedIndexNonvanishingSubgroup) (ne : SpectrumCardAlgebraic) (unipotentCriterion_holds : UnipotentCriterion)
include coordWeight ne unipotentCriterion_holds
variable (vanishing_of_lattice_translates : BoundedFrobeniusPrime → EffectiveBoundStatement) (hIndex2 : NumberFieldGaloisIndex) (main_step_holds : LocalAlignmentMatrices) (x : Ext S)
include vanishing_of_lattice_translates hIndex2 main_step_holds x
omit coordWeight ne unipotentCriterion_holds vanishing_of_lattice_translates hIndex2 main_step_holds x in
theorem exists_row_schedule_bound (I K a b b' c c' n : ℕ) (_ : I ≤ R₀) (_ : K ≤ R₀) (_ : a ≤ R₀) (_ : b ≤ R₀) (_ : b' ≤ R₀) (_ : c ≤ R₀) (_ : c' ≤ R₀)
    (_ : n ≤ R₀) : ∃ e, PureShimuraBounds2.Setup6.rowSchedule (fun _ : True => polynomial_growth_bound I K a b b' c c' n) e ∧ e ≤ PureShimuraBounds2.A 30 R₀ :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (pow_le_pow_mul5 (add_le_pow_succ_add x (add_le_pow_succ_add x (add_le_pow_succ_add x (mul_le_pow_add7 x (J.trans (natCast_le_pow_self3 x I)) d) (add_le_pow_succ_add x s (add_le_pow_succ_add x t (add_le_pow_succ_add x t' (u.trans (natCast_le_pow_self3 x K))))))
      (one_le_two.trans x')) x') c)
    mul_le_pow_add7 x p (B.trans (pow_le_pow_mul5 (mul_le_pow_add7 x x' (mul_le_pow_add7 x (N.trans (pow_le_pow_mul5 p c')) (N'.trans (pow_le_pow_mul5 p c')))) n)), (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))⟩
end PureShimura2.BinaryPolynomial2.shift_invariant_of_le
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.shift_invariant_of_le
open Matrix Module PureShimura2.L PureShimura2.LT.A.K PureShimura2.EffectiveLieBound.B Filter
open Algebra (adjoin)
open Transfer4 (RulePiece queryKey Lower2)
open E (ComplexSubfield toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers (spectrumCard EntriesBounded2 hHeightAux4 SpectrumCardAlgebraic Ext)
open PadicLevelBounds (RationalPeriodMap padicVal)
open EffectiveLieBound (CompatibleLAdicSystem hgLe2 EffectiveBoundStatement NumberFieldGaloisIndex BoundedIndexNonvanishingSubgroup UnipotentCriterion LocalAlignmentMatrices CentralizerSeparabilityBound CentralIdempotentDecomposition CompatibleSystemsExist)
open SubdataAndModularForms (hMem8)
variable {S : Scheme2} (coordWeight : BoundedIndexNonvanishingSubgroup) (ne : SpectrumCardAlgebraic) (unipotentCriterion_holds : UnipotentCriterion)
include coordWeight ne unipotentCriterion_holds
variable (vanishing_of_lattice_translates : BoundedFrobeniusPrime → EffectiveBoundStatement) (hIndex2 : NumberFieldGaloisIndex) (main_step_holds : LocalAlignmentMatrices) (x : Ext S)
include vanishing_of_lattice_translates hIndex2 main_step_holds x
theorem sizeCeiling_bound (kf : PureShimuraBounds2.K.boundedPrimitiveElementStatement) (binaryEncode : PureShimuraBounds2.Setup6.traceDescentBounds) (a2 : Siegel2.F.GaloisTransitivity) (log : GeometricPointStabilizers.LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (main_of_bounds : CentralizerSeparabilityBound) (mk : CompatibleSystemsExist) (size2 : LogarithmExistence)
    (sum_product_of_injective_placement : CoordinateDenominatorBound) (hSurj12 : poincareSeriesConvergence) (conditional_inputs_of_aux_inputs : LadicLieAlgebraProperties S) (gen : PrimeToPTorsionGeneration S) {D : Datum2} {U₀ : RationalSubspace D.n} (i₀ : PureShimuraBounds2.Setup6.ParameterBoundsSetup S D U₀ R₀) (e₀ : PureShimuraBounds2.UniformConstantBounds.BoundedAuxiliaryConstants S D R₀) :
    ExistsAckBounded 40 R₀ (PureShimuraBounds2.UniformConstantBounds.subspaceFirstConst S D U₀) := by
  have s := i₀.selectionMatrix
  have n₀ := i₀.sz.1
  obtain ⟨r₀, r₁, _, r2, hundred_le_lam, ⟨c, c', c₂, ζ, z₀, c0, az, hIgnore⟩, -⟩ := i₀.hIgnore
  obtain ⟨-, ⟨c₀, c₃, hC0Spec⟩, ⟨c₁, c₄, hRelation3⟩, ⟨cp, hCp, pl⟩, a, a₀, st⟩ := e₀
  obtain ⟨_, id⟩ := main_of_bounds D
  obtain ⟨_, hSurj12⟩ := hSurj12 D
  replace st := @bound_of_galois_descent coordWeight ne unipotentCriterion_holds binaryEncode D 3 _ _ st
  obtain ⟨b, b₀, hBSpec⟩ : ExistsAckBounded 6 R₀ (PureShimuraBounds2.UniformConstantBounds.tensorBoxConst S D) := by
    obtain ⟨c, _, n, _, h⟩ := i₀.x_of_ground_relation_and_m
    exact ⟨_, (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide)), @uniform_bound_of_descent_bound _ _ _ _ h⟩
  replace pl := bounds_of_trace_descent hIndex2 pl
  dsimp only [PureShimuraBounds2.UniformConstantBounds.primeShiftConst, PureShimuraBounds2.UniformConstantBounds.tensorBoxConst, PureShimuraBounds2.UniformConstantBounds.shiftAuxConst, PureShimuraBounds2.Setup6.rowSchedule] at st hBSpec pl
  obtain ⟨i⟩ := (sum_product_of_injective_placement 3).1
  have hZetaMem := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨-, -, -, -, -, -, -, f₀⟩ := kf R₀ {ζ} B₀ (by rintro _ rfl; exact z₀)
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := binaryEquiv F
  obtain ⟨f₁, f₂⟩ := f₀
  obtain ⟨r', r₂, r1, u'⟩ : ∃ r ≤ PureShimuraBounds2.A 1 R₀, 0 < r ∧ EffectiveLieBound.IsFixedByInertia r (hgLe2 F) := ⟨_, by
    rw [Int.abs_eq_natAbs] at f₂; exact_mod_cast f₂, Int.natAbs_pos.2 (NumberField.discr_ne_zero F), (hIndex2 F).2⟩
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  obtain ⟨e, h, e₁⟩ := exists_row_schedule_bound (PureShimuraBounds2.Setup6.hundred_le_lam (j := 10) B₀) (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀
    (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c' (D.n ^ 2) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | with_reducible (first | apply PureShimuraBounds2.Setup6.ad B₀ | apply PureShimuraBounds2.Setup6.segmentProfile B₀ | apply PureShimuraBounds2.Setup6.scale2 B₀ | apply PureShimuraBounds2.Setup6.toPoint2 B₀ | apply PureShimuraBounds2.UniformConstantBounds.orbitPoint) | exact PureShimuraBounds2.Setup6.constantLift B₀ (by decide))
  refine ⟨e, e₁.trans_eq PureShimuraBounds2.Setup6.A_comp_eq_add, fun y hy k η hi' hh' p₀ => ?_⟩
  obtain ⟨k₀, _, hDisc, hi, hh, hDegBound⟩ := hC0Spec y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have hFirst := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) hDisc
  generalize hX : finrank ℚ k + η + 2 = X at hDegBound ⊢
  have hTwoLeX : 2 ≤ X := by linarith
  have hSumLe : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 hFirst]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := hBSpec R _ _ hi hh M0 hSumLe ((natCast_le_pow_self3 hTwoLeX _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, hrZeroCond, hRSpec, hRelation3⟩ := hRelation3 y k₀ _ hi hh
  have o : PolynomialAction (K R (3 ^ 2 * r₀) ⊓ (hgLe2 F).subgroupOf (hgLe2 k₀)) := (kernel_open R M0).polynomialAction_inf ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, hA4, ack_iterate_bound, hGen15⟩ := st R i.j _ (inf_le_left.trans (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _))) (o.stepIndex hIndex2)
  have hDiscPos := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, scaled_n_one_le_k_zero_mul_two_pow_T, a_mul_n_one_le_tag_capacity, first_index_card_le_two_pow_T, first_size_le_two_pow_T, first_construction_cost_le_size, hFirstBound⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.polynomialAction_inf (kernel_open R (pow_pos three_pos j))).mono ack_iterate_bound) (inertiaFixed_mono_dvd (hIndex2 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      ack_iterate_bound ⟨⟨congruenceSubgroup_le_of_dvd (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        congruenceSubgroup_le_of_dvd (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have hIndexDvd := lt_prime_of_factorial_dvd w first_index_card_le_two_pow_T ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, hMulMem⟩ := mul_mem a1 (a2' scaled_n_one_le_k_zero_mul_two_pow_T)
  replace hGen15 := hGen15 g scaled_n_one_le_k_zero_mul_two_pow_T
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, hIgnore, -, ce, -⟩ := hIgnore p w y γ a_mul_n_one_le_tag_capacity (hundred_le_lam y hi.1 hy) ((mem_kernel_iff_sameValueAt (by omega) mk).1 (congruenceSubgroup_le_of_dvd (dvd_mul_left _ _) m1))
    (by omega) (first_construction_cost_le_size ▸ mem_fixing_subgroup_iff2.1 hMulMem _ hZetaMem) (hRelation3 p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) first_index_card_le_two_pow_T) (first_construction_cost_le_size ▸ mem_fixing_subgroup_iff2.1 σ.2)) (first_construction_cost_le_size ▸ mk)
  obtain ⟨θ, e1, e2, dual_pairing_bound_of_tensor_power, ⟨n, n1, j', iSup_fin_two_eq_max⟩, n', sampleDegrees, hPeriod, hPeriodAux⟩ := ce x.ar.1
  obtain ⟨frobElement, -, g1, g2, ⟨_, -, hFrobFix⟩, -⟩ := hIgnore.frob
  have hFixed : realMatrix δ *ᵥ z = z := realSpan_le_iff (W := (realMatrix δ).mulVecLin.eqLocus .id).2 (fun a h => (realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (g2 a h))) hIgnore.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (realMatrix θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (map_mem_adjoin (Rat.castHom ℝ) e1) ((PadicLevelBounds.AdelicCongruence.isHom_intMatrixToReal (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) hFixed)).symm
  obtain ⟨sep, -⟩ := id z hIgnore.tor.1.1 θ n n' (p ^ j') dual_pairing_bound_of_tensor_power.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((hScalarAction D).1 𝔱 δ (Submodule.ext fun b =>
      mem_centralizer_iff2.trans (hIgnore.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 hFrobFix.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) iSup_fin_two_eq_max hPeriod hPeriodAux
  obtain ⟨β, 𝒮, hBetaPos, hBetaLower, hBetaBound, hBetaAux2⟩ := small a2 w.hp.1 (mem_periods_of_mem_domain hIgnore.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (realMatrix θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((PadicLevelBounds.AdelicCongruence.isHom_intMatrixToReal (Rat.castHom ℝ) dual_pairing_bound_of_tensor_power.1).killingMatrix2 (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ iSup_fin_two_eq_max.2.1.isUnit.map _)))) sep iSup_fin_two_eq_max hPeriod hPeriodAux
  refine ⟨p, β, 𝒮, w.hp.1, first_size_le_two_pow_T, hBetaPos, ?_, hBetaBound, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hFirstBound
    refine h X _ _ _ _ _ _ _ _ _ _ hTwoLeX (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (hRSpec.trans (pow_le_pow_mul5 hSumLe c₁))
      (Real.log_le_self (by positivity)) hFirstBound (by exact_mod_cast n1) (by exact_mod_cast sampleDegrees) hBetaLower
    exact_mod_cast hA4.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (kernel_index_le R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (hIndex2 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := main_step_holds D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk hIgnore
  obtain ⟨W, -, hWidthBound, -, hWBound, -⟩ := t l lp
  obtain ⟨W', -, hWidthAux, -, hWBound3, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, hInitialBound, hValBound, v6⟩ := hBetaAux2 l P W lp hWidthBound.1.1 hWidthBound.2.1 hWidthBound.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (kernel_index_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := exists_pow_adjoin_ad_equiv size2 P log h
  rw [← pow_mul, ← pow_mul] at complement_mul_add theta_structure_properties
  replace complement_mul_add := mem_adjoin_trans (v6 _ (pow_mem (map_mem_adjoin (Rat.castHom ℂ) e2) _) _ (semiconjBy_pow_map P.j hWBound (m * m'))) complement_mul_add
  have hApprox := spectrumCard_ad_le_of_ev_bound size2 P (ev_bound_transfer_all_primes coordWeight ne unipotentCriterion_holds vanishing_of_lattice_translates hIndex2 main_step_holds x s hy R i.j hi hh hGen15 l P.j)
  rw [← ev_pow_eq i.j unipotentCriterion_holds (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 frobElement) (mul_pos o o')), ev_pow_eq_of_conj _ hWidthAux hWBound3, ← ev_pow_eq_of_conj P.j hWidthBound hWBound] at hApprox
  rw [← (conditional_inputs_of_aux_inputs D y k₀ l P hi).2.2 k hDisc inferInstance] at cartanForm_map_one hApprox
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := hSurj12 y hi.1
  obtain ⟨hu, hGen, -⟩ := conditional_inputs_of_aux_inputs D y k l P hi'
  obtain ⟨k1_2, k2, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨hResult, hOneLeZ2, dvd_of_hat_eq_zero, hDetNe22⟩ := exists_subalgebra_in_adjoin_ad hu hGen rfl k1_2 k2 s1 s2 cartanForm_map_one (v1.of_dist_le2 complement_mul_add) fun b q => (hApprox b q).trans (spectrum_ncard_adjoin_le theta_structure_properties)
  exact ⟨ε, ⟨v2, v3, hResult, hOneLeZ2, dvd_of_hat_eq_zero, fun s q => hValBound _ (mem_adjoin_trans complement_mul_add (hDetNe22 s q))⟩, hInitialBound⟩
end PureShimura2.BinaryPolynomial2.shift_invariant_of_le
end
end
