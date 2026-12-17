/- Reading edition
Reduces linear relations to relations with constant coefficients, builds duals on
tensor-type products, controls derivations of determinant expansions, and analyses
composita of embedded copies of a field.
-/

import P.AdditionalResults.J.JacobianHeightValuationBounds
import P.AdditionalResults.T.TensorLiftsOfFieldEmbeddings
import P.AdditionalResults.L.LinearlyDisjointBaseChangeDescent

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds2.JacobianHeightBounds
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set Module
open Coordinates4 (Qbar)
variable {k F K L M I ι σ τ : Type} [Field k] [Field F] [Field K] [Field L] [Field M]
section
variable [Algebra k L] [Algebra F L] {δ : τ → Derivation k L L} {W E : IntermediateField F L} (hW : ∀ i, ∀ a ∈ W, δ i a ∈ W) {v : ι → L} (hWitness : ∀ i a, δ i (v a) = 0)
include hW hWitness
theorem exists_constant_relation_of_relation (s : Finset ι) : ∀ w : ι → L, (∀ a ∈ s, w a ∈ W) → ∑ a ∈ s, w a * v a = 0 → (∃ a ∈ s, w a ≠ 0) →
    ∃ c : ι → L, (∀ a ∈ s, c a ∈ W ∧ ∀ i, δ i (c a) = 0) ∧ ∑ a ∈ s, c a * v a = 0 ∧ ∃ a ∈ s, c a ≠ 0 := by
  classical
  induction s using Finset.strongInduction with | _ s ih => ?_
  rintro w m z ⟨a₀, s0, hSumZero⟩
  have z' : ∑ a ∈ s, w a / w a₀ * v a = 0 := by simp only [div_mul_eq_mul_div, ← Finset.sum_div, z, zero_div]
  by_cases h : ∀ a ∈ s, ∀ i, δ i (w a / w a₀) = 0
  · exact ⟨_, fun a p => ⟨div_mem (m a p) (m _ s0), h a p⟩, z', a₀, s0, div_ne_zero hSumZero hSumZero⟩
  push Not at h
  obtain ⟨a₁, s1, i, n⟩ := h
  have o : δ i (w a₀ / w a₀) = 0 := by rw [div_self hSumZero, Derivation.map_one_eq_zero]
  obtain ⟨c, p, q, a, r, r'⟩ := ih _ (Finset.erase_ssubset s0) (fun a => δ i (w a / w a₀)) (fun a p => hW i _ (div_mem (m a (Finset.mem_of_mem_erase p)) (m _ s0))) (by
    have := congrArg (δ i) z'
    rw [map_sum, map_zero] at this
    rw [Finset.sum_erase _ (by rw [o, zero_mul]), ← this]
    exact Finset.sum_congr rfl fun a _ => by rw [Derivation.leibniz, hWitness, smul_zero, zero_add, smul_eq_mul, mul_comm]) ⟨a₁, Finset.mem_erase.2 ⟨fun e => n (e ▸ o), s1⟩, n⟩
  refine ⟨Function.update c a₀ 0, fun a t => ?_, ?_, a, Finset.mem_of_mem_erase r, by rwa [Function.update_of_ne (Finset.ne_of_mem_erase r)]⟩
  · rw [Function.update_apply]
    split_ifs with e
    exacts [⟨zero_mem _, fun _ => map_zero _⟩, p a (Finset.mem_erase.2 ⟨e, t⟩)]
  · rw [← Finset.sum_erase _ (a := a₀) (by simp)]
    exact (Finset.sum_congr rfl fun a t => by rw [Function.update_of_ne (Finset.ne_of_mem_erase t)]).trans q
theorem mem_constants_of_ratio (hE : E ≤ W) (hF : ∀ a ∈ W, (∀ i, δ i a = 0) → a ∈ E) {w : L} (hw : w ∈ W) (s : Finset ι) : ∀ p q : ι → L, (∀ a ∈ s, p a ∈ E ∧ q a ∈ E) →
    ∑ a ∈ s, p a * v a = w * ∑ a ∈ s, q a * v a → ∑ a ∈ s, q a * v a ≠ 0 → w ∈ E := by
  classical
  induction s using Finset.strongInduction with | _ s ih => ?_
  intro p q m e n
  by_cases h : ∃ a ∈ s, p a - w * q a ≠ 0
  · obtain ⟨c, hc, z, a₀, s0, c0⟩ := exists_constant_relation_of_relation hW hWitness s _ (fun a t => sub_mem (hE (m a t).1) (mul_mem hw (hE (m a t).2))) (by rw [CommonExtensionBounds.ratio_scalar_descends, e, sub_self]) h
    have hcMemE : ∀ a ∈ s, c a ∈ E := fun a t => hF _ (hc a t).1 (hc a t).2
    have r : ∀ p : ι → L, ∑ a ∈ s.erase a₀, (p a - p a₀ / c a₀ * c a) * v a = ∑ a ∈ s, p a * v a := fun p => by
      rw [Finset.sum_erase _ (by rw [div_mul_cancel₀ _ c0, sub_self, zero_mul]), CommonExtensionBounds.ratio_scalar_descends, z, mul_zero, sub_zero]
    refine ih _ (Finset.erase_ssubset s0) _ _ (fun a t => ?_) ((r p).trans (e.trans (by rw [r q]))) ((r q).trans_ne n)
    have t := Finset.mem_of_mem_erase t
    exact ⟨sub_mem (m a t).1 (mul_mem (div_mem (m _ s0).1 (hcMemE _ s0)) (hcMemE a t)), sub_mem (m a t).2 (mul_mem (div_mem (m _ s0).2 (hcMemE _ s0)) (hcMemE a t))⟩
  · push Not at h
    obtain ⟨a, t, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    rw [eq_div_of_mul_eq (left_ne_zero_of_mul z) (sub_eq_zero.1 (h a t)).symm]
    exact div_mem (m a t).1 (m a t).2
end
theorem derivation_mem_of_span [Algebra k L] [Algebra F L] (δ : Derivation k L L) {W : IntermediateField F L} (b : ∀ c, δ (algebraMap F L c) ∈ W) {ψ : ι → W} {J : L} (hJNeZero4 : J ≠ 0)
    (top : adjoin F {a | ∃ i i', a = ψ i / ψ i'} = ⊤) (h : ∀ i, δ (J * ψ i) ∈ span F (range fun i => J * ψ i)) : ∀ a ∈ W, δ a ∈ W := by
  have h' : ∀ i, ∃ w ∈ W, J * w = δ (J * ψ i) := fun i => (span_le (p := W.toSubmodule.map (LinearMap.mulLeft F J))).2 (range_subset_iff.2 fun i => ⟨_, (ψ i).2, rfl⟩) (h i)
  refine fun a m => adjoin_induction F (p := fun (a : W) _ => δ a ∈ W) ?_ b (fun x y _ _ p q => ?_) (fun x _ p => ?_) (fun x y _ _ p q => ?_) (top.ge trivial : (⟨a, m⟩ : W) ∈ _)
  · rintro _ ⟨i, i', rfl⟩
    obtain ⟨w, p, e⟩ := h' i
    obtain ⟨w', p', e'⟩ := h' i'
    rw [IntermediateField.coe_div, ← mul_div_mul_left _ _ hJNeZero4, δ.leibniz_div, ← e, ← e']
    convert mul_mem (pow_mem (inv_mem (ψ i').2) 2) (sub_mem (mul_mem (ψ i').2 p) (mul_mem (ψ i).2 p')) using 1
    simp only [smul_eq_mul, mul_inv]
    generalize (ψ i' : L)⁻¹ = y
    field_simp
  · exact (map_add δ x.1 y.1).symm ▸ add_mem p q
  · exact (δ.leibniz_inv x.1).symm ▸ mul_mem (neg_mem (pow_mem (inv_mem x.2) 2)) p
  · exact (δ.leibniz x.1 y.1).symm ▸ add_mem (mul_mem x.2 q) (mul_mem y.2 p)
theorem derivation_prod4 [Algebra k L] [DecidableEq ι] (θ : Derivation k L L) (s : Finset ι) (f : ι → L) : θ (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * θ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s n ih =>
    rw [Finset.prod_insert n, θ.leibniz, ih, Finset.sum_insert n, Finset.erase_insert n, smul_eq_mul, smul_eq_mul, add_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i m => ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem m n).symm, Finset.prod_insert fun h => n (Finset.mem_of_mem_erase h), mul_assoc]
theorem isAlgebraic_of_pow_mul_mem_fg [Algebra k F] {U : Submodule k F} (u : U.FG) {h x : F} (h0 : h ≠ 0) (m : ∀ i ≤ finrank k U, h * x ^ i ∈ U) : IsAlgebraic k x := by
  by_contra t
  have := Module.Finite.iff_fg.2 u
  have a := (((Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 t))).map'
    (LinearMap.mulLeft k h) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ h0))).comp _ (Fin.val_injective (n := finrank k U + 1))
  have := (LinearIndependent.of_comp (v := fun i : Fin (finrank k U + 1) => (⟨_, m i i.is_le⟩ : U)) U.subtype (by
    convert a using 1
    ext i
    simp [Polynomial.aeval_monomial])).fintype_card_le_finrank
  simp at this
theorem exists_dual_eq {V : Type} [AddCommGroup V] [Module F V] {v : ι → V} (h : LinearIndependent F v) (c : ι → F) : ∃ Φ : Dual F V, ∀ i, Φ (v i) = c i := by
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination F v).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  refine ⟨Finsupp.linearCombination F c ∘ₗ g, fun i => ?_⟩
  have : g (v i) = .single i 1 := by simpa using LinearMap.congr_fun hg (.single i 1)
  simp [this]
section
variable [Algebra F L] [Algebra F M] [Fintype I]
theorem exists_dual_tensor_prod {j : I → L →ₐ[F] M} (h : ∀ (κ : Type) (ψ : κ → L), LinearIndependent F ψ → LinearIndependent F fun J : I → κ => ∏ i, j i (ψ (J i))) (f : I → Dual F L) :
    ∃ Φ : Dual F M, ∀ x : I → L, Φ (∏ i, j i (x i)) = ∏ i, f i (x i) := by
  let e := Basis.ofVectorSpace F L
  obtain ⟨Φ, p⟩ := exists_dual_eq (h _ e e.linearIndependent) fun J => ∏ i, f i (e (J i))
  exact ⟨Φ, MultilinearMap.congr_fun (Basis.ext_multilinear (f := Φ.compMultilinearMap ((MultilinearMap.mkPiAlgebra F I M).compLinearMap fun i => (j i).toLinearMap))
    (g := (MultilinearMap.mkPiAlgebra F I F).compLinearMap f) (fun _ => e) p)⟩
theorem derivation_mem_span_of_det [DecidableEq I] [Algebra k M] {j : I → L → M} (fn : ∀ f : I → Dual F L, ∃ Φ : Dual F M, ∀ x : I → L, Φ (∏ i, j i (x i)) = ∏ i, f i (x i))
    {δ : L → L} {θ : Derivation k M M} (c : ∀ i x, θ (j i x) = j i (δ x)) {ψ : I → L} (li : LinearIndependent F ψ) {μ : F}
    (h : θ (Matrix.of fun a b => j a (ψ b)).det = μ • (Matrix.of fun a b => j a (ψ b)).det) (b : I) : δ (ψ b) ∈ span F (range ψ) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ m => ?_
  have z : ∀ i, φ (ψ i) = 0 := fun i => (mem_dualAnnihilator φ).1 m _ (subset_span ⟨i, rfl⟩)
  choose d hd using fun a => exists_dual_eq li (Pi.single a 1)
  obtain ⟨Φ, p⟩ := fn (Function.update d b φ)
  have e : ∀ x : I → L, Φ (θ (∏ i, j i (x i))) = ∑ a, ∏ i, Function.update d b φ i (Function.update x a (δ (x a)) i) := fun x => by
    rw [derivation_prod4, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← p, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a), Function.update_self, c]
    exact congrArg (fun t => Φ (t * _)) (Finset.prod_congr rfl fun i t => by rw [Function.update_of_ne (Finset.ne_of_mem_erase t)])
  have e' : ∀ π : Equiv.Perm I, Φ (θ (∏ i, j i (ψ (π i)))) = (∏ i ∈ Finset.univ.erase b, d i (ψ (π i))) * φ (δ (ψ (π b))) := fun π => by
    rw [e, Finset.sum_eq_single b (fun a _ n => Finset.prod_eq_zero (Finset.mem_univ b) (by rw [Function.update_self, Function.update_of_ne n.symm, z])) (by simp),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ b), Function.update_self, Function.update_self]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i t => by rw [Function.update_of_ne (Finset.ne_of_mem_erase t), Function.update_of_ne (Finset.ne_of_mem_erase t)])
  have q := congrArg Φ h
  rw [← Matrix.det_transpose, Matrix.det_apply] at q
  simp only [Units.smul_def, map_sum, map_smul, map_zsmul, Matrix.transpose_apply, Matrix.of_apply, e', p] at q
  rw [Finset.sum_eq_single 1 (fun π _ n => ?_) (by simp), Finset.sum_eq_zero fun π _ => ?_] at q
  · simpa [hd] using q
  · rw [Finset.prod_eq_zero (Finset.mem_univ b) (by rw [Function.update_self, z]), smul_zero]
  · obtain ⟨a, s, t⟩ : ∃ a ≠ b, π a ≠ a := by
      by_contra! o
      refine n (Equiv.ext fun a => ?_)
      by_contra t
      obtain rfl : a = b := by_contra fun s => t (o a s)
      exact t (π.injective (o _ t))
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨s, Finset.mem_univ a⟩) (by rw [hd, Pi.single_eq_of_ne t]), zero_mul, smul_zero]
end
theorem exists_restricted_embeddings_generic [Algebra k K] [Algebra k M] [Fintype I] [Finite σ] (j : I → K →ₐ[k] M) {z : σ → K} (hz : IsTranscendenceBasis k z)
    (algebraic_independent_generators : AlgebraicIndependent k fun p : I × σ => j p.1 (z p.2)) : ∃ j' : I → K →ₐ[k] (⨆ i, (j i).fieldRange :), (∀ i a, (j' i a : M) = j i a) ∧ IsIndependentCompositum j' := by
  let j' : I → K →ₐ[k] (⨆ i, (j i).fieldRange :) := fun i => (j i).codRestrict (⨆ i, (j i).fieldRange).toSubalgebra fun a => le_iSup (fun i => (j i).fieldRange) i ⟨a, rfl⟩
  have top : ⨆ i, (j' i).fieldRange = ⊤ := map_injective (val _) (by
    rw [IntermediateField.map_iSup, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    exact iSup_congr fun i => AlgHom.map_fieldRange _ _)
  refine ⟨j', fun _ _ => rfl, top, ?_⟩
  have tb := (AlgebraicIndependent.of_comp (x := fun p : I × σ => j' p.1 (z p.2)) (val _) algebraic_independent_generators).isTranscendenceBasis_iff_isAlgebraic.2
    (FieldTensorLift.isAlgebraic_of_adjoin_eq_top2 _ (S := ⋃ i, range (j' i)) (top_unique (top.ge.trans (iSup_le fun i a h => subset_adjoin _ _ (mem_iUnion.2 ⟨i, h⟩)))) (by
      intro x m
      obtain ⟨i, a, rfl⟩ := mem_iUnion.1 m
      obtain ⟨f, hfSpec, hf⟩ := FieldTensorLift.upper_companion (F := k) (j' i) z (Algebra.adjoin k (range fun p : I × σ => j' p.1 (z p.2))) fun b => Algebra.subset_adjoin ⟨(i, b), rfl⟩
      exact IsAlgebraic.ringHom_of_comp_eq f (j' i).toRingHom (hz.isAlgebraic.isAlgebraic a) hfSpec (RingHom.ext hf)))
  rw [← tb.cardinalMk_eq_trdeg, ← hz.cardinalMk_eq_trdeg]
  simp
theorem valuation_le_of_map_le (f : K →+* L) {O : ValuationSubring K} {O' : ValuationSubring L} (e : O'.comap f = O) {a b : K} (n : b ≠ 0)
    (h : O'.valuation (f a) ≤ O'.valuation (f b)) : O.valuation a ≤ O.valuation b :=
  e ▸ (div_mem_iff_valuation_le4 _ n).1 (show f (a / b) ∈ O' from (map_div₀ f a b).symm ▸ (div_mem_iff_valuation_le4 _ ((map_ne_zero f).2 n)).2 h)
theorem exists_linearIndependent_repr [Algebra k K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L) {g : L} (h : g ∈ span F (range j)) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → F) (κ : ι → K), LinearIndependent k κ ∧ (∀ l, p l ≠ 0) ∧ ∑ l, p l • j (κ l) = g := by
  let e := Basis.ofVectorSpace k K
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((span_le (p := span F (range (j ∘ e)))).2 (range_subset_iff.2 fun a =>
    span_subset_span k F _ (range_comp j e ▸ apply_mem_span_image_of_mem_span j.toLinearMap (e.mem_span a))) h)
  exact ⟨c.support, inferInstance, fun l => c l, fun l => e l, e.linearIndependent.comp _ Subtype.val_injective, fun l => Finsupp.mem_support_iff.1 l.2,
    Finset.sum_coe_sort c.support fun l => c l • j (e l)⟩
section
variable [Algebra F L] [Algebra F M] {r : ℕ} {Λ : Type} [Fintype Λ] (j : Λ × Fin r → L →ₐ[F] M)
theorem monoElt_mul_left (J : L) (x : Fin r → L) : commutator3 (fun i => J * x i) j = (∏ p, j p J) * commutator3 x j := by
  rw [commutator3, commutator3, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [map_mul]
  exact Matrix.det_mul_column _ _
theorem map_monoElt2 {M' : Type} [Field M'] [Algebra F K] [Algebra F M'] (φ : M' →+* M) (j' : Λ × Fin r → K →ₐ[F] M') {ψ : Fin r → K} {x : Fin r → L}
    (h : ∀ p i, φ (j' p (ψ i)) = j p (x i)) : φ (commutator3 ψ j') = commutator3 x j := by
  rw [commutator3, commutator3, map_prod]
  exact Finset.prod_congr rfl fun l _ => (φ.map_det _).trans (congrArg _ (Matrix.ext fun a b => h _ _))
end
theorem bounded_field_representations (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (wp : UniformBounds2.ExistsGrowthProductSection) [Algebra Qbar F] (hFinGenF : FinitelyGeneratedExtension Qbar F) : ForAllTranscendenceBases F fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R),
    RatioGeneratingBasis Ω ψ ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), ForAllIndependentEmbeddings F Ω R (Λ × Fin r) fun _ _ _ _ _ ι => Good F t y ι m c b (g • commutator3 ψ ι) := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hDSpec tb coordForm interp gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds2.FieldTensorLift.exists_finite_transcendenceBasis_of_fg hFinGenF
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra Qbar Ω := ((algebraMap F Ω).comp (algebraMap Qbar F)).toAlgebra
  letI : Algebra Qbar R := ((algebraMap F R).comp (algebraMap Qbar F)).toAlgebra
  haveI : IsScalarTower Qbar F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Qbar Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, c, l, r, b, ψ, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (FinitelyGeneratedExtension.trans hFinGenF hDSpec) (isTranscendenceBasis_sum_elim hs tb) coordForm interp gt
  refine ⟨m, m0, c, l, r, b, ψ, h1, fun Λ _ _ => (h2 Λ).imp fun a g => ⟨g.1, fun L _ _ _ _ ι scale2 D' f' O o => ?_⟩⟩
  letI : Algebra Qbar L := ((algebraMap F L).comp (algebraMap Qbar F)).toAlgebra
  haveI : IsScalarTower Qbar F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Qbar Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  have hTranscBasis2 : IsTranscendenceBasis Qbar (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (isTranscendenceBasis_sum_elim hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ ((Λ × Fin r) × κ))
    convert this using 1
    ext ((i | i) | i)
    exacts [(IsScalarTower.algebraMap_apply F Ω L _).symm, rfl, rfl]
  obtain ⟨D₁, f₁⟩ := exists_homogeneousCoefficients hDualDerivations (FinitelyGeneratedExtension.trans hFinGenF f'.fg) hTranscBasis2
  let e : τ ⊕ (Λ × Fin r) × κ ↪ (σ ⊕ τ) ⊕ (Λ × Fin r) × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have hZComp : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel Qbar F L _ _ _ D₁ D' e f₁ (by rw [hZComp]; exact f') ?_).2 O o _ _ _).1 (g.2 L ι scale2 D₁ f₁ O o.dropUnit)
  rintro ((i | i) | i) hi
  exacts [⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩, (hi ⟨.inl i, rfl⟩).elim, (hi ⟨.inr i, rfl⟩).elim]
variable [CharZero k] [Algebra k L] [Fintype σ] [DecidableEq σ]
theorem jacobianDet_eq_one {z : σ → L} {D : σ → Derivation k L L} (h : ∀ a b, D a (z b) = if a = b then 1 else 0) : map_log_jacobian_det D z = 1 :=
  (congrArg _ (Matrix.ext fun a b => (h a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
theorem heightConductorBound_change_coords (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) {z z' : σ → L} {D D' : σ → Derivation k L L} (a : TranscendenceBasisWithDualDerivations z' D) (b : TranscendenceBasisWithDualDerivations z D') {O : ValuationSubring L} {m : ℕ} {g : L} {γ : O.ValueGroup}
    (h : HasLogJacobianValuationBound D' O m g γ) : HasLogJacobianValuationBound D O m (map_log_jacobian_det D z ^ m * g) γ := h.imp fun u h => ⟨h.1, by
  rw [(logJacobian_eq_mul hDualDerivations a b).2 u, map_mul, map_mul, map_pow, mul_pow, mul_left_comm]
  exact mul_le_mul' le_rfl h.2⟩
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Fintype τ] [DecidableEq τ] {t : τ → F} {D₀ : τ → Derivation k F F} (f₀ : TranscendenceBasisWithDualDerivations t D₀)
section
variable {s : σ → L} {E : τ ⊕ σ → Derivation k L L} (hHomogEDerivs : TranscendenceBasisWithDualDerivations (Sum.elim (algebraMap F L ∘ t) s) E)
include hHomogEDerivs
theorem dual_inr_apply (a b : σ) : E (.inr a) (s b) = if a = b then 1 else 0 := (hHomogEDerivs.dual (.inr a) (.inr b)).trans (by simp)
include f₀
theorem jacobian_sum_elim_split (u : τ → F) (w : σ → L) : map_log_jacobian_det E (Sum.elim (algebraMap F L ∘ u) w) = algebraMap F L (map_log_jacobian_det D₀ u) * map_log_jacobian_det (E ∘ .inr) w := by
  rw [map_log_jacobian_det, map_log_jacobian_det, map_log_jacobian_det, RingHom.map_det, ← Matrix.det_fromBlocks_zero₂₁ _ (Matrix.of fun a b => E (.inl a) (w b))]
  refine congrArg _ (Matrix.ext ?_)
  rintro (i | i) (j | j)
  exacts [(f₀.base_proof hHomogEDerivs _).1 i, rfl, (f₀.base_proof hHomogEDerivs _).2 i, rfl]
theorem up [Fintype ι] {b : ι → F} {m c : ℕ} {g : F} (h : TaggedIndex D₀ m (fun O => ht b O ^ c) g) {O : ValuationSubring L} (hRight14 : IsDiscreteValuationRingOver k O)
    (hIntegralOrDVR : (∀ a, algebraMap F L a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap F L))) :
    HasLogJacobianValuationBound E O m (algebraMap F L g) (ht (algebraMap F L ∘ b) O ^ c * (ht s O ^ (2 * Fintype.card σ)) ^ m) := by
  obtain ⟨u, hu, q⟩ : ∃ u : τ → F, (∀ i, algebraMap F L (u i) ∈ O) ∧
      O.valuation (algebraMap F L g) ≤ ht (algebraMap F L ∘ b) O ^ c * O.valuation (algebraMap F L (map_log_jacobian_det D₀ u)) ^ m := by
    rcases hIntegralOrDVR with o | o
    · refine ⟨t, fun _ => o _, ?_⟩
      rw [jacobianDet_eq_one f₀.dual, map_one, map_one, one_pow, mul_one]
      exact ((O.valuation_le_one_iff _).2 (o _)).trans (one_le_pow₀ (one_le_height7 _ _))
    obtain ⟨u, p, q⟩ := h _ ⟨o, fun c => show algebraMap F L _ ∈ O from IsScalarTower.algebraMap_apply k F L c ▸ hRight14.2 c⟩
    obtain ⟨β, n, -, e⟩ := exists_mem_valuation_eq_height b (O.comap (algebraMap F L))
    beta_reduce at q
    rw [← e, ← map_pow, ← map_pow, ← map_mul] at q
    refine ⟨u, p, (valuation_map_le_of_comap2 _ rfl q).trans ?_⟩
    simp only [map_mul, map_pow]
    refine mul_le_mul' (pow_le_pow_left' ?_ c) le_rfl
    rcases n with rfl | ⟨i, rfl⟩
    exacts [by simpa using one_le_height7 _ _, valuation_le_inv_height (algebraMap F L ∘ b) O i]
  have : ∀ i, ∃ w d, w ∈ O ∧ (∀ a, E (.inr a) w = if a = i then d else 0) ∧ 1 ≤ ht s O ^ 2 * O.valuation d := fun i => by
    rcases O.mem_or_inv_mem (s i) with o | o
    · exact ⟨_, 1, o, fun a => dual_inr_apply hHomogEDerivs a i, by simpa using one_le_pow₀ (one_le_height7 s O)⟩
    refine ⟨_, -(s i)⁻¹ ^ 2, o, fun a => by simp [Derivation.leibniz_inv, dual_inr_apply hHomogEDerivs], le_trans ?_ (mul_le_mul' (pow_le_pow_left' (valuation_le_inv_height s O i) 2) le_rfl)⟩
    rw [Valuation.map_neg, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ (show s i ≠ 0 from hHomogEDerivs.tb.1.ne_zero (.inr i)), one_pow, map_one]
  choose w d hw hd h1 using this
  have e : map_log_jacobian_det (E ∘ .inr) w = ∏ i, d i := (congrArg _ (Matrix.ext fun a b => (hd b a).trans (by
    rw [Matrix.diagonal_apply]
    exact ite_congr rfl (fun h => h ▸ rfl) fun _ => rfl))).trans Matrix.det_diagonal
  have o : 1 ≤ ht s O ^ (2 * Fintype.card σ) * O.valuation (∏ i, d i) := by
    rw [map_prod, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.one_le_prod' fun i _ => h1 i
  refine ⟨Sum.elim (algebraMap F L ∘ u) w, fun i => i.rec hu hw, q.trans ?_⟩
  rw [jacobian_sum_elim_split f₀ hHomogEDerivs, e, map_mul, mul_assoc, ← mul_pow, mul_left_comm (_ ^ (2 * _))]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (le_mul_of_one_le_right' o) m)
end
variable [Algebra F M] [Algebra k M] [IsScalarTower k F M]
include f₀ in
theorem size (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (pow : UniformBounds2.GenericCompositumExists) {W κ Λ : Type} [Field W] [Algebra F W] [Algebra W L] [IsScalarTower F W L] [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
    {y : κ → W} {s : σ → L} {z : κ ⊕ σ → L} {D : κ ⊕ σ → Derivation F L L} (evalHom : FinitelyGeneratedExtension F W) (hFiniteW2 : FinitenessOverClosure F W) (interp : FinitenessOverClosure F L) (ty : IsTranscendenceBasis F y)
    (scaled_chart_comparison_of_component_bounds : IsTranscendenceBasis W s) (hHomogCoeffs2 : TranscendenceBasisWithDualDerivations z D) (sub : range s ⊆ range z) {m c l r : ℕ} {b : Fin l → F} {ψ : Fin r → W} {g : F}
    (H : ForAllIndependentEmbeddings k F W (Λ × Fin r) fun _ _ _ _ _ ι => Good k t y ι m c b (g • commutator3 ψ ι)) {j : Λ × Fin r → L →ₐ[F] M} (P : IsIndependentCompositum j) {derivs2 : _} (hHomogDerivs : TranscendenceBasisWithDualDerivations (k := k) (Z t z j) derivs2)
    {O : ValuationSubring M} (hRight14 : IsDiscreteValuationRingOver k O) (hIntegralOrDVR : ∀ (K : Type) [Field K] (f : K →+* M), (∀ a, f a ∈ O) ∨ IsDiscreteValuationRing (O.comap f)) :
    HasLogJacobianValuationBound derivs2 O m (g • commutator3 (fun i => map_log_jacobian_det D (Sum.elim (algebraMap W L ∘ y) s) ^ m * algebraMap W L (ψ i)) j)
      (ht (algebraMap F M ∘ b) O ^ c * ht (fun p : (Λ × Fin r) × (κ ⊕ σ) => j p.1 (z p.2)) O ^ (2 * Fintype.card ((Λ × Fin r) × σ) * m)) := by
  have := charZero_of_algebra k F
  obtain ⟨normForm, -, -, tb, -⟩ := pow.2 F L hHomogCoeffs2.fg interp M _ j P
  have t1 := tb _ _ (isTranscendenceBasis_sum_elim ty scaled_chart_comparison_of_component_bounds)
  obtain ⟨j', e', P'⟩ := exists_restricted_embeddings_generic (fun i => (j i).comp (IsScalarTower.toAlgHom F W L)) ty (t1.1.comp (Prod.map id .inl) (Function.injective_id.prodMap Sum.inl_injective))
  obtain ⟨fN, -, -, hTbAux, -⟩ := pow.2 F W evalHom hFiniteW2 _ _ j' P'
  obtain ⟨D₁, f₁⟩ := exists_homogeneousCoefficients hDualDerivations (FinitelyGeneratedExtension.trans f₀.fg fN) (isTranscendenceBasis_sum_elim f₀.tb (hTbAux _ _ ty))
  obtain ⟨D₂, f₂⟩ := exists_homogeneousCoefficients hDualDerivations hHomogDerivs.fg (isTranscendenceBasis_sum_elim f₀.tb t1)
  obtain ⟨E, hHomogEDerivs⟩ := exists_homogeneousCoefficients hDualDerivations normForm (tb _ _ hHomogCoeffs2.tb)
  let ε := (Equiv.sumAssoc _ _ _).trans ((Equiv.refl τ).sumCongr (Equiv.prodSumDistrib (Λ × Fin r) κ σ).symm)
  have f₃ : TranscendenceBasisWithDualDerivations (k := k) (Sum.elim (algebraMap _ M ∘ Z t y j') fun p : (Λ × Fin r) × σ => j p.1 (s p.2)) (D₂ ∘ ε) := by
    convert homogeneous_coefficients_comp_equiv f₂ ε using 1
    ext ((i | i) | i)
    exacts [rfl, e' _ _, rfl]
  have : IsScalarTower k (⨆ i, ((j i).comp (IsScalarTower.toAlgHom F W L)).fieldRange :) M := .of_algebraMap_eq fun _ => rfl
  have h := heightConductorBound_change_coords hDualDerivations hHomogDerivs f₂ (height_bound_of_comp_equiv ε (up f₁ f₃ (H _ j' P' D₁ f₁) hRight14 (hIntegralOrDVR _ _)))
  rw [det_eq_block_det rel f₀ hHomogEDerivs hHomogDerivs, scale2 hHomogCoeffs2 j hHomogEDerivs, jacobianDet_eq_one f₀.dual, map_one, one_mul, Algebra.smul_def, map_mul, map_monoElt2 j _ j' (x := fun i => algebraMap W L (ψ i)) fun _ _ => e' _ _] at h
  rw [monoElt_mul_left, Algebra.smul_def, mul_left_comm, pow_mul _ _ m]
  simp only [map_pow, Finset.prod_pow]
  refine h.mono (mul_le_mul' le_rfl (pow_le_pow_left' (pow_le_pow_left' (ht_mono_of_range_subset ?_) _) m))
  rintro _ ⟨⟨i, a⟩, rfl⟩
  obtain ⟨a', e⟩ := sub ⟨a, rfl⟩
  exact ⟨(i, a'), congrArg (j i) e⟩
variable [Algebra k K] [Fintype I] (φ : K →ₐ[k] L) (j : I → L →ₐ[F] M)
abbrev compositumField : IntermediateField k M := ⨆ i, (((j i).restrictScalars k).comp φ).fieldRange
theorem embed_mem_compositum (i : I) (a : K) : j i (φ a) ∈ compositumField φ j := le_iSup (fun i => (((j i).restrictScalars k).comp φ).fieldRange) i ⟨a, rfl⟩
variable {φ j}
theorem compositum_finiteType_and_basis [DecidableEq I] (pow : UniformBounds2.GenericCompositumExists) (hFinGen2 : FinitelyGeneratedExtension k K) (hFiniteClosure2 : FinitenessOverClosure k K) (hGridBoundary4 : GridBoundary F φ) (P : IsIndependentCompositum j) {z : σ → K} (hTranscBasis2 : IsTranscendenceBasis k z)
    (algebraic_independent_generators : AlgebraicIndependent F fun p : I × σ => j p.1 (φ (z p.2))) : FinitelyGeneratedExtension k (compositumField φ j) ∧ FinitenessOverClosure k (compositumField φ j) ∧ GridBoundary F (compositumField φ j).val ∧
      IsTranscendenceBasis k fun p : I × σ => (⟨_, embed_mem_compositum φ j p.1 (z p.2)⟩ : compositumField φ j) := by
  obtain ⟨j', e, P'⟩ := exists_restricted_embeddings_generic (fun i => ((j i).restrictScalars k).comp φ) hTranscBasis2 (algebraic_independent_generators.restrictScalars (algebraMap k F).injective)
  obtain ⟨a, b, -, c, -⟩ := pow.2 k K hFinGen2 hFiniteClosure2 _ _ j' P'
  refine ⟨a, b, ⟨top_unique (P.1.ge.trans (iSup_le fun i => ?_)), by rw [P.2, hGridBoundary4.2, P'.2]⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (hGridBoundary4.1.ge.trans ((adjoin_le_iff (T := (adjoin F (range (compositumField φ j).val)).comap (j i))).2 (range_subset_iff.2 fun a => subset_adjoin F _ ⟨⟨_, embed_mem_compositum φ j i a⟩, rfl⟩))) trivial
  · convert c _ _ hTranscBasis2 using 2
    exact Subtype.ext (e _ _).symm
end UniformBounds2.JacobianHeightBounds
