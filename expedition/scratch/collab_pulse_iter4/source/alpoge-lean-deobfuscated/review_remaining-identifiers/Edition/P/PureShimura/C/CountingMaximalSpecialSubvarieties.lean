/- Reading edition
States a finiteness criterion for maximal special subsets under polynomial level bounds,
proves Galois conjugation preserves specialness, dimension and maximality, and assembles
many inputs into that criterion.
-/

import P.PureShimura.M.MaximalSpecialSubsetFiniteness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ZilberPinkStatement2
open MvPolynomial Set Siegel2.CountableSubfieldClosure
open Siegel2.F hiding Closed2 Subvariety2 dim sectionMassDefect Optimal2 chains2
open Siegel2 (NonzeroScalarProportional)
open Siegel4.FiniteIndexZilberPink (closed_iff2)

def maximalSpecialFinitenessCriterion : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ, ImportedModel X θ 𝒯 → Spec X θ SpecialSet2 sp KernelTestBounds ζ →
  largeCountForcesFamily X θ sp KernelTestBounds → ∀ V, Siegel2.F.Closed2 X (coordForm θ) V → (∃ c k : ℕ, ∀ S, MaximalSpecial SpecialSet2 V S → ∀ d, ∀ x ∈ S, BoundedAlgebraicDegree ⊥ d (θ x) → ∃ N ≤ c * d ^ k, KernelTestBounds S N) →
    {S | MaximalSpecial SpecialSet2 V S}.Finite
theorem countable_and_isAlgClosed : Countable AlgNumbers ∧ IsAlgClosed AlgNumbers := ⟨((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)⟩

section
variable {A κ : Type} [Fintype κ] {X V W S : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {SpecialSet2 : Set A → Prop} {sp : A → Set A}
  {KernelTestBounds : Set A → ℕ → Prop} {ζ : ℂ} {σ : ℂ ≃+* ℂ} {p q : A} (p2 : BinaryPolynomial2) (hStep16 : hErrorNonneg2) (m : ImportedModel X θ 𝒯) (s : Spec X θ SpecialSet2 sp KernelTestBounds ζ)
include p2 hStep16 m s
theorem gen {K : Subfield ℂ} (k : Countable K ∧ IsAlgClosed K) (h : SpecialSet2 S) : ∃ p ∈ S, pointClosureOver X θ K p = S ∧ sp p = S := by
  obtain ⟨p, u, l⟩ := (p2 _ _ X θ 𝒯 m).1 S K (s.sub S h).1 (countable_coe_iff.1 k.1)
  have x := (closed_iff2.1 (s.sub S h).1.1).1 u
  have b := ((hStep16 _ _ X θ 𝒯 _ _ _ _ m s).2.1 K k.2 p x).1
  have d : sp p ⊆ S := (s.least p x).2 ⟨h, u⟩
  exact ⟨p, u, (b.trans d).antisymm l, d.antisymm (l.trans b)⟩
theorem exists_degree_bound_specialization (s2 : BoundedDegreeSpecialization) (k2 : OperatorAnticommutators) (t : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ X, BoundedAlgebraicDegree (Subfield.closure (t : Set ℂ)) d (θ p) →
    ∃ x ∈ sp p, BoundedAlgebraicDegree ⊥ (e * d) (θ x) := by
  refine (s2 t).imp fun e he d p x g => ?_
  obtain ⟨c₀, c : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨T, t1, t2⟩ := m.ratIndicator p x
  obtain ⟨y, theta_mem_projective_cone, y2, hYSpec⟩ := he κ _ c₀ d (map AlgNumbers.subtype (∏ i ∈ T, MvPolynomial.X i)) (div_self c) (supportDegreeAtMost_of_proj_equiv g (proportional_normalized2 c))
    (fun μ => by rw [coeff_map]; exact Subtype.prop _) (by
      simpa [embed2, Finset.prod_eq_zero_iff, c] using t2)
  obtain ⟨z, hZCondition, hZSpec, rfl⟩ := (((k2 _ _ X θ 𝒯 m).2 c₀).2 _ (le_trans (vanishingIdeal_anti_mono (image_mono fun τ h => ⟨h.1.1, h.2⟩))
    (((p2 _ _ X θ 𝒯 m).2 (s.sub X s.top).2 AlgNumbers countable_and_isAlgClosed.2 p x).2 c₀ c).1.le)).1 y theta_mem_projective_cone ⟨T, t1, by simpa using y2⟩
  refine ⟨z, ((hStep16 _ _ X θ 𝒯 _ _ _ _ m s).2.1 AlgNumbers countable_and_isAlgClosed.2 p x).1 ⟨hZCondition.1, ?_⟩, supportDegreeAtMost_of_proj_equiv hYSpec (orthogonal_symm3 (proportional_normalized2 hZSpec))⟩
  rintro _ ⟨k, P, a, b, rfl⟩ w
  exact hZCondition.2 P (Ideal.subset_span ⟨b, (eval_homogeneous_eq_zero_iff (proportional_normalized2 c) a).2 w⟩) k a
variable (n1 : hNPos4) (tr : HasPairedFlagTransfer) (tensor2 : ModelDimensionFormula)
include n1 tr tensor2
theorem special_conj_image_dim_eq (z : σ ζ = ζ) (h : SpecialSet2 S) : SpecialSet2 (relImage (GaloisRelated X θ σ) S) ∧ Siegel2.F.dim X (coordForm θ) (relImage (GaloisRelated X θ σ) S) = Siegel2.F.dim X (coordForm θ) S := by
  obtain ⟨p, u, e1, e2⟩ := gen p2 hStep16 m s countable_and_isAlgClosed h
  obtain ⟨q, c, d⟩ := s.is_galois_of_algebraic_alg_closed σ z p ((closed_iff2.1 (s.sub S h).1.1).1 u)
  obtain ⟨-, -, -, t1, t2⟩ := (tr _ _ _ _ ((hStep16 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ z).1).2 S (s.sub S h).1.1
  have hImageDimEq : Siegel2.F.dim X (coordForm θ) (relImage (GaloisRelated X θ σ) S) = Siegel2.F.dim X (coordForm θ) S := congrArg sSup t2
  have w := (s.least q c.2.1).1.1
  refine ⟨(eq_of_subset_dim_le2 n1 (tensor2 _ _ X θ 𝒯 m).1 (t1 (s.sub S h).1) (s.sub _ w).1 ?_ (by rw [d, e2, hImageDimEq])).symm ▸ w, hImageDimEq⟩
  rintro y ⟨x, a, b⟩
  exact ((hStep16 _ _ X θ 𝒯 _ _ _ _ m s).2.1 AlgNumbers countable_and_isAlgClosed.2 q c.2.1).1 (mem_algClosure_of_gradedTranslation c b (e1.ge a))
theorem maximal_of_translation_fixing_field {K : Set ℂ} (v : Siegel2.F.Closed2 X (formsOver θ K) V) (z : ζ ∈ K) (k : ∀ y ∈ K, σ y = y) (c : GaloisRelated X θ σ p q)
    (h : MaximalSpecial SpecialSet2 V (sp p)) : MaximalSpecial SpecialSet2 V (sp q) := by
  have hImageSubsetV : ∀ {σ : ℂ ≃+* ℂ}, (∀ y ∈ K, σ y = y) → ∀ T ⊆ V, relImage (GaloisRelated X θ σ) T ⊆ V := fun {σ} k T l y ⟨x, a, b⟩ =>
    (((((hStep16 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 x y b).2 K k).2 V v).1.1 (l a)
  have k' : ∀ y ∈ K, σ.symm y = y := fun y a => σ.symm_apply_eq.2 (k y a).symm
  obtain ⟨hFirstConclusion, hSecondConclusion⟩ := special_conj_image_dim_eq p2 hStep16 m s n1 tr tensor2 (k ζ z) h.1.1
  rw [eq_of_subset_dim_le2 n1 (tensor2 _ _ X θ 𝒯 m).1 (s.sub _ (s.least q c.2.1).1.1).1 (s.sub _ hFirstConclusion).1
    ((s.least q c.2.1).2 ⟨hFirstConclusion, p, (s.least p c.1).1.2, c⟩)
    (hSecondConclusion.trans (((hStep16 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 p q c).1.symm).le]
  refine ⟨⟨hFirstConclusion, hImageSubsetV k _ h.1.2⟩, fun T t l y a => ?_⟩
  obtain ⟨x, b, -⟩ := s.is_galois_of_algebraic_alg_closed _ (k' ζ z) y ((closed_iff2.1 v).1 (t.2 a))
  refine ⟨x, h.2 ⟨(special_conj_image_dim_eq p2 hStep16 m s n1 tr tensor2 (k' ζ z) t.1).1, hImageSubsetV k' _ t.2⟩ (fun x' u => ?_) ⟨y, a, b⟩, symm6 b⟩
  obtain ⟨y', b', -⟩ := s.is_galois_of_algebraic_alg_closed σ (k ζ z) x' ((closed_iff2.1 v).1 (h.1.2 u))
  exact ⟨y', l ⟨x', u, b'⟩, symm6 b'⟩
theorem finite_set_of_maximal_special (a2 : GaloisTransitivity) (o : largeCountForcesFamily X θ sp KernelTestBounds) {E : Subfield ℂ} (ce : Countable E) (z : ζ ∈ E) (v : Siegel2.F.Closed2 X (formsOver θ E) V)
    (w : Siegel2.F.Closed2 X (formsOver θ E) W) {c k : ℕ} (h : ∀ d, ∀ p ∈ X, MaximalSpecial SpecialSet2 V (sp p) → BoundedAlgebraicDegree E d (θ p) → ∃ N ≤ c * d ^ k, KernelTestBounds (sp p) N) :
    {S | ∃ p ∈ W, (∀ c₀ c, IsAlgebraic E (embed2 θ c₀ p c)) ∧ ¬ IsOptimalAt X θ sp W p ∧ MaximalSpecial SpecialSet2 V (sp p) ∧ S = sp p}.Finite := by
  classical
  obtain ⟨C, hC⟩ := o W (closed_mono_family (span_mono2 θ (subset_univ _)) w) ((k + 1 + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  obtain ⟨D, hD⟩ := pow_bound_le_counting_bound C c k
  refine ((finite_le_nat (c * D ^ k)).biUnion fun N _ => s.fin N).subset ?_
  rintro _ ⟨p, u, al, hPointCondition, hPointSpec, rfl⟩
  have x := (closed_iff2.1 w).1 u
  obtain ⟨d, σ, e, d1, d2, d3⟩ := (a2 E ce).2.2 κ (θ p) (m.ne p x) al
  choose q hq dq using fun i => s.is_galois_of_algebraic_alg_closed (σ i) (e i ζ z) p x
  have t := fun i => ((((hStep16 _ _ X θ 𝒯 _ _ _ _ m s).2.2 _ (e i ζ z)).2 p _ (hq i)).2 E (e i)).2 W w
  have inj : ∀ i j, NonzeroScalarProportional (θ (q i)) (θ (q j)) → i = j := fun i j a =>
    d3 i j (orthogonal_trans2 (orthogonal_trans2 (hq i).2.2 a) (orthogonal_symm3 (hq j).2.2))
  have : d ≤ D := hD d (not_lt.1 fun l => by
    obtain ⟨_, a, b⟩ := hC _ (c * d ^ k + 1) (Finset.univ.image q) (Nat.le_add_left 1 _) (Finset.forall_mem_image.2 fun i _ =>
      ⟨(t i).1.1 u, dq i, (h d _ (hq i).2.1 (maximal_of_translation_fixing_field p2 hStep16 m s n1 tr tensor2 v z (e i) (hq i) hPointSpec) (supportDegreeAtMost_of_proj_equiv (d1 i) (hq i).2.2)).imp
        fun N a => ⟨a.1.trans (Nat.le_succ _), a.2⟩⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun j _ a => congrArg q (inj i j a)) (by
        rwa [Finset.card_image_of_injective _ fun i j a => inj i j ⟨1, one_ne_zero, by rw [a, one_smul]⟩, Finset.card_univ,
          Fintype.card_fin])
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
    exact hPointCondition ((t i).2 b))
  obtain ⟨N, a, b⟩ := h D p x hPointSpec (d2.imp fun L a => ⟨a.1, a.2.1.trans this, a.2.2⟩)
  exact mem_biUnion a ⟨hPointSpec.1.1, b⟩
end

theorem maximal_finiteness_of_inputs (idealUnit : domainAutomorphismProperties) (a2 : GaloisTransitivity) (s2 : BoundedDegreeSpecialization) (n1 : hNPos4) (tr : HasPairedFlagTransfer) (k2 : OperatorAnticommutators) (tensor2 : ModelDimensionFormula) (hLower8 : ProductExpansionNormBounds) (p2 : BinaryPolynomial2) (hStep16 : hErrorNonneg2) (hpNotDvdSix : hRate2) :
    maximalSpecialFinitenessCriterion := by
  intro A κ _ X θ 𝒯 SpecialSet2 sp KernelTestBounds ζ m s o V v ⟨c, k, h⟩
  classical
  have n := (tensor2 A κ X θ 𝒯 m).1
  have hErrorNonneg2 := hStep16 _ _ X θ 𝒯 _ _ _ _ m s
  obtain ⟨r, hr⟩ := ((hLower8 A κ X θ).1 V v).1
  let E₀ : Subfield ℂ := Subfield.closure ((insert ζ r : Finset ℂ) : Set ℂ)
  have : Countable E₀ := countable_closure_finset _
  let K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield
  have hKCountableAlgClosed : Countable K ∧ IsAlgClosed K := ⟨countable_algebraicClosure E₀, isAlgClosed_algebraicClosure E₀⟩
  have hBaseSubsetK : (E₀ : Set ℂ) ⊆ K := fun x a => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, a⟩ : E₀))
  have v0 : Siegel2.F.Closed2 X (formsOver θ E₀) V := closed_mono_family (span_mono2 θ (Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))) hr
  have z0 : ζ ∈ E₀ := Subfield.subset_closure (by simp)
  have BinaryPolynomial2 := (p2 A κ X θ 𝒯 m).2 (s.sub X s.top).2 K hKCountableAlgClosed.2
  choose t ht using (idealUnit K hKCountableAlgClosed.1).2
  let E : ℕ → Subfield ℂ := fun w => Subfield.closure ((insert ζ r ∪ Finset.univ.image (t w) : Finset ℂ) : Set ℂ)
  have e0 : ∀ w, E₀ ≤ E w := fun w => Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hTMem : ∀ w i, t w i ∈ E w := fun w i => Subfield.subset_closure (by simp)
  choose e he using exists_degree_bound_specialization p2 hStep16 m s s2 k2
  refine ((finite_Iic (Siegel2.F.dim X (coordForm θ) X)).biUnion fun w _ => finite_iUnion fun c₀ : κ => finite_iUnion fun j : Fin w → κ =>
    finite_set_of_maximal_special p2 hStep16 m s n1 tr tensor2 a2 o (E := E w) (countable_closure_finset _) (e0 w z0) (closed_mono_family (span_mono2 θ (e0 w)) v0)
      (closed_inter_proportional (closed_mono_family (span_mono2 θ (e0 w)) v0) c₀ j (hTMem w)) (c := c * e _ ^ k) (k := k) fun d p x a g =>
        let ⟨y, theta_mem_projective_cone, y2⟩ := he _ d p x g
        (h _ a _ y theta_mem_projective_cone y2).imp fun N b => ⟨b.1.trans_eq (by rw [mul_pow, mul_assoc]), b.2⟩).subset fun S a => ?_
  obtain ⟨p, u, e1, e2⟩ := gen p2 hStep16 m s hKCountableAlgClosed a.1.1
  have x := (closed_iff2.1 v).1 (a.1.2 u)
  obtain ⟨c₀, hc : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨j, hj⟩ := (((BinaryPolynomial2 p x).2 c₀ hc).2 (Siegel2.F.dim X (coordForm θ) S)).1 (by rw [e1])
  obtain ⟨σ, σ1, σ2⟩ := (a2 K hKCountableAlgClosed.1).1 _ (embed2 θ c₀ p ∘ j) (t _) hj (ht _)
  obtain ⟨q, hQSpec, -⟩ := s.is_galois_of_algebraic_alg_closed σ (σ1 ζ (hBaseSubsetK z0)) p x
  have lq : pointClosureOver X θ K q = S := (((hErrorNonneg2.2.2 σ (σ1 ζ (hBaseSubsetK z0))).2 p q hQSpec).2 K σ1).1.trans e1
  obtain ⟨-, x', b, hFactorNeZero, hThetaEqMul⟩ := hQSpec
  have hc' : θ q c₀ ≠ 0 := by rw [hThetaEqMul]; exact mul_ne_zero hFactorNeZero ((map_ne_zero σ).2 hc)
  have hCompJEq : embed2 θ c₀ q ∘ j = t _ := funext fun i => by
    rw [← σ2]
    simp only [embed2, hThetaEqMul, map_div₀, Function.comp_apply]
    exact mul_div_mul_left _ _ hFactorNeZero
  have qs : q ∈ S := lq.le ⟨x', fun _ _ h => h⟩
  have sq : sp q = S := ((s.least q x').2 ⟨a.1.1, qs⟩).antisymm (lq.ge.trans (hErrorNonneg2.2.1 K hKCountableAlgClosed.2 q x').1)
  have al : ∀ c, embed2 θ c₀ q c ∈ algebraicClosure (E (Siegel2.F.dim X (coordForm θ) S)) ℂ := fun c =>
    mem_algClosure_of_not_indep (t _)
      (fun k b => isAlgebraic_of_le4 (e0 _) (mem_algebraicClosure_iff.1 b)) (hTMem _) (ht _) _ fun i => by
      have := (((BinaryPolynomial2 q x').2 c₀ hc').2 (Siegel2.F.dim X (coordForm θ) S + 1)).2 ⟨Fin.cons c j, by rw [Fin.comp_cons, hCompJEq]; exact i⟩
      rw [lq] at this
      omega
  refine mem_biUnion (x := Siegel2.F.dim X (coordForm θ) S) ((n1 _ _ _ n).2.2.2.1 _ _ (a.1.2.trans (closed_iff2.1 v).1)) (mem_iUnion.2 ⟨c₀,
    mem_iUnion.2 ⟨j, q, ⟨a.1.2 qs, fun i => by rw [← hCompJEq]; exact (div_mul_cancel₀ _ hc').symm⟩, fun c₁ c => ?_, ?_,
      sq.symm ▸ a, sq.symm⟩⟩)
  · rw [show embed2 θ c₁ q c = embed2 θ c₀ q c / embed2 θ c₀ q c₁ from (div_div_div_cancel_right₀ hc' _ _).symm]
    exact mem_algebraicClosure_iff.1 (div_mem (al c) (al c₁))
  · rw [← hCompJEq]
    subst lq
    exact hpNotDvdSix A κ X θ 𝒯 SpecialSet2 sp KernelTestBounds ζ m s K hKCountableAlgClosed.1 hKCountableAlgClosed.2 V (closed_mono_family (span_mono2 θ hBaseSubsetK) v0) q x' (optimal_of_maximal_special n1 n hErrorNonneg2.1 a) c₀ j hc' (hCompJEq ▸ ht _)
end PureShimura2.ZilberPinkStatement2
