/- Reading edition
Combines field extension estimates, coordinate relations and bounds on least special
supersets to bound the cardinality of finite families of optimal subvarieties.
-/

import P.AdditionalResults.H.HomogeneousEquationsAndPointCounting
import P.AdditionalResults.B.BoundedDegreeAlgebraicRelations
import P.AdditionalResults.C.CountableAlgebraicClosureFields
import P.AdditionalResults.A.AlgebraicSpecializationOfPoints
import P.AdditionalResults.S.SpecialPointDegreeTransfer

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.negStep
open Siegel2.F GrowthBounds.FinitelyGeneratedOfDegree2 GrowthBounds.hasModularRealizations MvPolynomial IntermediateField
open Siegel2 (NonzeroScalarProportional)

def HasBoundedFieldPresentation (D : ℕ) (K : Subfield ℂ) : Prop := ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ K) ∧
  GeneralPosition2 (adjoin ℚ (Set.range t)) D K
def PrimeFieldClosure (K : Subfield ℂ) : Subfield ℂ := (algebraicClosure K ℂ).toSubfield
def adjoinPointAndCoordinates (K : Subfield ℂ) (ζ : ℂ) {w : ℕ} (s : Fin w → ℂ) : Subfield ℂ := Subfield.closure (K ∪ {ζ} ∪ Set.range s)

variable {D z w : ℕ} {K : Subfield ℂ} {ζ : ℂ}

theorem HasBoundedFieldPresentation.countable3 (h : HasBoundedFieldPresentation D K) : Countable K := by
  obtain ⟨r, t, -, -, L, h1, -, h3⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (adjoin ℚ (Set.range t)) L).trans
    (max_le ((cardinalMk_adjoin_le _ _).trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact (Set.inclusion_injective h3).countable
theorem HasBoundedFieldPresentation.scaled_adjoint_product_nonneg (h : HasBoundedFieldPresentation D K) : 0 < D := by
  obtain ⟨r, t, -, -, L, h1, h2, -⟩ := h
  exact Module.finrank_pos.trans_le h2
theorem subset_algebraic_closure : (K : Set ℂ) ⊆ PrimeFieldClosure K := fun x hx => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))
theorem le_adjoined_field (s : Fin w → ℂ) : K ≤ adjoinPointAndCoordinates K ζ s := fun _ h => Subfield.subset_closure (.inl (.inl h))
theorem coord_mem_adjoined_field (s : Fin w → ℂ) (i) : s i ∈ adjoinPointAndCoordinates K ζ s := Subfield.subset_closure (.inr ⟨i, rfl⟩)
theorem countable_adjoined_field [Countable K] (s : Fin w → ℂ) : Countable (adjoinPointAndCoordinates K ζ s) := by
  have : Countable ((K : Set ℂ) ∪ {ζ} ∪ Set.range s : Set ℂ) :=
    (((Set.countable_coe_iff.1 ‹_›).union (Set.countable_singleton _)).union (Set.countable_range s)).to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem alg_indep_algebraic_closure_iff {s : Fin w → ℂ} : AlgebraicIndependent (PrimeFieldClosure K) s ↔ AlgebraicIndependent K s :=
  ⟨fun h => AlgebraicIndependent.restrictScalars (algebraMap K (algebraicClosure K ℂ)).injective
    (show AlgebraicIndependent (algebraicClosure K ℂ) s from h), fun h => h.algebraicClosure⟩

theorem adjoin_root_unity_degree_bound (hz : 0 < z) (hζ : ζ ^ z = 1) (A : Type) [Field A] [Algebra A ℂ] (s : Fin w → ℂ)
    (h : ∀ L : IntermediateField A ℂ, (K : Set ℂ) ⊆ L ∧ ∀ i, s i ∈ L) : GeneralPosition2 A z (adjoinPointAndCoordinates K ζ s) := by
  obtain ⟨L, h1, h2, h3⟩ := root_of_unity_bounded_degree (A := A) hz hζ
  refine ⟨L, h1, h2, (Subfield.closure_le (t := L.toSubfield)).2 (Set.union_subset (Set.union_subset (h L).1 h3) ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact (h L).2 i

theorem field_degree_bound_trans {A : Type} [Field A] [Algebra A ℂ] {E : Subfield ℂ} {n d : ℕ} {B : Set ℂ} (h : GeneralPosition2 A n E) (h' : GeneralPosition2 E d B) :
    GeneralPosition2 A (n * d) B := h.trans fun _ hL => h'.over fun a => ⟨⟨a, hL a.2⟩, rfl⟩

theorem exists_indep_base_adjoin_root_unity (hK : HasBoundedFieldPresentation D K) (hz : 0 < z) (hζ : ζ ^ z = 1) {s : Fin w → ℂ} (hs : AlgebraicIndependent K s) :
    ∃ (r : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧ GeneralPosition2 (adjoin ℚ (Set.range b)) (D * z) (adjoinPointAndCoordinates K ζ s) := by
  obtain ⟨r, t, ht, hFieldGen, hG⟩ := hK
  have hle : Algebra.adjoin ℚ (Set.range t) ≤ (K.toIntermediateField fun q => by simp).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hFieldGen i)
  letI : Algebra (Algebra.adjoin ℚ (Set.range t)) K :=
    ((algebraMap (Algebra.adjoin ℚ (Set.range t)) ℂ).codRestrict K fun a => hle a.2).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℚ (Set.range t)) K ℂ := .of_algebraMap_eq fun _ => rfl
  have hi := AlgebraicIndependent.sumElim_iff.2
    ⟨ht, AlgebraicIndependent.restrictScalars (K := K) (fun a b h => Subtype.ext (congrArg (fun x : K => (x : ℂ)) h)) hs⟩
  refine ⟨_, Sum.elim s t ∘ finSumFinEquiv.symm, hi.comp _ (Equiv.injective _), ?_⟩
  rw [(Equiv.surjective _).range_comp, Set.Sum.elim_range]
  refine (hG.over fun a => ⟨⟨a, adjoin.mono _ _ _ Set.subset_union_right a.2⟩, rfl⟩).trans fun L hL =>
    adjoin_root_unity_degree_bound hz hζ L s fun L' => ⟨fun a ha => L'.algebraMap_mem ⟨a, hL ha⟩, fun i => L'.algebraMap_mem
      ⟨s i, L.algebraMap_mem ⟨s i, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩⟩⟩

section
variable {κ : Type}
theorem orthogonal_of_common_representatives {a b y z : κ → ℂ} (hy : NonzeroScalarProportional a y) (hz : NonzeroScalarProportional b z) (hyz : NonzeroScalarProportional y z) : NonzeroScalarProportional a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  exact ⟨t⁻¹ * u * s, by simp [hs, ht, hu], by rw [mul_smul, mul_smul, ← h, inv_smul_smul₀ ht]⟩
theorem support_degree_at_most_of_orthogonal {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : BoundedAlgebraicDegree E d x) (hp : NonzeroScalarProportional x y) : BoundedAlgebraicDegree E d y := by
  obtain ⟨s, hs, rfl⟩ := hp
  exact PrimeFiltrationFamily.of_ratio_eq (fun a b => mul_div_mul_left _ _ hs) h
end

variable (f : IsTrivialOn) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {SpecialSet2 : Set A → Prop}
  {sp : A → Set A} {KernelTestBounds : Set A → ℕ → Prop} (hM : ImportedModel X θ 𝒯) (hS : Spec X θ SpecialSet2 sp KernelTestBounds ζ) (hz : 0 < z) (hζ : ζ ^ z = 1)
  (hK : HasBoundedFieldPresentation D K) {δ : ℕ} {V : Set A} (hV : IsCutOutByHomogeneousEquations X θ K δ V)
include f hM

theorem ring_krull_dim_le_of_trdeg_le {W : Set A} (hW : Subvariety2 X (coordForm θ) W) : dim X (coordForm θ) W ≤ Fintype.card κ := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  rw [(f.hFieldInput A κ X θ 𝒯 hM).2 W c hW ⟨τ, hτ, hc⟩]
  exact (f.hAdjointPairs κ _ (((f.hAnticommutators A κ X θ 𝒯 hM).2 c).1 W hW ⟨τ, hτ, hc⟩).1).2.1

include hS hK hV
theorem exists_point_of_optimal {W : Set A} (hW : Optimal2 X (coordForm θ) SpecialSet2 V W) : ∃ p ∈ X, pointClosureOver X θ (PrimeFieldClosure K) p = W := by
  have := hK.countable3
  have hac := is_alg_closed_algebraic_closure_subfield K
  have hN := f.hNSucc A X (coordForm θ) (f.hFieldInput A κ X θ 𝒯 hM).1
  obtain ⟨p, hpW, hPointGeneric⟩ := (f.binaryTag A κ X θ 𝒯 hM).1 W (PrimeFieldClosure K) hW.1 (Set.countable_coe_iff.mp (countable_algebraic_closure_subfield K))
  have hpX : p ∈ X := (hPointGeneric hpW).1
  have hsub := ((f.binaryTag A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (PrimeFieldClosure K) hac p hpX).1
  have hFieldSpec11 := ((f.hDyadicTheta A κ X θ 𝒯 SpecialSet2 sp KernelTestBounds ζ hM hS).2.1 (PrimeFieldClosure K) hac p hpX).2
  refine ⟨p, hpX, by_contra fun hClosureNe => ?_⟩
  have hlt : W ⊂ pointClosureOver X θ (PrimeFieldClosure K) p := lt_of_le_of_ne hPointGeneric (Ne.symm hClosureNe)
  have h1 := hW.2.2 _ hsub hlt fun τ hτ => by
    obtain ⟨T, hT, hClosureSubset⟩ := hV.closure_subset2 subset_algebraic_closure
    have hp := hW.2.1 hpW
    rw [hClosureSubset] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have h4 := (hN.2.2.2.2 W hW.1).2 _ hsub hlt
  rw [hFieldSpec11 W hpW hPointGeneric, hFieldSpec11 _ (hPointGeneric hpW) subset_rfl] at h1
  omega

variable {b n C d₀ : ℕ} (hb : 0 < b) (hX : ∀ d, ∀ p ∈ X, BoundedAlgebraicDegree ⊥ d (θ p) → ∃ N ≤ b * d ^ b, KernelTestBounds (sp p) N)
  (hO : HasExceptionalPointCountBound X θ sp KernelTestBounds (δ + 1) n C) (hd : ∀ d, d ^ n ≤ C ^ n * (b * (D * z * d) ^ b) → d ≤ d₀)
include hz hζ hb hX hO hd

theorem exists_bounded_specialization_on_fiber {p : A} (hp : p ∈ X) (hW : Optimal2 X (coordForm θ) SpecialSet2 V (pointClosureOver X θ (PrimeFieldClosure K) p)) (hw : dim X (coordForm θ) (pointClosureOver X θ (PrimeFieldClosure K) p) = w)
    {c₀ : κ} (hc : θ p c₀ ≠ 0) {j : Fin w → κ} {s : Fin w → ℂ} (hj : embed2 θ c₀ p ∘ j = s) (hs : AlgebraicIndependent K s) :
    p ∈ {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} ∧ ¬ IsOptimalAt X θ sp {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} p ∧
      BoundedAlgebraicDegree (adjoinPointAndCoordinates K ζ s) d₀ (θ p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, KernelTestBounds (sp p) N := by
  classical
  subst hw hj
  have := hK.countable3
  have hac := is_alg_closed_algebraic_closure_subfield K
  obtain ⟨r, t, ht, hG⟩ := exists_indep_base_adjoin_root_unity hK hz hζ hs
  have hSpecialBound : ∀ d, ∀ q ∈ X, BoundedAlgebraicDegree (adjoinPointAndCoordinates K ζ (embed2 θ c₀ p ∘ j)) d (θ q) → ∃ N ≤ b * (D * z * d) ^ b, KernelTestBounds (sp q) N :=
    fun d q hq hDegreeCond => PrimeFiltrationFamily.bounded_of_degree_specialization f.hAnticommutators f.hBinaryInput f.binaryTag hM hS (hX _) (fun x c G h1 ⟨L, a1, a2, a3⟩ h2 h3 => by
      obtain ⟨hScaledBound, hCapacityBound⟩ := (field_degree_bound_trans (B := Set.range x) hG ⟨L, a1, a2, by
        rintro _ ⟨i, rfl⟩
        simpa [h1] using a3 c i⟩).finiteDimensional_adjoin2
      exact nonzeroPointFinset.spec f.hField2 ht x _ G hScaledBound hCapacityBound h2 h3) hq hDegreeCond
  have hpV : p ∈ {τ ∈ V | ∀ i, θ τ (j i) = (embed2 θ c₀ p ∘ j) i * θ τ c₀} :=
    ⟨hW.2.1 ⟨hp, fun _ _ h => h⟩, fun i => (div_mul_cancel₀ _ hc).symm⟩
  have hnj := f.hRateBound2 A κ X θ 𝒯 SpecialSet2 sp KernelTestBounds ζ hM hS (PrimeFieldClosure K) (countable_algebraic_closure_subfield K) hac V (hV.closure_subset2 subset_algebraic_closure) p hp hW c₀ j hc
    (alg_indep_algebraic_closure_iff.2 hs)
  have hCoordAlgebraic : ∀ c, embed2 θ c₀ p c ∈ algebraicClosure (adjoinPointAndCoordinates K ζ (embed2 θ c₀ p ∘ j)) ℂ := fun c => by
    refine mem_algebraic_closure_of_dependent_cons (K := PrimeFieldClosure K) _
      (fun k hk => is_algebraic_of_subfield_le3 (le_adjoined_field _) (mem_algebraicClosure_iff.1 hk)) (coord_mem_adjoined_field _) (alg_indep_algebraic_closure_iff.2 hs) _ fun hi => ?_
    have hle := ((((f.binaryTag A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (PrimeFieldClosure K) hac p hp).2 c₀ hc).2 _).2
      ⟨Fin.cons c j, by rw [Fin.comp_cons]; exact hi⟩
    omega
  obtain ⟨d, σ, hSigmaFix, hSigmaAux, hpd, hSigmaSpec⟩ := (f.hFieldTower _ (countable_adjoined_field (embed2 θ c₀ p ∘ j))).2.2 κ (θ p) (hM.ne p hp) fun c₁ c => by
    rw [← PrimeFiltrationFamily.projective_ratio_eq hc]
    exact mem_algebraicClosure_iff.1 (div_mem (hCoordAlgebraic c) (hCoordAlgebraic c₁))
  have hSigmaFixZeta : ∀ i, σ i ζ = ζ := fun i => hSigmaFix i ζ (Subfield.subset_closure (.inl (.inr rfl)))
  choose q hq hCoordinateSpec using fun i => hS.is_galois_of_algebraic_alg_closed (σ i) (hSigmaFixZeta i) p hp
  have hqV := fun i => ((((f.hDyadicTheta A κ X θ 𝒯 SpecialSet2 sp KernelTestBounds ζ hM hS).2.2 (σ i) (hSigmaFixZeta i)).2 p (q i) (hq i)).2 _ (hSigmaFix i)).2 _
    ((hV.inter_linear_conditions _ (le_adjoined_field _) c₀ j _ (coord_mem_adjoined_field _)).closure_subset2 subset_rfl)
  have hinj : ∀ i i', NonzeroScalarProportional (θ (q i)) (θ (q i')) → i = i' := fun i i' h =>
    hSigmaSpec i i' (orthogonal_of_common_representatives (hq i).2.2 (hq i').2.2 h)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨L, a1, a2, a3⟩ := hpd
  have hdPos : 0 < d := Module.finrank_pos.trans_le a2
  have hD := hK.scaled_adjoint_product_nonneg
  have hdLe : d ≤ d₀ := hd d (by
    have := hO _ (hV.inter_linear_conditions ⊤ (Set.subset_univ _) c₀ j (embed2 θ c₀ p ∘ j) fun _ => trivial) (dim X (coordForm θ) (sp p))
      (b * (D * z * d) ^ b) (Finset.univ.image q) (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun i _ =>
        ⟨(hqV i).1.1 hpV, hCoordinateSpec i, hSpecialBound d _ (hq i).2.1 (support_degree_at_most_of_orthogonal (hSigmaAux i) (hq i).2.2)⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg q (hinj i i' h))
      (Finset.forall_mem_image.2 fun i _ h => hnj ((hqV i).2 h))
    rwa [hcard] at this)
  exact ⟨hpV, hnj, ⟨L, a1, a2.trans hdLe, a3⟩, hSpecialBound d₀ p hp ⟨L, a1, a2.trans hdLe, a3⟩⟩

theorem optimal_relations_and_special_bound {W : Set A} (hW : Optimal2 X (coordForm θ) SpecialSet2 V W) (hw : dim X (coordForm θ) W = w) :
    (∀ c : Fin (w + 2) → κ, ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ CoordDual K ((Fintype.card κ + 1) * (z * d₀) + 1) P ∧
      ∀ τ ∈ W, eval (θ τ ∘ c) P = 0) ∧
    ∃ p ∈ X, IsLeast {S | SpecialSet2 S ∧ W ⊆ S} (sp p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, KernelTestBounds (sp p) N := by
  have hle := ring_krull_dim_le_of_trdeg_le f hM hW.1
  obtain ⟨p, hp, rfl⟩ := exists_point_of_optimal f hM hS hK hV hW
  have hac := is_alg_closed_algebraic_closure_subfield K
  have hExistsIndepCoords : ∀ c₀, θ p c₀ ≠ 0 → ∃ j : Fin w → κ, AlgebraicIndependent K (embed2 θ c₀ p ∘ j) := fun c₀ hc =>
    (((((f.binaryTag A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (PrimeFieldClosure K) hac p hp).2 c₀ hc).2 w).1 hw.ge).imp fun _ => alg_indep_algebraic_closure_iff.1
  refine ⟨fun c => ?_, p, hp, ⟨⟨(hS.least p hp).1.1, ((f.hDyadicTheta A κ X θ 𝒯 SpecialSet2 sp KernelTestBounds ζ hM hS).2.1 (PrimeFieldClosure K) hac p hp).1⟩,
    fun S h => (hS.least p hp).2 ⟨h.1, h.2 ⟨hp, fun _ _ h => h⟩⟩⟩, ?_⟩
  · have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) K), P ≠ 0 ∧ k ≤ (Fintype.card κ + 1) * (z * d₀) + 1 ∧
        P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap K ℂ) (rename c P)) = 0 := by
      by_cases hc : θ p (c 0) = 0
      · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
      obtain ⟨R, r1, r2, hRelationSpec⟩ := exists_nonzero_relation_of_bounded_degree (A := K) (n := z * d₀) (embed2 θ (c 0) p) (hExistsIndepCoords _ hc) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := (exists_bounded_specialization_on_fiber f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.1
        exact field_degree_bound_trans (adjoin_root_unity_degree_bound hz hζ _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap K _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
        (c ∘ Fin.succ)
      obtain ⟨P, p1, p2, hStep16⟩ := exists_homogenization R r1
      refine ⟨_, P, p1, (r2.trans (Nat.mul_le_mul_right _ (by omega))).trans (Nat.le_succ _), p2, ?_⟩
      rw [← PrimeFiltrationFamily.eval_projective_eq_zero_iff (p2.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← hRelationSpec, ← hStep16]
      congr 2
      funext i
      exact Fin.cases (div_self hc) (fun _ => rfl) i
    obtain ⟨k, P, p1, p2, hStep16, hPolySpec⟩ := this
    refine ⟨map (algebraMap K ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 p1,
      ⟨⟨k, p2, hStep16.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
    rw [← eval_rename, ← map_rename]
    exact hτ.2 _ ⟨k, _, hStep16.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact subset_algebraic_closure (Subtype.prop _), rfl⟩ hPolySpec
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := hExistsIndepCoords c₀ hc
    exact (exists_bounded_specialization_on_fiber f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.2

theorem optimal_family_card_le {n₀ : ℕ} (h₀ : 0 < d₀) (hn : ∀ a, a ^ n ≤ C ^ n * (b * (D * z * d₀) ^ b) → a ≤ n₀) (𝒮 : Finset (Set A))
    (hSpecialAll : ∀ W ∈ 𝒮, Optimal2 X (coordForm θ) SpecialSet2 V W) : 𝒮.card ≤ n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) := by
  classical
  have := hK.countable3
  have hD := hK.scaled_adjoint_product_nonneg
  have hac := is_alg_closed_algebraic_closure_subfield K
  have hKc : Countable (PrimeFieldClosure K) := countable_algebraic_closure_subfield K
  have hZetaAlgebraic : ζ ∈ PrimeFieldClosure K := mem_algebraicClosure_iff.2
    ⟨_, (Polynomial.monic_X_pow_sub_C (1 : K) hz.ne').ne_zero, by simp [hζ]⟩
  have hFieldSpec11 := (f.hDyadicTheta A κ X θ 𝒯 SpecialSet2 sp KernelTestBounds ζ hM hS).2.2
  choose tt hTTSpec using (f.fieldTag _ hKc).2
  have key : ∀ W : 𝒮, ∃ (v : Fin (Fintype.card κ + 1) × κ × Σ w : Fin (Fintype.card κ + 1), Fin w → κ) (p : A), p ∈ X ∧
      pointClosureOver X θ (PrimeFieldClosure K) p = W ∧ dim X (coordForm θ) (sp p) = v.1 ∧ p ∈ {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} ∧
      ¬ IsOptimalAt X θ sp {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} p ∧
      ∃ N ≤ b * (D * z * d₀) ^ b, KernelTestBounds (sp p) N := fun ⟨W, hW⟩ => by
    have hW := hSpecialAll W hW
    obtain ⟨p, hp, e⟩ := exists_point_of_optimal f hM hS hK hV hW
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := ((((f.binaryTag A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (PrimeFieldClosure K) hac p hp).2 c₀ hc).2 (dim X (coordForm θ) W)).1
      (by rw [e])
    obtain ⟨σ, hSigmaFix2, hSigmaSpec2⟩ := (f.hFieldTower _ hKc).1 _ _ _ hj (hTTSpec _)
    obtain ⟨p', hconj, -⟩ := hS.is_galois_of_algebraic_alg_closed σ (hSigmaFix2 ζ hZetaAlgebraic) p hp
    have e' := (((hFieldSpec11 σ (hSigmaFix2 ζ hZetaAlgebraic)).2 p p' hconj).2 _ hSigmaFix2).1.trans e
    obtain ⟨-, hp', a, ha, hCoordEq⟩ := hconj
    have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun hCoordEq c
    have h1 := exists_bounded_specialization_on_fiber f hM hS hz hζ hK hV hb hX hO hd hp' (e' ▸ hW) (by rw [e']) (c₀ := c₀)
      (by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc)) (j := j) (funext fun i => by
        rw [← hSigmaSpec2 i]
        simp only [Function.comp_apply, embed2, hθ, map_div₀]
        exact mul_div_mul_left _ _ ha) (alg_indep_algebraic_closure_iff.1 (hTTSpec _))
    exact ⟨(⟨_, Nat.lt_succ_of_le (ring_krull_dim_le_of_trdeg_le f hM (hS.sub _ (hS.least p' hp').1.1).1)⟩, c₀,
      ⟨⟨_, Nat.lt_succ_of_le (ring_krull_dim_le_of_trdeg_le f hM hW.1)⟩, j⟩), p', hp', e', rfl, h1.1, h1.2.1, h1.2.2.2⟩
  choose v p k1_2 k2 hLower8 hPowEq19 hMulLe18 hWitness34 using key
  have hinj : ∀ W W', NonzeroScalarProportional (θ (p W)) (θ (p W')) → W = W' := fun W W' h => Subtype.ext (by
    rw [← k2, ← k2]
    exact (((hFieldSpec11 (RingEquiv.refl ℂ) rfl).2 _ _ ⟨k1_2 W, k1_2 W', h⟩).2 _ fun _ _ => rfl).1.symm)
  rw [← Fintype.card_coe]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := v) (fun _ _ => Finset.mem_univ _) n₀ fun u _ => hn _ ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · rw [← Finset.card_image_of_injective (f := p) _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩]
    exact hO _ (hV.inter_linear_conditions ⊤ (Set.subset_univ _) u.2.1 u.2.2.2 (tt u.2.2.1) fun _ => trivial) u.1 _ _
      (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ ⟨hPowEq19 W, hLower8 W, hWitness34 W⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg p (hinj i i' h))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ hMulLe18 W)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun]
    generalize Fintype.card κ = m
    have : ∑ x : Fin (m + 1), m ^ (x : ℕ) ≤ (m + 1) * (m + 1) ^ m := by
      refine (Finset.sum_le_card_nsmul _ _ ((m + 1) ^ m) fun x _ => ?_).trans (by simp)
      exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.1 x.2))
    calc _ ≤ (m + 1) * ((m + 1) * ((m + 1) * (m + 1) ^ m)) := by gcongr; omega
      _ = _ := by ring

end GrowthBounds.negStep
