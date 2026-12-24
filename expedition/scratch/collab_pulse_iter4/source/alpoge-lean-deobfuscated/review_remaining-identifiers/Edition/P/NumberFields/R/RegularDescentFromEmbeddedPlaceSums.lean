/- Reading edition
Uses specialization of logarithmic tangent minors and embedded field place sum estimates
to derive regular descent alternatives for bounded sum and product states.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements
import P.Arithmetic.T.TangentUniquenessFromJacobian
import P.Arithmetic.J.JacobianNonvanishingUnderSpecialization
import P.Arithmetic.A.AlgebraicDependenceExceptionalStep
import P.Arithmetic.S.SpecialisationExistenceStep
import P.Arithmetic.I.ImplicitTangentFrameStep
import P.Arithmetic.T.TangentSpecializationByUniqueness
import P.Arithmetic.T.TangentMinorsOverGeneratedFields

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open NumberField Height MvPolynomial Module ArithmeticCore.V
open StatementData (ht)
open ArithmeticCore.V.Vojta (Good Lift Bounded2 Exceptional2 AlgOfSize2 Specialises2 IsTangentData tangentLogMinor SumProductState TangentUniquenessAndQuotientBounds IndependentParameterField)
open ArithmeticCore.V.Vojta.Field (Sized2 IsAdmissible8)
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep (tangent_uniqueness jacobian_ne_zero_of_specialization exceptional_of_algebraic_dependence exists_specialisation_of_finset tangent_frame_size_bounds tangent_specialization_of_uniqueness
  tangent_minors_over_generated_field)
open Fintype (card)

private theorem bounded_mono2 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_of_size_mono3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, bounded_mono2 hb hg, hx⟩

private theorem exceptional_mono6 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : Exceptional2 e t)
    (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono2 hb he, hz⟩

private theorem small_aux_polynomial_degree_mono {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : HasBoundedRelation e r t) (he : e ≤ e') : HasBoundedRelation e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

private theorem sized_mono4 {g g' : ℕ} {X : DerivationFrame} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (h : Sized2 g X y c w) (hg : g ≤ g') : Sized2 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_of_size_mono3 (h.size.1 j) hg,
    fun l => alg_of_size_mono3 (h.size.2.1 l) hg, fun i => alg_of_size_mono3 (h.size.2.2 i) hg⟩

private theorem sq_add_two_mul_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b * b + 2 * b ≤ G b := by
  calc b * b + 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem self_le_iterate11 {G : ℕ → ℕ} (hG : Good G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((by omega : G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (sq_add_two_mul_le_growth2 hG _))

private theorem growth_iterate_mono17 {G : ℕ → ℕ} (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (self_le_iterate11 hG k b'))

private theorem iterate_le_lift_of_le_ninety_nine {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (growth_iterate_mono17 hL.1 hi le_rfl).trans (hL.2 b)

private theorem two_mul_iterate_le_succ_iterate {G : ℕ → ℕ} (hG : Good G) (k b : ℕ) : 2 * G^[k] b ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (by omega : 2 * G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (sq_add_two_mul_le_growth2 hG _)

private theorem card_add_card_le_growth2 {G : ℕ → ℕ} (hG : Good G) {g : ℕ} {σ ν : Type} [Fintype σ] [DecidableEq σ]
    [Fintype ν] (B : Type) [Fintype B] (hB : card B ≤ card (σ → σ ⊕ ν)) (hg : card (σ ⊕ ν) ≤ g) :
    card σ + card B ≤ G g := by
  have hs : card σ ≤ g := by rw [Fintype.card_sum] at hg; omega
  have hP : card B ≤ (g + 2) ^ g := by
    refine hB.trans ?_
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  calc card σ + card B ≤ g + (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := by
      have h2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
      rw [h2]
      nlinarith [Nat.mul_le_mul_right g h1]
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hG.2 g

private theorem val_eq_map_of_mem {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (h : a ∈ z.A) :
    z.val a = z.φ ⟨a, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem coord_ne_zero_of_tangent_log_minor_ne_zero4 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : tangentLogMinor x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  exact h (Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0])

private theorem tangent_log_minor_ne_zero_and_val_eq2 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : RationalPoint2 K F)
    {x' : ι → K} {v' : σ → ι → K} {x : ι → F} {v : σ → ι → F} {I : σ → ι}
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (hWitness : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l)
    (hinv : ∀ t, (x' (I t))⁻¹ ∈ z.A) (hNonzero : tangentLogMinor x v I ≠ 0) :
    tangentLogMinor x' v' I ≠ 0 ∧ z.val (tangentLogMinor x' v' I) = tangentLogMinor x v I := by
  let M : Matrix σ σ z.A := Matrix.of fun s t => ⟨v' s (I t) * (x' (I t))⁻¹, z.A.mul_mem (hWitness s (I t)).1 (hinv t)⟩
  have hMinorDet : tangentLogMinor x' v' I = (M.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    unfold tangentLogMinor
    congr 1
    ext s t
    simp [M, div_eq_mul_inv]
  have hInvVal : ∀ t, z.φ ⟨(x' (I t))⁻¹, hinv t⟩ = (x (I t))⁻¹ := by
    intro t
    have h0 : x' (I t) ≠ 0 := by
      intro h0
      have := (hx (I t)).2
      rw [h0, val_eq_map_of_mem z z.A.zero_mem] at this
      exact coord_ne_zero_of_tangent_log_minor_ne_zero4 hNonzero t (by rw [← this]; exact map_zero z.φ)
    apply eq_inv_of_mul_eq_one_right
    rw [← (hx (I t)).2, val_eq_map_of_mem z (hx (I t)).1, ← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hValEq14 : z.val (tangentLogMinor x' v' I) = tangentLogMinor x v I := by
    rw [hMinorDet, val_eq_map_of_mem z M.det.2, RingHom.map_det]
    unfold tangentLogMinor
    congr 1
    ext s t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    rw [show (⟨v' s (I t) * (x' (I t))⁻¹, _⟩ : z.A) = ⟨v' s (I t), (hWitness s (I t)).1⟩ * ⟨(x' (I t))⁻¹, hinv t⟩ from rfl,
      map_mul, hInvVal, ← val_eq_map_of_mem z (hWitness s (I t)).1, (hWitness s (I t)).2, div_eq_mul_inv]
  refine ⟨fun h0 => hNonzero ?_, hValEq14⟩
  rw [← hValEq14, h0, val_eq_map_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private theorem place_log_jacobian_sum_congr2 {F B B' ι ι' : Type} [Field F] [NumberField F] {j : B → F} {u : B → ι → F}
    {a : InfinitePlace F → B} {b : FinitePlace F → B} {j' : B' → F} {u' : B' → ι' → F} {a' : InfinitePlace F → B'}
    {b' : FinitePlace F → B'} (ha : ∀ w, j (a w) = j' (a' w)) (hb : ∀ w, j (b w) = j' (b' w))
    (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    placeLogSum j u a b = placeLogSum j' u' a' b' := by
  unfold placeLogSum
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha]
  · refine finsum_congr fun w => ?_
    rw [hb]
    congr 1
    classical
    exact if_congr (hu w) rfl rfl

private theorem has_small_aux_polynomial_of_comp_equiv {α β F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} (E : α ≃ β)
    {t : β → F} (h : HasBoundedRelation e r (t ∘ E)) : HasBoundedRelation e r t := by
  obtain ⟨H, hH, hIndexWeightEq, hCoeffSpec16, homogeneousEvaluation⟩ := h
  refine ⟨rename E H, ?_, (totalDegree_rename_le _ _).trans hIndexWeightEq, fun d => ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ E.injective (h0.trans (map_zero _).symm))
  · have hd : (d.mapDomain E.symm).mapDomain E = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hd, coeff_rename_mapDomain _ E.injective]
    exact hCoeffSpec16 _
  · rw [eval_rename]
    exact homogeneousEvaluation

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)


private theorem specialises_right_of_sum_elim {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : Specialises2 (Sum.elim c' x') (Sum.elim c x)) : Specialises2 x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

private theorem small_aux_polynomial_of_embedded_place_sum (hExtension35 : heightRecursionProperties) (G : ℕ → ℕ) (hG : Good G) (hL : Vojta.Size2.BoxEstimates G)
    (hSR : ChartMergeStatement G) (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (S : SumProductState σ) (X : DerivationFrame) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (embed15 : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (shiftDerivation : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ) (hcard : card (σ ⊕ ν) ≤ g) (hT : ∀ i, X.T i = x' (.inl (embed15 i)))
    (hS : Sized2 (G g) X (S.restrictedCoordinates c' (x' ∘ .inl)) c' x')
    (hWitness : ∀ s l, AlgOfSize2 (G^[5] g) (S.restrictedCoordinates c' (x' ∘ .inl)) (v' s l))
    (hIndexJ : ∀ I, AlgOfSize2 (G^[5] g) (S.restrictedCoordinates c' (x' ∘ .inl)) (tangentLogMinor x' v' I))
    (hfg : (⊤ : IntermediateField ℚ K₀).FG) (hx₀ : ι ∘ x₀ = x')
    (hfr : ∀ I : σ → σ ⊕ ν, ι (logJacobianDet shiftDerivation (x₀ ∘ I ∘ e)) = tangentLogMinor x' v' I) :
    ∃ 𝒢 : Finset X.K, IsAdmissible8 (G^[30] g) (S.restrictedCoordinates c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
        ∀ (z : RationalPoint2 X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → Vojta.IsExceptionalPoint g x v → parameterBound4 (G^[60] g') F ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          HasBoundedRelation (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i) := by
  classical
  have hGLeIterFive : G g ≤ G^[5] g := by simpa using growth_iterate_mono17 hG (show 1 ≤ 5 by norm_num) (le_refl g)
  have hx' : ∀ l, x' l = ι (x₀ l) := fun l => (congrFun hx₀ l).symm
  let B := {I : σ → σ ⊕ ν // tangentLogMinor x' v' I ≠ 0}
  let u : B → Fin (card σ) → K₀ := fun I => x₀ ∘ I.1 ∘ e
  have hIotaU : ∀ a i, ι (u a i) = x' (a.1 (e i)) := fun a i => (hx' _).symm
  have hIotaMinor : ∀ a, ι (logJacobianDet shiftDerivation (u a)) = tangentLogMinor x' v' a.1 := fun a => hfr a.1
  have hT₀ : X.T = ι ∘ fun i => x₀ (.inl (embed15 i)) := funext fun i => by simp [hT, hx']
  have hnB : card σ + card B ≤ G^[5] g :=
    (card_add_card_le_growth2 hG B (Fintype.card_subtype_le _) hcard).trans hGLeIterFive
  obtain ⟨famData, hFamSpec, hrel⟩ := hSR (G^[5] g) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) (S.restrictedCoordinates c' (x' ∘ .inl)) c' x'
    (sized_mono4 hS hGLeIterFive) K₀ hfg ι (card σ) shiftDerivation (fun i => x₀ (.inl (embed15 i))) hT₀ B u hnB
    (fun a i => by rw [hIotaU]; exact alg_of_size_mono3 (hS.size.2.1 _) hGLeIterFive)
    (fun a => ⟨fun h0 => a.2 (by rw [← hIotaMinor, h0, map_zero]), by rw [hIotaMinor]; exact hIndexJ a.1⟩)
  let E : IndependentParameterField := { K := X.K, τ := S.U ⊕ S.T, y := S.restrictedCoordinates c' (x' ∘ .inl), indep := hS.indep }
  have hInvExceptional : ∀ l, AlgOfSize2 (G^[6] g) (S.restrictedCoordinates c' (x' ∘ .inl)) (x' l)⁻¹ := by
    intro l
    have h := (hL.1 E (G g) (x' l) (x' l) (hS.size.2.1 l) (hS.size.2.1 l)).2.2.2.1
    exact alg_of_size_mono3 h (by simpa using growth_iterate_mono17 hG (show 2 ≤ 6 by norm_num) (le_refl g))
  refine ⟨famData ∪ (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪ Finset.univ.image fun l => (x' l)⁻¹,
    ⟨?_, ?_⟩, fun s l => ?_, ?_⟩
  · have hs : card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
    have h1 := Finset.card_union_le (famData ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      (Finset.univ.image fun l => (x' l)⁻¹)
    have h2 := Finset.card_union_le famData (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν)))) (f := fun p => v' p.1 p.2)
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
    rw [Finset.card_univ, Fintype.card_prod] at h3
    rw [Finset.card_univ] at h4
    have h5 : card σ * card (σ ⊕ ν) + card (σ ⊕ ν) ≤ g * g + 2 * g :=
      by nlinarith [Nat.mul_le_mul hs hcard]
    have hQuadLe : g * g + 2 * g ≤ G^[6] g :=
      (sq_add_two_mul_le_growth2 hG g).trans (by  simpa using growth_iterate_mono17 hG (show 1 ≤ 6 by norm_num) (le_refl g))
    have h7 : famData.card ≤ G^[6] g := by
      have := hFamSpec.1
      rwa [← Function.iterate_succ_apply' G 5] at this
    have hTwoIterLe : 2 * G^[6] g ≤ G^[7] g := two_mul_iterate_le_succ_iterate hG 6 g
    have hIterLe : G^[7] g ≤ G^[30] g := growth_iterate_mono17 hG (by norm_num) le_rfl
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
    · have := hFamSpec.2 f hf
      rw [← Function.iterate_succ_apply' G 5] at this
      exact alg_of_size_mono3 this (growth_iterate_mono17 hG (by norm_num) le_rfl)
    · exact alg_of_size_mono3 (hWitness p.1 p.2) (growth_iterate_mono17 hG (by norm_num) le_rfl)
    · exact alg_of_size_mono3 (hInvExceptional l) (growth_iterate_mono17 hG (by norm_num) le_rfl)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))
  intro F _ _ g' r hg' hr z x v c h𝒢 hx hc hFamA hFamB hdisc hcj
  obtain ⟨a₀, b₀, ha₀, hb₀, hlt⟩ := hFamB
  have hEntryMemVal : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l := fun s l =>
    ⟨h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))),
      hFamA s l⟩
  have hinv : ∀ l, (x' l)⁻¹ ∈ z.A := fun l =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have key : ∀ I, tangentLogMinor x v I ≠ 0 → tangentLogMinor x' v' I ≠ 0 ∧ z.val (tangentLogMinor x' v' I) = tangentLogMinor x v I :=
    fun I hI => tangent_log_minor_ne_zero_and_val_eq2 z hx hEntryMemVal (fun t => hinv _) hI
  let a : InfinitePlace F → B := fun w => ⟨a₀ w, (key _ (ha₀ w)).1⟩
  let b : FinitePlace F → B := fun w => ⟨b₀ w, (key _ (hb₀ w)).1⟩
  set J := ∑ l, ht (x l) with hJDef2
  have hEvalEq : placeLogSum (fun β => z.val (ι (logJacobianDet shiftDerivation (u β)))) (fun β i => z.val (ι (u β i))) a b =
      placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a₀ b₀ := by
    refine place_log_jacobian_sum_congr2 (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · rw [hIotaMinor]; exact (key _ (ha₀ w)).2
    · rw [hIotaMinor]; exact (key _ (hb₀ w)).2
    · simp only [hIotaU, (hx _).2]
      exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨s, h⟩ => ⟨e.symm s, by simpa using h⟩⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL₁ : (finrank ℚ F : ℝ) * J = ∑ l, logHeight₁ (x l) := by
    rw [hJDef2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
  have hSumNonneg : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hgLeIterFive : (g : ℝ) ≤ G^[5] g := by exact_mod_cast self_le_iterate11 hG 5 g
  have hineq : ∀ fs : ℝ, (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < fs →
      (finrank ℚ F : ℝ) * J ≤ ((G^[5] g : ℕ) + 1 : ℝ) * fs := by
    intro fs hFs
    have hg1 : (0 : ℝ) < g + 1 := by positivity
    have hpos : 0 < fs := lt_of_le_of_lt (by positivity) hFs
    rw [hL₁]
    have : ∑ l, logHeight₁ (x l) < (g + 1) * fs := by
      rw [one_div, inv_mul_lt_iff₀ hg1] at hFs
      exact hFs
    nlinarith
  have hJNonneg : 0 ≤ J := Finset.sum_nonneg fun l _ => ht_nonneg _
  have hrPos : 0 < r := by
    by_contra h
    replace h := not_lt.mp h
    have : (g' : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hIterBound : (G (G^[6] g') : ℝ) ≤ G^[60] g' := by
    rw [← Function.iterate_succ_apply' G 6]
    exact_mod_cast growth_iterate_mono17 hG (by norm_num) le_rfl
  have hRelApplied := hrel F (G^[6] g') r ?_ ?_ z J (fun f hf => h𝒢 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    (((hExtension35 F).2.1 _ _ (by exact_mod_cast hIterBound)).trans hdisc)
    (fun j => by rw [(hc j).2]; exact (mul_le_mul_of_nonneg_right hIterBound (ht_nonneg _)).trans (hcj j))
    (fun l => by rw [(hx l).2]; exact Finset.single_le_sum (fun i _ => ht_nonneg (x i)) (Finset.mem_univ l))
    a b (by rw [hEvalEq]; exact_mod_cast hineq _ hlt)
  · have hValT : (fun i => z.val (X.T i)) = (fun i : S.T => x (.inl i)) ∘ embed15 :=
      funext fun i => by rw [hT]; exact (hx _).2
    rw [hValT, ← Function.iterate_succ_apply' G 5] at hRelApplied
    obtain ⟨H, hH, hIndexWeightEq, hCoeffSpec16, homogeneousEvaluation⟩ := has_small_aux_polynomial_of_comp_equiv embed15 hRelApplied
    exact ⟨H, hH, hIndexWeightEq.trans (growth_iterate_mono17 hG (by norm_num) le_rfl), hCoeffSpec16, homogeneousEvaluation⟩
  · exact growth_iterate_mono17 hG (by norm_num) hg'
  · have h1 : (g' : ℝ) ≤ G^[6] g' := by exact_mod_cast self_le_iterate11 hG 6 g'
    nlinarith


theorem place_specialization_step : FieldReductionOfFrameEstimates := by
  intro hExtension35 hTB G G' hL hEstimates hPowLeT hFiniteFibre hPBound hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT hApprox hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', embed15, hCSpec, hSizeAux, hSp, hAuxSpec⟩ := hFiniteFibre g σ ν F ρ S x v c hcard hρ hS hT hApprox
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (exceptional_mono6 (exceptional_of_algebraic_dependence G hG hEstimates g σ ν F S X c' x' c x hSizeAux hSp hind)
      (iterate_le_lift_of_le_ninety_nine hL (by norm_num) g))
  obtain ⟨v', hT', hv', hIndexJ⟩ := tangent_frame_size_bounds G hG hEstimates hPowLeT g σ ν ρ S X c' x' hcard hρ hSizeAux hAuxSpec
    (jacobian_ne_zero_of_specialization σ ν X.K F ρ x' x (specialises_right_of_sum_elim hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, shiftDerivation, x₀, e, hFG, hEmbed, hSpecAux⟩ := tangent_minors_over_generated_field tangent_uniqueness hTB σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, hFewOpt, hGenAux, hrel⟩ :=
    small_aux_polynomial_of_embedded_place_sum hExtension35 G hG hEstimates hSR g σ ν S X c' x' v' embed15 K₀ ι shiftDerivation x₀ e hcard hCSpec hSizeAux hv' hIndexJ hFG hEmbed hSpecAux
  rcases exists_specialisation_of_finset G hG hEstimates hPBound g σ ν S X c' x' 𝒢 hSizeAux hFewOpt F c x hSp with hE | ⟨z, hZMem15, hZSpec24, hzx⟩
  · exact .inr (.inl (exceptional_mono6 hE (iterate_le_lift_of_le_ninety_nine hL (by norm_num) g)))
  have hValEq14 := tangent_specialization_of_uniqueness tangent_uniqueness σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => hZMem15 _ (hGenAux s l)
  have hle : G^[60] g' ≤ G' g' := iterate_le_lift_of_le_ninety_nine hL (by norm_num) g'
  refine .inr (.inr (small_aux_polynomial_degree_mono (hrel F g' r hg' hr z x v c hZMem15 hzx hZSpec24 hValEq14 hV ?_ ?_)
    (iterate_le_lift_of_le_ninety_nine hL (by norm_num) g)))
  · exact ((hExtension35 F).2.1 _ _ hle).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (ht_nonneg _)).trans (hc j)

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
