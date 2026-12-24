/- Reading edition
Constructs a derivation frame and chart from lifted coordinates, preserving coordinate
height bounds and transferring exceptionalness or bounded relations to the original data.
-/

module
public import P.Arithmetic.R.RegularLiftExtensionCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.SubstMap
open Fintype (card)

namespace LiftedChartOfBasisAndDuals

theorem bounded_rename_of_injective19 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem exceptional_of_comp_injective {σ σ' R : Type} [CommRing R] {e : ℕ} {t : σ → R} {f : σ' → σ}
    (hf : Function.Injective f) (h : Exceptional2 e (t ∘ f)) : Exceptional2 e t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f hf (h'.trans (map_zero _).symm)), bounded_rename_of_injective19 hf hb, ?_⟩
  rw [aeval_rename]
  exact h0

theorem bounded_relation_of_comp_equiv {σ σ' F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} {t : σ → F} (f : σ' ≃ σ)
    (h : HasBoundedRelation e r (t ∘ f)) : HasBoundedRelation e r t := by
  obtain ⟨H, hH, hd, hc, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f f.injective (h'.trans (map_zero _).symm)),
    (totalDegree_rename_le _ _).trans hd, fun α => ?_, ?_⟩
  · have hα : α = Finsupp.mapDomain f (Finsupp.mapDomain f.symm α) := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [hα, coeff_rename_mapDomain f f.injective]
    exact hc _
  · rw [eval_rename]
    exact h0

theorem eq_top_of_mem_generators_and_images {K K' ι σ : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] [Algebra K K']
    {v : ι → K} (hWitness : gen v = ⊤) {x : σ → K'} (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (L : IntermediateField ℚ K') (hvMem20 : ∀ i, algebraMap K K' (v i) ∈ L) (hxL : ∀ i, x i ∈ L) : L = ⊤ := by
  have hK : ∀ f : K, algebraMap K K' f ∈ L := by
    intro f
    have hle : gen v ≤ L.comap (algebraMap K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hvMem20 i
    exact hle (hWitness ▸ IntermediateField.mem_top)
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin K (Set.range x) := hx ▸ IntermediateField.mem_top
  have hle : (IntermediateField.adjoin K (Set.range x)).toSubfield ≤ L.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact hK f
    · exact hxL i
  exact hle hy

variable (X : GaussianRayAgreement) {τ : Type} [Fintype τ] (S : SumProductState (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [CharZero K']
  [Algebra X.K K'] (x' : S.γ ⊕ τ → K')

def extendedGenerators : X.ι ⊕ τ → K' := Sum.elim (algebraMap X.K K' ∘ X.w) (x' ∘ Sum.inr)

def liftedChart (htop : gen (Sum.elim (extendedParameters X S x') (extendedGenerators X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (extendedParameters X S x')) (combinedPoint2 X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (hWitness : ∀ i, ∀ x ∈ gen (extendedParameters X S x'), D i x = 0)
    (hd : ∀ i j, D i ((combinedPoint2 X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) : DerivationFrame where
  K := K'
  κ := gen (extendedParameters X S x')
  finiteSet := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  fg := by
    refine ⟨(Set.finite_range (Sum.elim (extendedParameters X S x') (extendedGenerators X S x'))).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro y _
    have hle : gen (Sum.elim (extendedParameters X S x') (extendedGenerators X S x')) ≤
        (IntermediateField.adjoin (gen (extendedParameters X S x')) (Set.range (Sum.elim (extendedParameters X S x') (extendedGenerators X S x')))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
    exact hle (htop ▸ IntermediateField.mem_top)
  s := S.T.card
  T := combinedPoint2 X S x' ∘ S.T.equivFin.symm
  basis := hb
  D := D
  vertical := hWitness
  dual := hd

def chart2 (htop : gen (Sum.elim (extendedParameters X S x') (extendedGenerators X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (extendedParameters X S x')) (combinedPoint2 X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (hWitness : ∀ i, ∀ x ∈ gen (extendedParameters X S x'), D i x = 0)
    (hd : ∀ i j, D i ((combinedPoint2 X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) (z' : RationalPoint2 K' ℚ)
    (hloc : InvMemOfValNeZero z')
    (hmem : (∀ k, extendedParameters X S x' k ∈ z'.A) ∧ (∀ l, extendedGenerators X S x' l ∈ z'.A) ∧
      ∀ i, (combinedPoint2 X S x' ∘ S.T.equivFin.symm) i ∈ z'.A) : GaussianRayAgreement where
  toDerivationFrame := liftedChart X S x' htop hb D hWitness hd
  γ := X.γ ⊕ S.γ
  ι := X.ι ⊕ τ
  c := (extendedParameters X S x' : X.γ ⊕ S.γ → K')
  w := (extendedGenerators X S x' : X.ι ⊕ τ → K')
  m := S.U.card
  j := fun k => Sum.inr (S.U.equivFin.symm k : S.γ)
  z := z'
  isLocal := hloc
  mem := hmem

omit [CharZero K'] in
theorem lifted_selected_coordinate_eq (a : Fin X.m ↪ S.γ)
    (heq : ∀ i ∉ freeCoordinates2 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extensionEquations X S a i) = 0)
    (k : Fin X.m) : x' (.inl (a k)) = algebraMap X.K K' (X.c (X.j k)) := by
  classical
  have hnot : (Sum.inl (a k) : S.γ ⊕ τ) ∉ freeCoordinates2 X S a := by
    simp only [freeCoordinates2, Finset.inl_mem_disjSum, Finset.mem_filter, not_and, not_forall, not_not]
    exact fun _ => ⟨k, rfl⟩
  have hch : ∀ h : ∃ k', a k' = a k, h.choose = k := fun h => a.injective h.choose_spec
  have hex : ∃ k', a k' = a k := ⟨k, rfl⟩
  have h := heq _ hnot
  simp only [extensionEquations, Sum.elim_inl, hex, ↓reduceDIte, hch, map_sub, aeval_X,
    Sum.elim_inr, Function.comp_apply, GaussianRayAgreement.y, sub_eq_zero] at h
  exact h

end LiftedChartOfBasisAndDuals

open LiftedChartOfBasisAndDuals in
theorem lifted_chart_of_basis_and_duals : LiftedChartOfBasisAndDuals := by
  intro dual indep deriv transfer X g e τ _ ω S c a K' _ _ _ x' z' hX hτ hS he hT ha hloc hLocAux hx' heq hind htop
    imported_bound_spec hb
  classical
  set eT := S.T.equivFin
  set equivFin2 := S.U.equivFin
  set t₀ : Fin X.s ⊕ τ → ℚ := Sum.elim (X.z.val ∘ X.T) ω
  have hb' : IsTranscendenceBasis (gen (extendedParameters X S x')) (combinedPoint2 X S x' ∘ eT.symm) := hb.comp_equiv eT.symm
  obtain ⟨D, hDSpec, hDProp⟩ := dual K' (gen (extendedParameters X S x')) S.T.card _ hb'
  have hGenTop : gen (Sum.elim (extendedParameters X S x') (extendedGenerators X S x')) = ⊤ := by
    refine eq_top_of_mem_generators_and_images hX.top htop _ ?_ ?_
    · rintro (k | l)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inl k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inl l), rfl⟩
    · rintro (j | t)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inr j), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inr t), rfl⟩
  have hEvalAtPoint : ∀ p : S.T, combinedPoint2 X S x' p ∈ z'.A ∧ z'.val (combinedPoint2 X S x' p) = t₀ p := by
    rintro ⟨i | t, hi⟩
    · exact hLocAux _ (X.mem.2.2 i)
    · exact hx' (.inr t)
  have hmem : (∀ k, extendedParameters X S x' k ∈ z'.A) ∧ (∀ l, extendedGenerators X S x' l ∈ z'.A) ∧
      ∀ i, (combinedPoint2 X S x' ∘ eT.symm) i ∈ z'.A := by
    refine ⟨?_, ?_, fun i => (hEvalAtPoint _).1⟩
    · rintro (k | j)
      · exact (hLocAux _ (X.mem.1 k)).1
      · exact (hx' (.inl j)).1
    · rintro (l | t)
      · exact (hLocAux _ (X.mem.2.1 l)).1
      · exact (hx' (.inr t)).1
  set X' := chart2 X S x' hGenTop hb' D hDSpec hDProp z' hloc hmem
  have hfix := lifted_selected_coordinate_eq X S x' a heq
  let indexMap : Fin X.m ⊕ Fin X.s → Fin X'.m ⊕ Fin X'.s :=
    Sum.map (fun k => equivFin2 ⟨a k, (ha k).1⟩) fun i => eT ⟨.inl i, hT i⟩
  have hIndexInj : Function.Injective indexMap := by
    exact Sum.map_injective.2 ⟨fun k k' h => a.injective (congrArg Subtype.val (equivFin2.injective h)),
      fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
  have hIndexY : ∀ t, X'.y (indexMap t) = algebraMap X.K K' (X.y t) := by
    rintro (k | i)
    · show x' (.inl (equivFin2.symm (equivFin2 ⟨a k, (ha k).1⟩) : S.γ)) = _
      rw [Equiv.symm_apply_apply]
      exact hfix k
    · show combinedPoint2 X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
      rw [Equiv.symm_apply_apply]
      rfl
  have hsize : ∀ g₀ x, AlgOfSize2 g₀ X.y x → AlgOfSize2 g₀ X'.y (algebraMap X.K K' x) :=
    fun g₀ x h => transfer g₀ g₀ _ _ X.K K' (algebraMap X.K K') indexMap X.y X'.y x hIndexInj hIndexY le_rfl h
  have hconst : ∀ x ∈ X.κ, algebraMap X.K K' x ∈ gen (extendedParameters X S x') := by
    intro x hx
    rw [hX.base] at hx
    have hle : gen X.c ≤ (gen (extendedParameters X S x')).comap (algebraMap X.K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨.inl k, rfl⟩
    exact hle hx
  let ε : GaussianRayAgreement.Extension3 X X' :=
    { j := algebraMap X.K K'
      e := ⟨fun i => eT ⟨.inl i, hT i⟩, fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
      coord := fun i => by
        show combinedPoint2 X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      const := hconst
      size := hsize
      val := hLocAux }
  refine ⟨X', ε, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Sum.inr, fun t => (hx' (.inr t)).2, fun u hu hj hw => deriv X.K K' (S.γ ⊕ τ) x' htop u hj ?_⟩
    rintro (j | t)
    · exact hu (x' (.inl j)) (IntermediateField.subset_adjoin ℚ (Set.range (extendedParameters X S x')) ⟨.inr j, rfl⟩)
    · exact hw t
  · have hy : X'.y = combinedLiftedCoordinates X S x' ∘ Sum.map equivFin2.symm eT.symm := by
      funext t
      rcases t with k | i <;> rfl
    have hAlgTransfer : ∀ x, AlgOfSize2 g X.y x → AlgOfSize2 e X'.y (algebraMap X.K K' x) := fun x h =>
      transfer g e _ _ K' K' (RingHom.id K') id X'.y X'.y _ Function.injective_id (fun _ => rfl) (by omega)
        (hsize g x h)
    have hnew : ∀ l, AlgOfSize2 e X'.y (x' l) := fun l =>
      transfer e e _ _ K' K' (RingHom.id K') (Sum.map equivFin2 eT) (combinedLiftedCoordinates X S x') X'.y (x' l)
        (Sum.map_injective.2 ⟨equivFin2.injective, eT.injective⟩) (by rintro (j | p) <;> simp [hy]) le_rfl (imported_bound_spec l)
    refine ⟨?_, rfl, hGenTop, ?_, ?_, ?_, ?_⟩
    · rw [hy]
      exact (indep X g τ S a K' x' hX hT (fun k => (ha k).1) heq hind).comp _
        (Sum.map_injective.2 ⟨equivFin2.symm.injective, eT.symm.injective⟩)
    · have h1 := hX.card_le
      have h2 := hS.1
      have h3 : S.U.card ≤ card S.γ := Finset.card_le_univ _
      have h4 : S.T.card ≤ X.s + card τ := by simpa using Finset.card_le_univ S.T
      simp only [Fintype.card_sum, Fintype.card_fin] at h1
      show card (Fin S.U.card ⊕ Fin S.T.card) + card (X.γ ⊕ S.γ) + card (X.ι ⊕ τ) + S.T.card ≤ e
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (k | j)
      · exact hAlgTransfer _ (hX.size.1 k)
      · exact hnew (.inl j)
    · rintro (l | t)
      · exact hAlgTransfer _ (hX.size.2.1 l)
      · exact hnew (.inr t)
    · intro i
      refine (?_ : ∀ p : S.T, @AlgOfSize2 e _ K' _ X'.y (combinedPoint2 X S x' p)) (eT.symm i)
      rintro ⟨i₀ | t, hp⟩
      · exact hAlgTransfer _ (hX.size.2.2 i₀)
      · exact hnew (.inr t)
  · rintro (k | j)
    · exact .inl ⟨k, (hLocAux _ (X.mem.1 k)).2⟩
    · exact .inr ⟨j, (hx' (.inl j)).2⟩
  · intro h J hJ hω
    refine ⟨?_, fun i => ?_⟩
    · rintro (l | t)
      · show ht (z'.val (algebraMap X.K K' (X.w l))) ≤ _
        rw [(hLocAux _ (X.mem.2.1 l)).2]
        exact hJ.1 l
      · show ht (z'.val (x' (.inr t))) ≤ _
        rw [(hx' (.inr t)).2]
        exact hω t
    · show ht (z'.val (combinedPoint2 X S x' (eT.symm i))) ≤ _
      rw [(hEvalAtPoint _).2]
      generalize eT.symm i = p
      rcases p with ⟨i₀ | t, hp⟩
      · exact hJ.2 i₀
      · exact hω t
  · intro e' r hr
    have hy : z'.val ∘ X'.y = S.restrictedCoordinates c t₀ ∘ Sum.map equivFin2.symm eT.symm := by
      funext t
      rcases t with k | i
      · exact (hx' (.inl _)).2
      · exact (hEvalAtPoint _).2
    have hT' : z'.val ∘ X'.T = (fun p : S.T => t₀ p) ∘ eT.symm := funext fun i => (hEvalAtPoint _).2
    rcases hr with h | h
    · exact .inl (exceptional_of_comp_injective (Sum.map_injective.2 ⟨equivFin2.symm.injective, eT.symm.injective⟩)
        (by rw [← hy]; exact h))
    · exact .inr (bounded_relation_of_comp_equiv eT.symm (by rw [← hT']; exact h))

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
