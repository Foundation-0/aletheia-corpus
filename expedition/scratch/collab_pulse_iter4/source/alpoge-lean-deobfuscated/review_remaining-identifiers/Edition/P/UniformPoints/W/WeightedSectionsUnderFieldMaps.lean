/- Reading edition
Pushes weighted sections forward along a field embedding and pulls multiplicity
conditions back. Over an algebraic closure, generic multiplicity one
identifies the section space in each degree with the span of the images.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.L.LowerComparisonBaseChange
import P.AdditionalResults.P.PureTranscendentalGeneralTypeDescent
import P.UniformPoints.U.UniformizerTransferOfConductorBounds
set_option autoImplicit false

namespace UniformPoints2.UniformizerTransfer.C
open Set Submodule IntermediateField UniformBounds2 UniformPoints2.C DerivationHeights.Frame2.J

variable {k F L K σ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K] {μ : ValuationSubring K → ℕ}
omit [Algebra F L] in
theorem pp (φ : K →+* L) (ψ : L →+* F) : pull (pull μ φ) ψ = pull μ (ψ.comp φ) := funext fun O => by
  by_cases h : ∀ a, ψ a ∈ O
  · exact (if_pos h).trans (if_pos fun a => h (φ a)).symm
  · exact if_neg h
section
variable (φ : K →+* L) (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c')
include hc
theorem comap_over_of_not_contained {O : ValuationSubring L} (hDVROver : IsDiscreteValuationRingOver F O) (n : ¬ ∀ a, φ a ∈ O) : IsDiscreteValuationRingOver k (O.comap φ) :=
  have := hDVROver.1
  ⟨(LowerComparisonBaseChange.map_mem_or_isDVR_comap φ O).resolve_left n, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ hDVROver.2 c'⟩
theorem bounds_pull (h : GenericMultiplicityOne k μ) : GenericMultiplicityOne F (pull μ φ) := h.elim fun T h => ⟨T.map ⟨φ, φ.injective⟩, fun O hRightO2 q => by
  by_cases t : ∀ a, φ a ∈ O
  · exact if_pos t
  · exact (if_neg t).trans (h _ (comap_over_of_not_contained φ hc hRightO2 t) fun a m => q _ (Finset.mem_map_of_mem _ m))⟩
end

variable [CharZero k] [CharZero F] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} {m : ℕ}
  (left_supplement_of_base : UniformBounds2.DualDerivationsAndJacobianChange) (coordinate_bound_of_frame : UniformBounds2.jacobianBoundOrAdaptedBasis) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties)
include left_supplement_of_base coordinate_bound_of_frame dvr_of_transcendence_center in
theorem map_mem_weightedSections (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (weighted_section_properties : WeightedSectionProperties) {z' : σ → L} (f : TranscendenceBasisWithDualDerivations z D) (f' : TranscendenceBasisWithDualDerivations z' D') (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (cm : ∀ a x, D' a (φ x) = φ (D a x)) {g : K} (h : g ∈ weightedSections D μ m) :
    φ g ∈ weightedSections D' (pull μ φ) m := subset_span fun O hRightO2 π un => by
  by_cases t : ∀ a, φ a ∈ O
  · exact triv f φ (LowerComparisonBaseChange.jacobianDet_map3 φ cm) t un.2.1 g _
  · rw [show pull μ φ O = μ (O.comap φ) from if_neg t]
    exact up left_supplement_of_base coordinate_bound_of_frame dvr_of_transcendence_center hLocalJacobian f f' φ (LowerComparisonBaseChange.jacobianDet_map3 φ cm) hRightO2 un (comap_over_of_not_contained φ hc hRightO2 t) le_rfl (ceil_div_le_self2 _ _)
      ((((weighted_section_properties k K f.fg σ z D f).1 μ m).1 g).1 h _ (comap_over_of_not_contained φ hc hRightO2 t))

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L} (congr3 : LowerComparisonBaseChange.ChartCompatibility2) (toTensor2 : UniformBounds2.BaseChangeProperties2) (ge : FinitenessOverClosure k K)
  (fr : GridBoundary F j) (f : TranscendenceBasisWithDualDerivations z D) (f' : TranscendenceBasisWithDualDerivations (j ∘ z) D')
include congr3 toTensor2 ge fr f f'
omit [CharZero F] in
theorem mem_span_image_of_stable [IsAlgClosed F] {V : Submodule F L} (hFinitelyGenerated : V.FG) (hV : ∀ α : L →+* L, (∀ a, α (j a) = j a) →
    (∀ c, ∃ c', α (algebraMap F L c) = algebraMap F L c') → (∀ b x, D' b (α x) = α (D' b x)) → ∀ w ∈ V, α w ∈ V) {g : L} (h : g ∈ V) :
    g ∈ span F (j '' {a | j a ∈ V}) := by
  have cF := charZero_of_algebra k F
  obtain ⟨-, -, ex⟩ := toTensor2.1 k F L K j f.fg ge fr
  have cm := (congr3 k F L K j σ z f.tb).2 D D' f f'
  choose α a1 a2 using fun s : F ≃ₐ[k] F => ex F L j s fr
  have ind : ∀ p : L → Prop, (∀ a, p (j a)) → (∀ c, p (algebraMap F L c)) → (∀ x y, p x → p y → p (x + y) ∧ p (x * y) ∧ p x⁻¹) → ∀ x, p x := fun p a b c x =>
    adjoin_induction F (s := range j) (p := fun x _ => p x) (fun _ ⟨y, e⟩ => e ▸ a y) b (fun x y _ _ q r => (c x y q r).1) (fun x _ q => (c x x q q).2.2) (fun x y _ _ q r => (c x y q r).2.1)
      (fr.1.ge (IntermediateField.mem_top (x := x)))
  have st : ∀ s, ∀ w ∈ V, α s w ∈ V := fun s => hV (α s : L →+* L) (a1 s) (fun c => ⟨_, a2 s c⟩) fun b =>
    ind (fun x => D' b (α s x) = α s (D' b x)) (fun a => by rw [cm, a1, a1, cm]) (fun c => by simp [a2]) fun x y p q => by
      simp [p, q, Derivation.leibniz_inv]
  have hAlphaInv : ∀ s x, α s (α s.symm x) = x := fun s => ind _ (fun a => by rw [a1, a1]) (fun c => by simp [a2]) fun x y p q => by simp [p, q]
  have hAdjoinStable : ∀ s, ∀ x ∈ Algebra.adjoin F (range j), α s x ∈ Algebra.adjoin F (range j) := fun s x q => by
    induction q using Algebra.adjoin_induction with
    | mem _ q => exact q.elim fun a e => Algebra.subset_adjoin ⟨a, by rw [← e, a1]⟩
    | algebraMap c => rw [a2]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have hSpanStable : ∀ U : Submodule F L, (∀ s, ∀ u ∈ U, α s u ∈ U) → ∀ u ∈ U, u ∈ Algebra.adjoin F (range j) → u ∈ span F (j '' {a | j a ∈ U}) := fun U H u p q =>
    LowerComparisonBaseChange.mem_span_image_of_galois_stable j U (fun c n => (LowerComparisonBaseChange.isAut_unipotent_real c n).elim fun s e => ⟨s, α s, e, fun c a => by
      show α s (c • j a) = s c • j a
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, a1, a2]
      rfl, H s⟩) p (by
      rw [← image_univ] at q ⊢
      exact LowerComparisonBaseChange.mem_span_of_mem_adjoin_submonoid j ⊤ q)
  have den : ∀ S : Finset L, ∃ r ∈ Algebra.adjoin F (range j), r ≠ 0 ∧ ∀ x ∈ S, r * x ∈ Algebra.adjoin F (range j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert x S _ ih =>
      obtain ⟨r, p, n, q⟩ := ih
      obtain ⟨a, pa, b, pb, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (IntermediateField.mem_top (x := x)))
      by_cases z : b = 0
      · exact ⟨r, p, n, (Finset.forall_mem_insert _ _ _).2 ⟨by simp [z], q⟩⟩
      · exact ⟨r * b, mul_mem p pb, mul_ne_zero n z, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [mul_assoc, mul_div_cancel₀ _ z]; exact mul_mem p pa,
          fun y w => mul_right_comm r y b ▸ mul_mem (q y w) pb⟩⟩
  obtain ⟨S, e⟩ := hFinitelyGenerated
  obtain ⟨r, p, n, q⟩ := den S
  have := hSpanStable ((Algebra.adjoin F (range j)).toSubmodule / V) (fun s u t => mem_div_iff_forall_mul_mem.2 fun w v => by
    rw [← hAlphaInv s w, ← map_mul]
    exact hAdjoinStable s _ (mem_div_iff_forall_mul_mem.1 t _ (st _ w v))) r (mem_div_iff_forall_mul_mem.2 fun w v =>
      (span_le (p := (Algebra.adjoin F (range j)).toSubmodule.comap (LinearMap.mulLeft F r))).2 q (e.ge v)) p
  obtain ⟨x, hx⟩ := not_forall.1 fun t => n ((span_eq_bot.2 t).le this)
  obtain ⟨⟨a, t, rfl⟩, z⟩ := Classical.not_imp.1 hx
  refine hSpanStable _ st g h ?_
  rw [← inv_mul_cancel_left₀ z g, ← map_inv₀]
  exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mem_div_iff_forall_mul_mem.1 t g h)

include left_supplement_of_base coordinate_bound_of_frame dvr_of_transcendence_center
theorem dropUnit (eta : UniformBounds2.derivationPreservationEtaleAdjoin) (derivInput : UniformBounds2.LocalSeparationAndMonogenicity) (m0 : 0 < m) {μ' : ValuationSubring L → ℕ}
    (hμ : ∀ O, (¬ ∀ a, j a ∈ O) → μ' O = μ (O.comap (j : K →+* L))) {a : K} (h : AdaptedHeightBound D' μ' m (fun _ => 1) (j a)) :
    AdaptedHeightBound D μ m (fun _ => 1) a := fun hArg hRightO2 π pu => by
  obtain ⟨-, li, -⟩ := toTensor2.1 k F L K j f.fg ge fr
  rcases coordinate_bound_of_frame k K f.fg σ z D f hArg hRightO2 with t | ⟨u, i, hRegularAt2, un⟩
  · exact all t m0 _
  have tb := (congr3 k F L K j σ u hRegularAt2.1).1 fr
  obtain ⟨O, hOSpec, hAdaptedBasis, o⟩ := LowerComparisonBaseChange.lift li hRightO2.2 hRegularAt2 un tb
  obtain rfl : O.comap (j : K →+* L) = hArg := ValuationSubring.ext _ _ fun b => ⟨o b, hOSpec b⟩
  obtain ⟨hOValuation, -, ⟨ϖ, hUniformizer⟩, -⟩ := dvr_of_transcendence_center F L f'.fg σ O _ i hAdaptedBasis
  have h1 := swap (j : K →+* L) hUniformizer pu (h O hOValuation ϖ hUniformizer)
  rw [hμ O (map_uniformizer_lt_one_not_over _ pu).2] at h1
  generalize a * π ^ (m - m ⌈/⌉ μ (O.comap (j : K →+* L))) = a at h1 ⊢
  obtain ⟨y, hyMem, hy⟩ := h1
  obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := left_supplement_of_base F L f'.fg σ _ tb
  obtain ⟨θ, χ, top, hTop⟩ := (derivInput k K f.fg σ (O.comap (j : K →+* L)) u i hRegularAt2).2 un
  have mm : ∀ x ∈ adjoin k (range u), j x ∈ adjoin F (range (j ∘ u)) := fun x q =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ u))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) q
  obtain ⟨all, χ', et'⟩ := LowerComparisonBaseChange.etaleChart_map hOSpec fr.1 _ _ mm top hTop
  have l1 := LowerComparisonBaseChange.valuation_jacobianDet_le_one eta hAdaptedBasis f₂ all et' hyMem
  have e : map_log_jacobian_det D' (j ∘ u) = j (map_log_jacobian_det D u) := LowerComparisonBaseChange.jacobianDet_map3 (j : K →+* L) ((congr3 k F L K j σ z f.tb).2 D D' f f') u
  have n := pow_ne_zero m ((left_supplement_of_base k K f.fg σ u hRegularAt2.1).2 z D f).1
  rw [(ch _ D' f').2 D₂ f₂ y, e, map_mul, one_mul] at hy
  refine ⟨u, (dvr_of_transcendence_center k K f.fg σ (O.comap (j : K →+* L)) u i hRegularAt2).2.1, ?_⟩
  rw [one_mul, ← map_pow]
  refine ((O.comap (j : K →+* L)).valuation_le_iff _ _).2 ⟨⟨a / map_log_jacobian_det D u ^ m, o _ ((O.valuation_le_one_iff _).1 ?_)⟩, div_mul_cancel₀ _ n⟩
  rw [map_div₀, map_div₀, map_pow, map_pow]
  exact div_le_one_of_le₀ (hy.trans (pow_le_pow_left' (mul_le_of_le_one_right' l1) m)) zero_le

theorem reduction_main (eta : UniformBounds2.derivationPreservationEtaleAdjoin) (derivInput : UniformBounds2.LocalSeparationAndMonogenicity) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (weighted_section_properties : WeightedSectionProperties) (m0 : 0 < m) (hf : GenericMultiplicityOne k μ) {g : L}
    (h : g ∈ weightedSections D' (pull μ (j : K →+* L)) m) : g ∈ span F (j '' weightedSections D μ m) := by
  have hCharZeroAlgClosure := charZero_of_algebra F (AlgebraicClosure F)
  obtain ⟨L', _, _, _, _, j', fr'⟩ := toTensor2.2 F L f'.fg (AlgebraicClosure F)
  let _ : Algebra k L' := ((algebraMap F L').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure F) L' := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' (algebraMap k F c)
  have gen : ∀ T : Set L, adjoin F T = ⊤ → adjoin (AlgebraicClosure F) (j' '' T) = ⊤ := fun T e => top_le_iff.1 (fr'.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun x =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin (AlgebraicClosure F) (j' '' T)).restrictScalars F).comap j')).2 fun y q => subset_adjoin _ _ ⟨y, q, rfl⟩)) trivial)))
  have hFrame : GridBoundary (AlgebraicClosure F) ((j'.restrictScalars k).comp j) := ⟨(congrArg _ (range_comp j' j)).trans (gen _ fr.1), fr'.2.trans fr.2⟩
  obtain ⟨T, hT⟩ := f'.fg
  obtain ⟨D'', f'', -⟩ := (left_supplement_of_base _ L' ((congrArg IntermediateField.FG (gen _ hT)).mp (fg_adjoin_of_finite (T.finite_toSet.image j'))) σ _ ((congr3 F _ L' L j' σ _ f'.tb).1 fr')).1
  have u := map_mem_weightedSections left_supplement_of_base coordinate_bound_of_frame dvr_of_transcendence_center hLocalJacobian weighted_section_properties f' f'' (j' : L →+* L') (fun c => ⟨_, (j'.commutes c).trans
    (IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' c)⟩) ((congr3 F _ L' L j' σ _ f'.tb).2 D' D'' f' f'') h
  rw [pp] at u
  have r := (weighted_section_properties _ L' f''.fg σ _ D'' f'').1 (pull μ ((j' : L →+* L').comp (j : K →+* L))) m
  refine LowerComparisonBaseChange.mem_of_map_mem_span (toTensor2.1 F _ L' L j' f'.fg (toTensor2.1 k F L K j f.fg ge fr).1 fr').2.1 (span_mono ?_ (mem_span_image_of_stable congr3 toTensor2 ge hFrame f f''
    (r.2.1 (bounds_pull _ (fun c => ⟨_, (((j'.restrictScalars k).comp j).commutes c).trans
      (IsScalarTower.algebraMap_apply k (AlgebraicClosure F) L' c)⟩) hf)) (fun α a b c w p => ?_) u))
  · rintro _ ⟨a, q, rfl⟩
    exact ⟨j a, subset_span ⟨a, subset_span (dropUnit left_supplement_of_base coordinate_bound_of_frame dvr_of_transcendence_center congr3 toTensor2 ge hFrame f f'' eta derivInput m0 (fun O n => if_neg n) ((r.1 _).1 q)), rfl⟩, rfl⟩
  · have := map_mem_weightedSections left_supplement_of_base coordinate_bound_of_frame dvr_of_transcendence_center hLocalJacobian weighted_section_properties f'' f'' α b c p
    rwa [pp, show α.comp ((j' : L →+* L').comp (j : K →+* L)) = (j' : L →+* L').comp (j : K →+* L) from RingHom.ext a] at this
end UniformPoints2.UniformizerTransfer.C

open UniformBounds2 UniformPoints2.C in
theorem UniformPoints2.UniformizerTransfer.C.weightedSectionTransfer_of_frame_properties (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (eta : UniformBounds2.derivationPreservationEtaleAdjoin)
    (derivInput : UniformBounds2.LocalSeparationAndMonogenicity) (hBaseChange : UniformBounds2.BaseChangeProperties2) : UniformPoints2.C.WeightedSectionTransfer := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' f f'
  have congr3 : LowerComparisonBaseChange.ChartCompatibility2 := fun k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t =>
    ⟨fun r => ValuationDescent2.vertexProduct r.1 r.2 t, fun _ _ d d' => ValuationDescent2.composeLeft j t d.dual d'.dual⟩
  have cF := charZero_of_algebra k F
  have hc : ∀ c, ∃ c', (j : K →+* L) (algebraMap k K c) = algebraMap F L c' := fun c =>
    ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)⟩
  have cm := (congr3 k F L K j σ z f.tb).2 D D' f f'
  have r := (weighted_section_properties k K f.fg σ z D f).1
  have r' := (weighted_section_properties F L f'.fg σ _ D' f').1
  refine ⟨fun μ m hf => le_antisymm (fun g h => ?_) (Submodule.span_le.2 ?_), fun ι _ b μ' w hw p hb =>
    ⟨fun i => dropUnit hDualDerivations hJacobianOrBasis hAdaptedBasisProps congr3 hBaseChange ge fr f f' eta derivInput hw (fun _ _ => rfl) ((r' μ' w).2.2.1 p _ (hb i)),
      fun m g h => Submodule.subset_span fun O hRightO2 π un => ?_⟩⟩
  · rcases m.eq_zero_or_pos with rfl | m0
    · refine Submodule.span_mono (Set.image_mono fun a q => Submodule.subset_span fun O hRightO2 π _ => ?_)
        ((hDerivationBaseChange k F L K j ge fr σ z D D' 0 f f').le (mem_weightedDerivationSpace_iff.2 fun O hRightO2 => (isDiscreteValuationRing_iff_uniformizer hRightO2.1).elim fun π u => ?_))
      · rw [Nat.zero_sub, pow_zero, mul_one]
        exact mem_weightedDerivationSpace_iff.1 q O hRightO2
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using ((r' _ 0).1 g).1 h O hRightO2 π u.1
    · exact reduction_main hDualDerivations hJacobianOrBasis hAdaptedBasisProps congr3 hBaseChange ge fr f f' eta derivInput hLocalJacobian weighted_section_properties m0 hf h
  · rintro _ ⟨g, h, rfl⟩
    exact map_mem_weightedSections hDualDerivations hJacobianOrBasis hAdaptedBasisProps hLocalJacobian weighted_section_properties f f' (j : K →+* L) hc cm h
  have jacobianDet_map3 := LowerComparisonBaseChange.jacobianDet_map3 (j : K →+* L) cm
  by_cases t : ∀ a, (j : K →+* L) a ∈ O
  · exact triv f _ jacobianDet_map3 t un.2.1 g _
  have d := comap_over_of_not_contained _ hc hRightO2 t
  have q := ((r _ m).1 g).1 h _ d
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (n := hMeasB D w b (O.comap (j : K →+* L))) (Nat.one_le_iff_ne_zero.1 (le_max_left _ _))
  rw [hs] at q
  rcases s.eq_zero_or_pos with rfl | s0
  · exact up hDualDerivations hJacobianOrBasis hAdaptedBasisProps hLocalJacobian f f' _ jacobianDet_map3 hRightO2 un d ((ceil_div_le_self2 _ _).trans_eq (ceilDiv_one m).symm) (ceil_div_le_self2 _ _) q
  have n := Nat.notMem_of_lt_sInf ((lt_max_iff.1 (s.lt_succ_self.trans_eq hs.symm)).resolve_left (not_lt.2 s0))
  obtain ⟨i, n⟩ := not_forall.1 (not_and.1 n s0)
  obtain ⟨ϖ, n⟩ := not_forall.1 n
  exact transfer_uniformizer_bound_of_failure hDualDerivations hJacobianOrBasis hAdaptedBasisProps hLocalJacobian f f' _ jacobianDet_map3 hRightO2 un d s0 (p O) hw q (Classical.not_imp.1 n).1 (Classical.not_imp.1 n).2
    (((r' μ' w).1 _).1 (hb i) O hRightO2 π un)
