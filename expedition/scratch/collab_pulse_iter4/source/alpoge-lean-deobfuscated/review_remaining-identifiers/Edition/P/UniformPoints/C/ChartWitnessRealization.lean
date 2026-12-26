/- Reading edition
Proves chart witnesses are monotone in the base algebraic predicate and realizes points
avoiding obstructions as general-type field extensions, assembling these into the final
chart realization statement.
-/

import P.UniformPoints.A.AdmissibleSetupCollisionAssembly
import P.UniformPoints.C.ComplexEmbeddingFieldTowers
import P.UniformPoints.I.IntegralRepresentativesOverFinsets
import P.UniformPoints.E.EmbeddingRepetitionPigeonhole

set_option autoImplicit false
namespace UniformPoints2.ReductionMonomialBounds
open MvPolynomial hiding funext
open IntermediateField Set UniformPoints2.CoordinateBoundAssembly
open Filter hiding map
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedAlgebraicRelation)
section
variable {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ] {n s r m C N : ℕ} {y : ι → ℂ} {y' : ι' → ℂ}
theorem square_site_mono (h : ∀ t, HasBoundedAlgebraicRelation n y t → HasBoundedAlgebraicRelation n y' t) {P : MvPolynomial σ ℂ} (c : IsThetaSystemPolynomial n y P) : IsThetaSystemPolynomial n y' P := c.imp fun _ q => ⟨fun w => h _ (q.1 w), q.2⟩
theorem chart_witness_mono (h : ∀ t, HasBoundedAlgebraicRelation n y t → HasBoundedAlgebraicRelation n y' t) {η : Fin s ⊕ Fin r → ℂ} {f : ℂ} (c : encodedChartWitness n y η m f) : encodedChartWitness n y' η m f := by
  obtain ⟨a, η', q, χ, A, B, i, v, h1, h2, h3, h4, h5, hCond, h7⟩ := c
  exact ⟨a, η', q, χ, A, B, i, v, fun l => h _ (h1 l), fun o => ⟨h _ (h2 o).1, (h2 o).2⟩, h3, square_site_mono h h4, square_site_mono h h5, square_site_mono h hCond, h7⟩
theorem bounded_annihilator_of_empty_left (grw : UniformPoints2.boundedPredicatesMonotone) {L : Type} [Field L] [CharZero L] (y₀ : Fin 0 → L) (z : ι → L) (t : L) : HasBoundedAlgebraicRelation n (Sum.elim y₀ z) t → HasBoundedAlgebraicRelation n z t :=
  ((grw L _ (Sum.elim y₀ z) t).1 _ z (Equiv.emptySum _ _).toEmbedding n n le_rfl (funext (Sum.forall.2 ⟨fun i => i.elim0, fun _ => rfl⟩))).2.2.1
variable {F L : Type} [Field F] [Field L] [Algebra F L] (φ : L →+* ℂ)
theorem eventually_bounded_rational_expression_map (wd : SmoothHypersurfaces2.Vojta.WordPolynomialBounds) (grw : UniformPoints2.boundedPredicatesMonotone) {x : σ → L} {t : L} (h : t ∈ adjoin F (range x)) : ∀ᶠ T : Finset F in atTop, ∀ᶠ n in atTop,
    ∀ (a : Fin n → F) (s : T ↪ Fin n), (∀ c, a (s c) = c) → HasBoundedRationalExpression n (Sum.elim (φ ∘ algebraMap F L ∘ a) (φ ∘ x)) (φ t) :=
  (UniformPoints2.IntegralFinsetRepresentation.rational_expression_subfield_membership h).mono fun T ⟨P, Q, p, q⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n w a s hs =>
    ((grw ℂ _ (φ ∘ UniformPoints2.IntegralFinsetRepresentation.appendConstants T x) (φ t)).1 _ _ (s.sumMap (.refl _)) n n le_rfl (funext (Sum.forall.2 ⟨fun c => congrArg (φ ∘ algebraMap F L) (hs c), fun _ => rfl⟩))).2.1
      ⟨φ (aeval (UniformPoints2.IntegralFinsetRepresentation.appendConstants T x) P), (_root_.map_ne_zero φ).2 p, ⟨P, w.1, (comp_aeval_apply _ φ.toIntAlgHom P).symm⟩, Q, w.2,
        (comp_aeval_apply _ φ.toIntAlgHom Q).symm.trans ((congrArg φ q).trans (map_mul φ _ _))⟩
theorem one2 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) (sum_product_of_injective_placement : UniformPoints2.AbsoluteValueDegreeRepresentation) (exists_finite_generators3 : UniformPoints2.boundedObjectsDescend) (chart_eventually_encoded_of_inputs : UniformPoints2.chartEventuallyEncoded) [CharZero F] [IsAlgClosed F] (y : ι → F) (e : ℕ → F)
    (hAnalyticInput11 : Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) F) (κ : Fin C → F) (ξ : Fin N → L) {η : Fin s ⊕ Fin r → ℂ} {f : Option (Fin r) → ℂ}
    (hy : AdmissibleData2 m (φ ∘ algebraMap F L ∘ κ) (φ ∘ ξ) η f) (no : ∀ᶠ n in atTop, ∀ z, z = Sum.elim (φ ∘ algebraMap F L ∘ y) (pre (φ ∘ algebraMap F L ∘ e) n) →
      ¬ ((∃ A ≠ 0, IsThetaSystemPolynomial n z A ∧ eval (fun l => f (some l) / f none) A = 0) ∨ ∃ o, encodedChartWitness n z η m (f o))) : ∃ x, φ ∘ x = η ∧ GT.GeneralType2 F (adjoin F (range x)) := by
  obtain ⟨hRelZero, m0, hChiNe, hη, hf⟩ := hy
  obtain ⟨W, χ, η, f, rfl, rfl, hScaledEta, hχ⟩ := exists_generated_field_lifting_expressions φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u =>
    ((((exists_finite_generators3 F L φ _ y).2 _).2 e hAnalyticInput11 A).and no).exists.elim fun n c =>
      c.2 _ rfl (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c.1, (eval_map_eq_zero_iff_aeval_eq_zero χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.GeneralType2 F W := bounded_frame_of_algebraic_generators hDualDerivations hundred_le_lam hScaledEta (fun o => is_algebraic_of_bounded_annihilator_map χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 hChiNe) ind m0 fun fg D hDeriv o => by_contra fun q => by
      obtain ⟨n, hn, c⟩ := ((chart_eventually_encoded_of_inputs F W χ _ y s r η m (f o) _ hScaledEta hAnalyticInput11 (sum_product_of_injective_placement F W fg _ _ D hDeriv inferInstance m m0 _ q)).and no).exists
      subst hχ
      exact c _ rfl (.inr ⟨o, hn⟩)
  refine ⟨W.val ∘ η, by rw [hχ]; rfl, ?_⟩
  rw [show adjoin F (range (W.val ∘ η)) = W by rw [range_comp, ← adjoin_map, hScaledEta, ← AlgHom.fieldRange_eq_map, fieldRange_val]]
  exact gt
end

theorem chart_realization_of_inputs (wd : SmoothHypersurfaces2.Vojta.WordPolynomialBounds) (tr : SmoothHypersurfaces2.Vojta.HeightTransfer2) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) (fg_field_bound_holds : UniformBounds2.RegularSubfieldCount) (hFrameStep3 : UniformBounds2.FiniteGeneralTypeEmbeddings) (grw : UniformPoints2.boundedPredicatesMonotone) (sum_product_of_injective_placement : UniformPoints2.AbsoluteValueDegreeRepresentation) (exists_finite_generators3 : UniformPoints2.boundedObjectsDescend)
    (chart_eventually_encoded_of_inputs : UniformPoints2.chartEventuallyEncoded) : UniformPoints2.obstructionEventuallyOccurs := by
  intro m C N s r e ξ η f
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e₀, κ, ξ, he, -, rfl, -, hAnalyticInput11, hTower⟩ := tow (Fin.elim0 : Fin 0 → ℂ) e ξ
  obtain ⟨e, rfl, hAnalyticInput11⟩ : ∃ e' : ℕ → F, φ ∘ algebraMap F L ∘ e' = e ∧ Algebra.IsAlgebraic (adjoin ℚ (range κ ∪ range e')) F := ⟨_, he, hAnalyticInput11⟩
  have fg : (⊤ : IntermediateField F L).FG := by
    rw [← hTower]
    exact fg_adjoin_of_finite (finite_range ξ)
  choose x hx gt using fun i => one2 φ hDualDerivations hundred_le_lam sum_product_of_injective_placement exists_finite_generators3 chart_eventually_encoded_of_inputs κ e hAnalyticInput11 (pairedSequence2 C e i) ξ (η := η i) (f := f i) (m := m) (by_contra fun q => no i ⟨i, le_rfl, .inl q⟩)
    ((eventually_ge_atTop i).mono fun n l z q c => no n ⟨i, l, .inr (by
      subst q
      exact c.imp (fun ⟨A, a, b, d⟩ => ⟨A, a, square_site_mono (bounded_annihilator_of_empty_left grw _ _) b, d⟩) fun ⟨o, b⟩ => .inl ⟨o, chart_witness_mono (bounded_annihilator_of_empty_left grw _ _) b⟩)⟩)
  obtain ⟨i, j, ne, eq, h⟩ := fin x (fg_field_bound_holds F L fg) gt fun W => hFrameStep3 F L W fg
  obtain ⟨T, hT⟩ := (eventually_all.2 fun o => (eventually_bounded_rational_expression_map φ wd grw (eq.ge (subset_adjoin F _ (mem_range_self o)))).and (eventually_bounded_rational_expression_map φ wd grw (eq.le (subset_adjoin F _ (mem_range_self o))))).exists
  have al : ∀ c : F, ∀ᶠ n in atTop, HasBoundedAlgebraicRelation n (pre (φ ∘ algebraMap F L ∘ e) n) (φ (algebraMap F L c)) := fun c =>
    (((grw F _ κ c).2 e).2 (hAnalyticInput11.isAlgebraic c)).mono fun n q => ((tr _ F ℂ (φ.comp (algebraMap F L)) 0 n 0 (pre e n)).1 c).2 (bounded_annihilator_of_empty_left grw _ _ _ q)
  have h' : ∀ᶠ n in atTop, η i = η j ∨ ∃ P, IsThetaSystemPolynomial n (pre (φ ∘ algebraMap F L ∘ e) n) P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0 := by
    rcases h with h | ⟨P, a, b⟩
    · exact .of_forall fun _ => .inl (by rw [← hx, ← hx, h])
    · have ev := fun i => eval_map_eq_zero_iff_aeval_eq_zero φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) (x i) (z := η i) (fun o => (congrFun (hx i) o).symm) P
      exact (((exists_finite_generators3 F L φ _ κ).2 _).2 e hAnalyticInput11 P).mono fun n c => .inr ⟨_, square_site_mono (bounded_annihilator_of_empty_left grw _ _) c, (ev i).2 a, mt (ev j).1 b⟩
  obtain ⟨n, ⟨⟨li, hjLe⟩, hCardLe, hn⟩, q, a0, hSumMem⟩ := ((((eventually_ge_atTop i).and (eventually_ge_atTop j)).and ((eventually_ge_atTop T.card).and h')).and
    ((eventually_all.2 fun o => (hT o).1.and (hT o).2).and ((al 0).and ((eventually_all_finset T).2 fun c _ => al c)))).exists
  obtain ⟨a, t, p, u⟩ := UniformPoints2.IntegralFinsetRepresentation.exists_zero_padded_enumeration T hCardLe
  refine no n ⟨i, li, .inr (.inr (.inr ⟨j, hjLe, ne, ⟨φ ∘ algebraMap F L ∘ a, fun l => ?_, fun o => ?_⟩, hn⟩))⟩
  · show HasBoundedAlgebraicRelation n _ (φ (algebraMap F L (a l)))
    exact (u l).elim (fun z => by rw [z]; exact a0) (hSumMem _)
  · rw [← hx i, ← hx j]
    exact ⟨(q o).1 a t p, (q o).2 a t p⟩
end UniformPoints2.ReductionMonomialBounds
