/- Reading edition
Packages definability of all components of wide-scale curve data, shows it is stable under
pullback, and combines component definability to prove the core and main predicates are
uniformly definable.
-/

import P.Vojta.W.WideScaleCoordinateLayout
import P.SurfaceInequalities.F.FrameAndSpecializationLemmas

noncomputable section

namespace ArithmeticCore.Vojta.WideScaleLowerBound

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers
open scoped Classical

structure DefinableDatum (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (S : Γ.P → AuxiliaryParameters2) (D : ∀ π x, AuxiliaryFrameData ℂ (C π x).K (S π)) :
    Prop where
  shape : ShiftChainCondition S
  hAgree15 : BasePointFreePencilTrick Γ C (fun π x => (D π x).X) (fun π => (S π).s) fun π x => (D π x).b
  u : IsDefinableFamily Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => (D π x).u j.1 j.2
  q : IsDefinableFamily Γ (fun π => Fin (S π).g) fun π x => (D π x).q
  G : uniformlyDefinableFunctions Γ C (fun π => Fin (S π).g × PointedCurveExistence (S π).g (S π).n₀ (S π).n₁) fun π x j => (D π x).G j.1 j.2.1 j.2.2
  f : uniformlyDefinableFunctions Γ C (fun π => Fin (dim (S π).g (S π).m)) fun π x => (D π x).f
  f₁ : uniformlyDefinableFunctions Γ C (fun π => Fin (S π).g) fun π x => (D π x).f₁
  Q : uniformlyDefinablePlaces Γ C (fun π => Fin (S π).M) fun π x => (D π x).Q
  Q' : uniformlyDefinablePlaces Γ C (fun π => Fin (S π).M') fun π x => (D π x).Q'
  Q₁ : uniformlyDefinablePlaces Γ C (fun π => Fin (S π).M₁) fun π x => (D π x).Q₁

variable {Γ Γ' : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField} {S : Γ.P → AuxiliaryParameters2} {D : ∀ π x, AuxiliaryFrameData ℂ (C π x).K (S π)}

theorem bounded_model_pullback {X s b} (h : BasePointFreePencilTrick Γ C X s b) (ρ : Hom Γ' Γ) : BasePointFreePencilTrick Γ' (ρ.pullback5 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.components2, h.parameterCoords.pull ρ⟩

theorem DefinableDatum.pull (h : DefinableDatum Γ C S D) (ρ : Hom Γ' Γ) :
    DefinableDatum Γ' (ρ.pullback5 C) (fun π => S (ρ.par π)) fun π x => D (ρ.par π) (ρ.pt x) :=
  ⟨h.shape.comp ρ.components2, bounded_model_pullback h.hAgree15 ρ, h.u.pull ρ, h.q.pull ρ, h.G.pull ρ, h.f.pull ρ, h.f₁.pull ρ, h.Q.pull ρ,
    h.Q'.pull ρ, h.Q₁.pull ρ⟩

theorem DefinableDatum.definable_weight_place_candidates (gadgetVars : EffectiveFormInputs) (h : DefinableDatum Γ C S D) (w : Γ.P → ℕ) (hw : ∀ π, w π ∈ auxiliaryWeights (S π).n₀ (S π).n₁) :
    IsDefinableFamily Γ (fun π => WeightPlaceIndex (S π) (w π)) fun π x t => evaluationMatrix3 (D π x).Q ((D π x).G t.1 (w π)) t.2.1 t.2.2 :=
  .intro fun _ ρ j => (gadgetVars.pl.val (h.hAgree15.cur.pull ρ) (h.Q.pullback4 ρ fun π => (j π).2.2)
    (h.G.pullback4 ρ fun π => ((j π).1, ⟨⟨w _, hw _⟩, (j π).2.1⟩)) :)

theorem definable_extensionCandidates (gadgetVars : EffectiveFormInputs) (h : UniformlyFilteredDefinable Γ C) {r M : Γ.P → ℕ} {Q f} (hQ : uniformlyDefinablePlaces Γ C (fun π => Fin (M π)) Q)
    (hf : uniformlyDefinableFunctions Γ C (fun π => Fin (r π)) f) :
    IsDefinableFamily Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => evaluationMatrix3 (Q π x) (f π x) t.1 t.2 :=
  .intro fun _ ρ j => (gadgetVars.pl.val (h.pull ρ) (hQ.pullback4 ρ fun π => (j π).2) (hf.pullback4 ρ fun π => (j π).1) :)

theorem definable_submatrix_eq_one (gadgetVars : EffectiveFormInputs) {r M : Γ.P → ℕ} (hr : ShiftChainCondition r) {V : ∀ π, Γ.X π → Matrix (Fin (r π)) (Fin (M π)) ℂ}
    (h : IsDefinableFamily Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => V π x t.1 t.2) (σ : ∀ π, Fin (r π) → Fin (M π)) :
    UniformlyDefinable Γ fun π x => (V π x).submatrix id (σ π) = 1 := by
  refine (gadgetVars.defs.forallIndex (R := fun π x (j : Fin (r π) × Fin (r π)) => V π x j.1 (σ π j.2) = if j.1 = j.2 then 1 else 0)
    ((IsAdmissible8.fin hr).abelianProd (.fin hr)) fun _ ρ j => gadgetVars.liftData5.eq (h.pullback4 ρ fun π => ((j π).1, σ _ (j π).2))
      (gadgetVars.liftData5.ite (gadgetVars.defs.pure fun π => (j π).1 = (j π).2) gadgetVars.liftData5.one gadgetVars.liftData5.zero)).congr fun π x => ?_
  simp only [← Matrix.ext_iff, Matrix.submatrix_apply, id, Matrix.one_apply, Prod.forall]

theorem DefinableDatum.tower_submodules_of_datum (gadgetVars : EffectiveFormInputs) (wl : CurveDefinabilityRules) (h : DefinableDatum Γ C S D) : UniformlyDefinable Γ fun π x => (D π x).IsWellFormed := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, L, L', L₁⟩ := scaled_level_estimates_of_shift_chain h.shape
  have hE := h.definable_weight_place_candidates gadgetVars (fun π => 2 * (S π).n₀ + (S π).n₁ + 1) fun π => (mem_three_point_weights _ _).2.2.2.2
  have hDimAnalytic : ShiftChainCondition fun π => dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1) := shift_chain_condition_dim g (by fun_prop)
  have c1 : UniformlyDefinable Γ fun π x => ∀ ν, (D π x).q ν ≠ 0 :=
    gadgetVars.defs.forallIndex (.fin g) fun _ ρ j => gadgetVars.liftData5.ne (h.q.pullback4 ρ j) gadgetVars.liftData5.zero
  have c2 : UniformlyDefinable Γ fun π x => ∀ ν, (((D π x).branchCoordinates ν).E.submatrix id (S π).σ).det ≠ 0 :=
    gadgetVars.defs.forallIndex (.fin g) fun _ ρ j => gadgetVars.liftData5.ne (gadgetVars.liftData5.det (hDimAnalytic.comp ρ.components2) (.intro fun _ ρ' i =>
      ((hE.pull ρ).pullback4 ρ' fun π => (j _, (i π).1, (S _).σ (i π).2) :))) gadgetVars.liftData5.zero
  have hCellProp : UniformlyDefinable Γ fun π x => ∀ t : Fin (S π).g × auxiliaryWeights (S π).n₀ (S π).n₁,
      IsSectionBasis (D π x).X t.2 ((D π x).G t.1 t.2) :=
    gadgetVars.defs.forallIndex ((IsAdmissible8.fin g).abelianProd (few_optimal_weights2 _ _)) fun _ ρ j =>
      have hw := shift_chain_condition_of_mem_weights (n₀.comp ρ.components2) (n₁.comp ρ.components2) fun π => (j π).2.2
      wl.basis (bounded_model_pullback h.hAgree15 ρ) hw (shift_chain_condition_dim (g.comp ρ.components2) hw) (.intro fun _ ρ' i =>
        ((h.G.pull ρ).pullback4 ρ' fun π => ((j _).1, ⟨(j _).2, i π⟩) :))
  have d := gadgetVars.defs
  refine (d.and (d.pure fun π => 2 ≤ (S π).g ∧ 2 ≤ (S π).n₀ ∧ 2 ≤ (S π).n₁ ∧ 2 ≤ (S π).m) <|
    d.and (gadgetVars.pl.genus2 h.hAgree15.cur g) <| d.and (wl.branch h.hAgree15) <|
    d.and (d.and (wl.progressionPlaces h.hAgree15 L M h.Q) <| d.and (wl.progressionPlaces h.hAgree15 L' M' h.Q') (wl.progressionPlaces h.hAgree15 L₁ M₁ h.Q₁)) <|
    d.and (d.and (wl.vanishing_weights (w := fun π => 2 * (S π).n₀ + (S π).n₁ + 1) h.hAgree15 L) <|
      d.and (wl.vanishing_weights (w := fun π => (S π).m) h.hAgree15 L') (wl.vanishing_weights (w := fun _ => 1) h.hAgree15 L₁)) <|
    d.and (d.and c1 <| d.and c2 hCellProp) <|
    d.and (d.and (wl.basis h.hAgree15 m (shift_chain_condition_dim g m) h.f) (wl.basis h.hAgree15 (.const 1) g h.f₁)) <|
    d.and (definable_submatrix_eq_one gadgetVars (shift_chain_condition_dim g m) (definable_extensionCandidates gadgetVars h.hAgree15.cur h.Q' h.f) fun π => (S π).σ')
      (definable_submatrix_eq_one gadgetVars g (definable_extensionCandidates gadgetVars h.hAgree15.cur h.Q₁ h.f₁) fun π => (S π).σ₁)).congr fun π x => ?_
  exact ⟨fun o => ⟨o.low, o.genus2, o.branch, o.progressionPlaces, o.vanishing_weights, ⟨fun ν => (o.cell ν).1, fun ν => (o.cell ν).2.1,
    fun t => (o.cell t.1).2.2 _ t.2.2⟩, o.basis, o.unit⟩, fun ⟨h1, h2, h3, h4, h5, hCellAux, h7, hUnitProp⟩ =>
    ⟨h1, h2, h3, h4, h5, fun ν => ⟨hCellAux.1 ν, hCellAux.2.1 ν, fun w hw => hCellAux.2.2 (ν, ⟨w, hw⟩)⟩, h7, hUnitProp⟩⟩

theorem DefinableDatum.coordinates4 (gadgetVars : EffectiveFormInputs) (wl : CurveDefinabilityRules) (h : DefinableDatum Γ C S D) (ok : ∀ π x, (D π x).IsWellFormed) :
    IsDefinableFamily Γ (fun π => Sigma2 (S π)) fun π x => coordinates4 (D π x).toAuxiliaryCoordinates := by
  have w (π) := mem_three_point_weights (S π).n₀ (S π).n₁
  have hB : IsDefinableFamily Γ (fun π => WeightPlaceIndex (S π) (S π).n₀) fun π x t => ((D π x).branchCoordinates t.1).B' t.2.1 t.2.2 :=
    .intro fun _ ρ j => (gadgetVars.pl.val (h.hAgree15.cur.pull ρ) (h.Q.pullback4 ρ fun π => (j π).2.2) (gadgetVars.fn.exists_dualising_nodal_derivation2
      (X := fun π x => (D (ρ.par π) (ρ.pt x)).X) (h.hAgree15.cur.pull ρ) (h.hAgree15.x.pull ρ)
      (h.G.pullback4 ρ fun π => ((j π).1, ⟨⟨_, (w _).2.1⟩, (j π).2.1⟩))) :)
  have hp : IsDefinableFamily Γ (fun π => Fin (S π).g × Fin (S π).r × Fin (dim (S π).g 2)) fun π x t =>
      ((D π x).branchCoordinates t.1).p t.2.1 t.2.2 :=
    .intro fun _ ρ j => (wl.pair (u := fun π x => (D (ρ.par π) (ρ.pt x)).u (j π).2.1) (bounded_model_pullback h.hAgree15 ρ)
      (.intro fun _ ρ' i => ((h.u.pull ρ).pullback4 ρ' fun π => ((j _).2.1, i π) :))
      (h.G.pullback4 ρ fun π => ((j π).1, ⟨⟨_, (w _).1⟩, (j π).2.2⟩))
      fun π x => ⟨(ok _ _).branch, IsSectionBasis.mem_of_inputs (((ok _ _).cell _).2.2 2 (w _).1) _⟩ :)
  have hx {M : Γ.P → ℕ} {Q} (hQ : uniformlyDefinablePlaces Γ C (fun π => Fin (M π)) Q) :
      IsDefinableFamily Γ (fun π => Fin (M π)) fun π x j => (Q π x j).val (D π x).X.x :=
    .intro fun _ ρ j => (gadgetVars.pl.val (h.hAgree15.cur.pull ρ) (hQ.pullback4 ρ j) (h.hAgree15.x.pull ρ) :)
  have t := gadgetVars.liftData5
  exact (t.elim (t.elim h.q <| t.elim (h.definable_weight_place_candidates gadgetVars _ fun π => (w π).1) <| t.elim (h.definable_weight_place_candidates gadgetVars _ fun π => (w π).2.1) <|
    t.elim hB <| t.elim (h.definable_weight_place_candidates gadgetVars _ fun π => (w π).2.2.1) <| t.elim (h.definable_weight_place_candidates gadgetVars _ fun π => (w π).2.2.2.1) <|
    t.elim (h.definable_weight_place_candidates gadgetVars _ fun π => (w π).2.2.2.2) hp) <| t.elim h.hAgree15.parameterCoords <| t.elim h.u <| t.elim (hx h.Q) <|
    t.elim (hx h.Q') <| t.elim (hx h.Q₁) <| t.elim (definable_extensionCandidates gadgetVars h.hAgree15.cur h.Q' h.f)
      (definable_extensionCandidates gadgetVars h.hAgree15.cur h.Q₁ h.f₁) :)

theorem DefinableDatum.both (gadgetVars : EffectiveFormInputs) (wl : CurveDefinabilityRules) (h : DefinableDatum Γ C S D) {t} (ht : IsDefinableFamily Γ (fun π => Sigma2 (S π)) t) :
    UniformlyDefinable Γ fun π x => (D π x).IsWellFormed ∧ t π x = WideScaleLowerBound.coordinates4 (D π x).toAuxiliaryCoordinates :=
  gadgetVars.defs.implication (h.tower_submodules_of_datum gadgetVars wl) fun _ ρ ok => (gadgetVars.defs.forallIndex (fewOptimal_sigma (h.pull ρ).shape)
    (R := fun π x i => t (ρ.par π) (ρ.pt x) i = WideScaleLowerBound.coordinates4 (D (ρ.par π) (ρ.pt x)).toAuxiliaryCoordinates i) fun _ ρ' j =>
      gadgetVars.liftData5.eq ((ht.pull ρ).pullback4 ρ' j) (((h.pull ρ).coordinates4 gadgetVars wl ok).pullback4 ρ' j)).congr fun _ _ => funext_iff

variable {n : Γ.P → ℕ} {c : ∀ π, Γ.X π → IsEventuallyRegular (S π) (n π) → ℂ} {t : ∀ π, Γ.X π → Sigma2 (S π) → ℂ}
  {X : ∀ π x, Frame ℂ (C π x).K} {e : ∀ π x w, Fin (dim (S π).g w) → (C π x).K}

theorem definable_periodPoints (hc : IsDefinableFamily Γ (fun π => IsEventuallyRegular (S π) (n π)) c) :
    IsDefinableFamily Γ (fun π => Fin (S π).s) fun π x => parameterCoords (c π x) :=
  .intro fun _ ρ j => (hc.pullback4 ρ fun π => .inr (.inl (j π)) :)

theorem definable_residueTable (hc : IsDefinableFamily Γ (fun π => IsEventuallyRegular (S π) (n π)) c) :
    IsDefinableFamily Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => residueTable (c π x) j.1 j.2 :=
  .intro fun _ ρ j => (hc.pullback4 ρ fun π => .inr (.inr (.inl (j π))) :)

theorem definableDatum_of_chartData (gadgetVars : EffectiveFormInputs) (hC : UniformlyFilteredDefinable Γ C) (hS : ShiftChainCondition S) (hc : IsDefinableFamily Γ (fun π => IsEventuallyRegular (S π) (n π)) c)
    (hX : definableFunctionFamily Γ C fun π x => (X π x).x)
    (he : uniformlyDefinableFunctions Γ C (fun π => PointedCurveExistence (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) {f Q}
    (hf : uniformlyDefinableFunctions Γ C (fun π => Fin (dim (S π).g (S π).m) ⊕ Fin (S π).g) f)
    (hQ : uniformlyDefinablePlaces Γ C (fun π => Fin (S π).M ⊕ Fin (S π).M' ⊕ Fin (S π).M₁) Q) :
    DefinableDatum Γ C S fun π x => assembleDatum (c π x) (X π x) (e π x) (f π x) (Q π x) := by
  have p := scaled_level_estimates_of_shift_chain hS
  refine ⟨hS, ⟨hC, hX, p.s, definable_periodPoints hc⟩, definable_residueTable hc,
    .intro fun _ ρ j => (hc.pullback4 ρ fun π => .inr (.inr (.inr (.inl (j π)))) :), .intro fun _ ρ j => ?_,
    .intro fun _ ρ j => (hf.pullback4 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hf.pullback4 ρ fun π => .inr (j π) :),
    .intro fun _ ρ j => (hQ.pullback4 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hQ.pullback4 ρ fun π => .inr (.inl (j π)) :),
    .intro fun _ ρ j => (hQ.pullback4 ρ fun π => .inr (.inr (j π)) :)⟩
  have hw := shift_chain_condition_of_mem_weights (p.n₀.comp ρ.components2) (p.n₁.comp ρ.components2) fun π => (j π).2.1.2
  refine (gadgetVars.fn.sum (J := fun π => Fin (dim (S (ρ.par π)).g (j π).2.1)) (φ := fun π x i =>
    c (ρ.par π) (ρ.pt x) (.inr (.inr (.inr (.inr ⟨((j π).1, (j π).2.1), ((j π).2.2, i)⟩)))) •
      e (ρ.par π) (ρ.pt x) (j π).2.1 i) (hC.pull ρ) (.fin (shift_chain_condition_dim (p.g.comp ρ.components2) hw))
    (.intro fun _ ρ' i => (gadgetVars.fn.smul ((hC.pull ρ).pull ρ') ((hc.pull ρ).pullback4 ρ' fun π =>
      .inr (.inr (.inr (.inr ⟨((j _).1, (j _).2.1), ((j _).2.2, i π)⟩))))
      ((he.pull ρ).pullback4 ρ' fun π => ⟨(j _).2.1, i π⟩) :))).congr fun π x => ?_
  simp only [assembleDatum, weightMatrix, dite_eq_left (j π).2.1.2]

theorem definable_core (gadgetVars : EffectiveFormInputs) (wl : CurveDefinabilityRules) (hC : UniformlyFilteredDefinable Γ C) (hS : ShiftChainCondition S) (hc : IsDefinableFamily Γ (fun π => IsEventuallyRegular (S π) (n π)) c)
    (ht : IsDefinableFamily Γ (fun π => Sigma2 (S π)) t) (hX : definableFunctionFamily Γ C fun π x => (X π x).x)
    (he : uniformlyDefinableFunctions Γ C (fun π => PointedCurveExistence (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) :
    UniformlyDefinable Γ fun π x => Core (c π x) (X π x) (e π x) (t π x) := by
  obtain ⟨g, -, -, m, -, -, M, M', M₁, -, -, -⟩ := scaled_level_estimates_of_shift_chain hS
  obtain ⟨d, hdSpec, hd⟩ := hX.1
  refine gadgetVars.fn.ex (fun π => (S π).m * (2 * (S π).g + 2 * d π)) hC (by fun_prop) (fun π x f hf => ⟨f, ?_, hf⟩)
    fun _ ρ f hf => gadgetVars.pl.ex (hC.pull ρ) (((IsAdmissible8.fin M).sum2 ((IsAdmissible8.fin M').sum2 (.fin M₁))).comp ρ.components2)
      fun _ ρ' Q hQ => ?_
  · obtain ⟨Q, o, -⟩ := hf
    have h1 : functionDegree ℂ (X π x).x ≤ d π := hd π x
    have h2 := o.low.2.2.2
    have h3 (w) := (gadgetVars.form ℂ (C π x).K).form (X π x) w
    rw [o.genus2] at h3
    rintro (i | i)
    · exact (h3 _ _ (IsSectionBasis.mem_of_inputs o.basis.1 i)).trans (Nat.mul_le_mul_left _ (by omega))
    · exact (h3 _ _ (IsSectionBasis.mem_of_inputs o.basis.2 i)).trans (Nat.mul_le_mul (by omega) (by omega))
  · exact ((definableDatum_of_chartData (X := fun π x => X (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)))
      (e := fun π x => e (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x))) gadgetVars ((hC.pull ρ).pull ρ')
      ((hS.comp ρ.components2).comp ρ'.components2) ((hc.pull ρ).pull ρ') ((hX.pull ρ).pull ρ') ((he.pull ρ).pull ρ') (hf.pull ρ')
      hQ).both gadgetVars wl ((ht.pull ρ).pull ρ') :)

theorem definable_on (gadgetVars : EffectiveFormInputs) (wl : CurveDefinabilityRules) (hC : UniformlyFilteredDefinable Γ C) (hS : ShiftChainCondition S) (hn : ShiftChainCondition n)
    (hc : IsDefinableFamily Γ (fun π => IsEventuallyRegular (S π) (n π)) c) (ht : IsDefinableFamily Γ (fun π => Sigma2 (S π)) t) :
    UniformlyDefinable Γ fun π x => IsCompatible5 (c π x) (t π x) (C π x).z := by
  have p := scaled_level_estimates_of_shift_chain hS
  refine gadgetVars.defs.and (wl.model hC hn (.intro fun _ ρ j => (hc.pullback4 ρ fun π => .inl (j π) :)))
    ((wl.definable_exists_frame_family (R := fun π x X f => Core (c π x) X (weightCoordOrZero f) (t π x)) hC p.s (definable_periodPoints hc) p.g p.n₀ p.n₁ p.L
      fun _ ρ X e hX he _ => ?_).congr fun π x => by simp only [core_fillSegment])
  exact (definable_core (X := X) (e := e) gadgetVars wl (hC.pull ρ) (hS.comp ρ.components2) (hc.pull ρ) (ht.pull ρ) hX he).congr
    fun π x => by rw [core_fillSegment]

end ArithmeticCore.Vojta.WideScaleLowerBound
