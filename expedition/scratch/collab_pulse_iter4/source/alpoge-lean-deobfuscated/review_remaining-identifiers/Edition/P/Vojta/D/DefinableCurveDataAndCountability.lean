/- Reading edition
Combines polynomial representations and curve conditions to establish definability,
countability of auxiliary data fibers and transfer of admissible data to the complex
numbers.
-/

import P.Vojta.D.DefinabilityOfWideScaleData
import P.SurfaceInequalities.F.FrameIndependenceAndGrowthParameters

noncomputable section

namespace ArithmeticCore.Vojta.WideScaleLowerBound

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers MvPolynomial
open scoped Classical

section
variable {P : Type} [HasSize P] {S : P → AuxiliaryParameters2} {n : P → ℕ}

theorem definable_on_curve (gadgetVars : EffectiveFormInputs) (wl : CurveDefinabilityRules) (hS : ShiftChainCondition S) (hn : ShiftChainCondition n) :
    IsUniformCurveRelation ((GaussianRayAgreement.base_proof P).adjoinCoordinates fun π => IsEventuallyRegular (S π) (n π) ⊕ Sigma2 (S π)) fun _ x C =>
      IsCompatible5 (x.2 ∘ .inl) (x.2 ∘ .inr) C.z := fun _ ρ _ hC =>
  have h := (gadgetVars.defs.var (Γ := .base_proof P) fun π => IsEventuallyRegular (S π) (n π) ⊕ Sigma2 (S π)).pull ρ
  definable_on gadgetVars wl hC (hS.comp ρ.components2) (hn.comp ρ.components2) (.intro fun _ ρ' j => (h.pullback4 ρ' fun π => .inl (j π) :))
    (.intro fun _ ρ' j => (h.pullback4 ρ' fun π => .inr (j π) :))

theorem definable_polynomial_data_relation (gadgetVars : EffectiveFormInputs) (wl : CurveDefinabilityRules) (hS : ShiftChainCondition S) (hn : ShiftChainCondition n) {n' a : P → ℕ} (hn' : ShiftChainCondition n') (ha : ShiftChainCondition a)
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (S π).s) ℤ) (hp : ∀ π j, polynomialSize3 (p π j) ≤ a π) :
    IsDefinableRelation (fun π => IsEventuallyRegular (S π) (n π) ⊕ Sigma2 (S π)) fun π => HasCompatiblePlaneModel (p π) := by
  have h := gadgetVars.defs.var (Γ := .base_proof P) fun π => IsEventuallyRegular (S π) (n π) ⊕ Sigma2 (S π)
  have hc : IsDefinableFamily ((GaussianRayAgreement.base_proof P).adjoinCoordinates fun π => IsEventuallyRegular (S π) (n π) ⊕ Sigma2 (S π)) (fun π => IsEventuallyRegular (S π) (n π))
      fun _ x => x.2 ∘ .inl := .intro fun _ ρ j => (h.pullback4 ρ fun π => .inl (j π) :)
  have h1 := wl.tower_submodules_polynomial_directions (Γ := (GaussianRayAgreement.base_proof P).adjoinCoordinates fun π => IsEventuallyRegular (S π) (n π) ⊕ Sigma2 (S π)) p (scaled_level_estimates_of_shift_chain hS).s (scaled_level_estimates_of_shift_chain hS).r hn'
    ha hp (definable_periodPoints hc) (definable_residueTable hc)
  have h2 := gadgetVars.cur.ex (Γ := (GaussianRayAgreement.base_proof P).adjoinCoordinates fun π => IsEventuallyRegular (S π) (n π) ⊕ Sigma2 (S π)) ((ShiftChainCondition.const 2).mul hn)
    (definable_on_curve gadgetVars wl hS hn)
  exact gadgetVars.defs.and h1 h2

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem box_injective : Function.Injective (box (n := n)) := fun _ _ h =>
  Prod.ext (Fin.ext (DFunLike.congr_fun h 0)) (Fin.ext (DFunLike.congr_fun h 1))

theorem aeval_sum_box_monomials (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) :
    aeval z (∑ t, monomial (box t) (a t)) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Algebra.smul_def]
  rfl

theorem coeff_sum_box_monomials (a : Fin (n + 1) × Fin (n + 1) → k) (t) :
    (∑ t, monomial (box t) (a t) : MvPolynomial (Fin 2) k).coeff (box t) = a t := by
  simp [coeff_monomial, box_injective.eq_iff]

theorem model_of_box_coefficients {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : SmoothCurveData.IsBoundedPlanePresentation n z G) :
    ImportedModel (fun t : Fin (n + 1) × Fin (n + 1) => G.coeff (box t)) z := by
  have e : G = ∑ t : Fin (n + 1) × Fin (n + 1), monomial (box t) (G.coeff (box t)) := by
    ext μ
    by_cases hμ : ∃ t : Fin (n + 1) × Fin (n + 1), box t = μ
    · obtain ⟨t, rfl⟩ := hμ
      rw [coeff_sum_box_monomials]
    · have h0 : G.coeff μ = 0 := by
        by_contra h0
        have h1 (j) : μ j ≤ n := (monomial_le_degreeOf j (mem_support_iff.mpr h0)).trans
          ((degreeOf_le_totalDegree G j).trans h.2.2.2)
        exact hμ (exists_box_eq μ (h1 0) (h1 1))
      push Not at hμ
      simp [h0, coeff_monomial, hμ]
  refine ⟨fun h0 => h.2.1 ?_, ?_⟩
  · rw [e]
    exact Finset.sum_eq_zero fun t _ => by rw [show G.coeff (box t) = 0 from congrFun h0 t, map_zero]
  · rw [← aeval_sum_box_monomials, ← e]
    exact h.2.2.1

variable {S : AuxiliaryParameters2}

theorem countable_core_fiber [IsCurveFunctionField k K] (integerSteps2 : FiniteFieldOfDefinitionForAuxiliaryData) (c : IsEventuallyRegular S n → k) {z : Fin 2 → K} {X : Frame k K}
    {e : ∀ w, Fin (dim S.g w) → K} (hf : IsNormalizedFrameData S.g S.n₀ S.n₁ S.L S.L z X (parameterCoords c) e) : {t | Core c X e t}.Countable := by
  rcases Set.eq_empty_or_nonempty {t | Core c X e t} with h | ⟨_, f, Q, o, -⟩
  · rw [h]
    exact Set.countable_empty
  obtain ⟨Z, hZSpec⟩ := integerSteps2 k K S.g S.n₀ S.n₁ S.m S.s S.r S.L S.L S.L' S.L₁ z X _ e (residueTable c) hf o.low.2.2.2 o.vanishing_weights.2.1
    o.vanishing_weights.2.2 _ _ o.basis.1 o.basis.2
  let T := Subfield.closure ((Z : Set k) ∪ Set.range c)
  have hT : (T : Set k).Countable := Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.mpr
      (Z.countable_toSet.union (Set.countable_range c))) le_rfl))
  have hc (i) : c i ∈ T := Subfield.subset_closure (.inr ⟨i, rfl⟩)
  refine (Set.countable_pi fun _ : Sigma2 S => hT).mono ?_
  rintro _ ⟨f', Q', o', rfl⟩ i
  refine coord_mem_of_is_member (hZSpec T (fun a ha => Subfield.subset_closure (.inl ha)) S.A _ (weightMatrix c) S.M S.M' S.M₁ S.σ S.σ' S.σ₁
    _ _ _ _ _ (fun _ => hc _) (fun ν w i j => ?_) (assembleDatum c X e f' Q') rfl o').1 i
  unfold weightMatrix
  split_ifs
  exacts [hc _, T.zero_mem]

theorem countable_on_fiber [IsCurveFunctionField k K] (integerSteps2 : FiniteFieldOfDefinitionForAuxiliaryData) (directionalRigidity : DirectionalRigidity) (c : IsEventuallyRegular S n → k) (z : Fin 2 → K) :
    {t | IsCompatible5 c t z}.Countable := by
  obtain ⟨h1, h2⟩ := directionalRigidity k K z S.g S.n₀ S.n₁ S.L S.s
  refine (h1.biUnion fun X _ => ((h2 X).2 (parameterCoords c)).biUnion (t := fun f _ => {t | Core c X (weightCoordOrZero f) t}) ?_).mono ?_
  · rintro _ ⟨e, hf, rfl⟩
    rw [core_fillSegment]
    exact countable_core_fiber integerSteps2 c hf
  · rintro t ⟨-, X, e, hf, ht⟩
    obtain ⟨j, l, l', -, -, hx⟩ := hf.x
    refine Set.mem_iUnion₂.mpr ⟨X, ⟨j, l, l', hx⟩, Set.mem_iUnion₂.mpr ⟨_, ⟨e, hf, rfl⟩, ?_⟩⟩
    rwa [core_fillSegment]

theorem uniform_box_bound_of_compatible_plane_model (gadgetVars : EffectiveFormInputs) (wl : CurveDefinabilityRules) (integerSteps2 : FiniteFieldOfDefinitionForAuxiliaryData) (directionalRigidity : DirectionalRigidity) {n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) :
    HasUniformBoxBound Sum.inl (HasCompatiblePlaneModel (n := n) p) := by
  intro c
  by_cases h0 : (fun i => c (.inl i)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨-, C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := gadgetVars.cur.list (∑ t, monomial (box t) (c (.inl t))) fun h => h0 (funext fun t => by
    have := coeff_sum_box_monomials (fun i => c (.inl i)) t
    rw [h] at this
    exact this.symm)
  refine (Set.countable_iUnion fun i => (countable_on_fiber integerSteps2 directionalRigidity c (T i).z).image (Sum.elim c)).mono ?_
  rintro y ⟨⟨-, C, -, h⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((aeval_sum_box_monomials _ _).trans h.1.2)
  exact Set.mem_iUnion.mpr ⟨i, y ∘ .inr, (hi _ _ (definable_on_curve (P := Unit) gadgetVars wl (.const S) (.const n)) () (⟨⟩, y)).mp h,
    Sum.elim_comp_inl_inr y⟩

end

theorem exists_complex_embedding_of_on (li : Lift) (liftInput : EventuallyNormalizedFrameData) (admissibleSpec : AdmissibleSpecialization2) (ta : DerivationDependence) {S : AuxiliaryParameters2} {n n' : ℕ} {K : Type} [Field K]
    [Algebra Qbar K] [IsCurveFunctionField Qbar K] {p : Fin n' → MvPolynomial (Fin S.s) ℤ} {c : IsEventuallyRegular S n → Qbar} {t : Sigma2 S → Qbar}
    {z : Fin 2 → K} (hz : adjoin Qbar (Set.range z) = ⊤) (ht : IsTangentCondition p (parameterCoords c) (residueTable c)) (h : IsCompatible5 c t z) :
    ∃ σ : Qbar →+* ℂ, HasCompatiblePlaneModel p (σ ∘ Sum.elim c t) := by
  obtain ⟨hm, X, e, hf, f, Q, o, rfl⟩ := h
  obtain ⟨σ, C, j, X', sp, h1, h2, hl, hs, h3, -⟩ := li K z X hz
  obtain ⟨h4, h5⟩ := h3 n _ hm
  have hBound118 := liftInput Unit _ Qbar K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs _ _ _ _ _ z _ _ e hf
  have h7 := admissibleSpec Unit _ Qbar K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs S _ rfl o
  have hTangent9 := (ta Qbar _ _ _ p (parameterCoords c) (residueTable c)).2 Unit ℂ _ _ hl.const
  obtain ⟨_, hBound118, ⟨h7, hBound⟩, hTangent9⟩ := (hBound118.and (h7.and hTangent9)).exists
  have hPushEq : (assembleDatum c X e f Q).push X' σ j sp = assembleDatum (σ ∘ c) X' (fun w i => j (e w i)) (j ∘ f) (sp ∘ Q) := by
    unfold assembleDatum AuxiliaryFrameData.push
    congr 1
    funext ν w i
    obtain ⟨_, h⟩ := (EventuallyGeneratingHom.linearCombinations hl (weightMatrix c ν w i) (e w)).exists
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    unfold weightMatrix
    split_ifs <;> simp
  rw [hPushEq] at h7 hBound
  refine ⟨σ, hTangent9.mpr ht, C, h5, h4, X', fun w i => j (e w i), h1 ▸ hBound118, j ∘ f, sp ∘ Q, h7, ?_⟩
  exact ((congrArg coordinates4 hBound).trans (coord_map _ _)).symm

theorem exists_datum_with_bounded_place_counts (sp : HasBoundedFibers.BoxEstimates) (en : placeEnumerationBound) (no : MatchedGenerated) : ForAllFrameData fun k _ _ _ _ g n₀ n₁ m s r L L' L₁ X b e u =>
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k),
    (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ auxiliaryWeights n₀ n₁, (c ν w).det ≠ 0) → ∃ M ≤ s * s * (L + 1) * indexWeight X,
      ∃ M' ≤ s * s * (L' + 1) * indexWeight X, ∃ M₁ ≤ s * s * (L₁ + 1) * indexWeight X, ∃ σ σ' σ₁ f f₁ Q Q' Q₁,
        AuxiliaryFrameData.IsWellFormed (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
          ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ := by
  intro k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, hM, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', hM', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, hM₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := exists_section_bases_of_genus_ge_two sp X hf.genus2 hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (IsSectionBasis.mem_of_inputs h) h).1
  obtain ⟨σ₁, f₁', hSigmaSpec, hF1Spec⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (IsSectionBasis.mem_of_inputs h₁) h₁).1
  have hw := (mem_three_point_weights n₀ n₁).2.2.2.2
  have hBasisAux (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : IsSectionBasis X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.vanishing_weights.1 hQ (IsSectionBasis.mem_of_inputs h) h
  obtain ⟨σ, e', c1, c2⟩ := (hBasisAux _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ auxiliaryWeights n₀ n₁) := IsSectionBasis.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.genus2,
    hf.branch, ⟨hQ, hQ', hQ₁⟩, ⟨hf.vanishing_weights.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((hBasisAux _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩,
    ⟨a1, hSigmaSpec⟩, a2, hF1Spec⟩

end ArithmeticCore.Vojta.WideScaleLowerBound
