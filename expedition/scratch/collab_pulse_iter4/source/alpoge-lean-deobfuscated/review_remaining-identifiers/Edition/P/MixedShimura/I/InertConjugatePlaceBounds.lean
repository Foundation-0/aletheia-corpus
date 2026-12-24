/- Reading edition
Bounds weighted sums of places where a coordinate tuple meets a Galois conjugate, using
conjugate orbit counts, field-degree control and auxiliary height inequalities, and shows
the zero subspace is symmetric.
-/

import P.MixedShimura.T.ThetaRatioQuadraticFactors
import P.MixedShimura.R.RamificationIndexInertiaBound
import P.MixedShimura.T.ThetaHeightAndDependencePrinciples

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma LaurentPoly.mono {k : ComplexSubfield} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : LaurentPoly k P t) (i : ∀ O, Q O → P O)
    (le : t ≤ t') : LaurentPoly k Q t' := fun S hS =>
  (h S fun v hVMemS => (hS v hVMemS).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
lemma ht_eq (h0 : GlobalSections2) {κ : Type} [Fintype κ] {k k' : ComplexSubfield} [NumberField k] [NumberField k'] {y : κ → k} {y' : κ → k'}
    (e : ∀ i, (y' i : ℂ) = y i) : ht y' = ht y := by
  have one : ∀ (k : ComplexSubfield) [NumberField k] (x : k), projectiveHeight ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun k _ x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
      fun i => by fin_cases i <;> simp, by
        rw [div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne', Height.logHeight₁_eq_logHeight]⟩).1
  simp only [ht, Finset.sum_div, ← one, e]
lemma ht_nonneg {κ : Type} [Fintype κ] {k : ComplexSubfield} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
lemma is_algebraic_level_constant {M : ℕ} (h : 0 < M) : IsAlgebraic ℚ (Special2.seq2 M) := by
  have := (Siegel2.ValuationGaloisDescent.isPrimitiveRoot_ex_inv (n := 8 * M ^ 2) (by positivity)).isIntegral (by positivity)
  push_cast at this
  exact this.tower_top.isAlgebraic

lemma conjugate_place_bound_of_orbit_card (A : Siegel2.ValuationGaloisDescent.isAutomorphismMatrix) (wt : WeightedTensor) {κ κ' : Type} [Fintype κ] [Fintype κ'] (K k k' : ComplexSubfield) [NumberField k] [NumberField k']
    {ξ : κ → ℂ} {η : κ' → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ)) {n N : ℕ} (hPos13 : 0 < N)
    (exists_unramified_level : ∀ (O : ValuationSubring ℂ) σ, O.valuation (N : ℂ) = 1 → IsInertiaOnAlgebraic O σ → ∀ a ∈ K, σ a = a)
    (hPowerAux3 : ∀ a, IsAlgebraic ℚ (η a)) (hCardLe68 : (HasBoundedDuplicationModel k η).ncard ≤ n) {σ₀ : ℂ ≃+* ℂ} (s0 : ∀ a ∈ K, σ₀ a = a) (hKLe18 : k ≤ k')
    (hConjMem6 : ∀ a, σ₀ (ξ a) ∈ k') {t : ℝ} (t0 : 0 ≤ t)
    (H : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = σ₀ (ξ a)) → ∀ (k₃ : ComplexSubfield) [NumberField k₃], k ≤ k₃ →
      (∀ a, η a ∈ k₃) → (∀ a, σ (η a) ∈ k₃) → LaurentPoly k₃ (isInertConjugate η fun a => σ (η a)) t) :
    LaurentPoly k' (isInertConjugate ξ fun a => σ₀ (ξ a)) (Real.log N + n ^ 3 * t) := by
  classical
  have hKLeK : K ≤ k := hk ▸ le_sup_left
  have mk : ∀ a, ξ a ∈ k := fun a => hk ▸ mem_sup_adjoin_range K ξ a
  have fx : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = ξ a) → ∀ a ∈ k, σ a = a := fun σ a b => hk ▸ fixes_sup_adjoin_range a b
  have := numberField_sup_adjoin_range k hPowerAux3
  have hOrbitFinite2 := (orbit_finite_and_card_le_finrank k _ (mem_sup_adjoin_range k η)).1
  refine ((wt k').1 _ (Finset.insertNone hOrbitFinite2.toFinset) (fun o O => o.elim (O.valuation (N : ℂ) < 1) fun place =>
    isInertConjugate η (fun a => σ₀ (place a)) O) (fun o => o.elim (Real.log N) fun _ => (n * n : ℕ) * t) _ ?_ ?_).mono (fun _ x => x) ?_
  · rintro (_ | place) h₀
    · exact (wt k').2.1 N hPos13
    obtain ⟨ρ, hρ, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.some_mem_insertNone.1 h₀)
    have s1 : ∀ a ∈ K, (ρ.trans σ₀) a = a := fun a ha => by rw [RingEquiv.trans_apply, hρ a (hKLeK ha), s0 a ha]
    have hImageAlgebraic : ∀ a, IsAlgebraic ℚ (σ₀ (ρ (η a))) := fun a => Siegel2.ValuationGaloisDescent.isAlgebraic_ringHom_apply (ρ.trans σ₀ : ℂ →+* ℂ) (hPowerAux3 a)
    have := numberField_sup_adjoin_range k' hPowerAux3
    have sub : HasBoundedDuplicationModel k' η ⊆ HasBoundedDuplicationModel k η := fun _ ⟨τ, x, e⟩ => ⟨τ, fun a ha => x a (hKLe18 ha), e⟩
    have d2 := finrank_sup_adjoin_le_of_orbit_bound A k' hPowerAux3 ((Set.ncard_le_ncard sub hOrbitFinite2).trans hCardLe68)
    have rho_inv_mul_rho := mem_sup_adjoin_range k' η
    have hFieldLeSup : k' ≤ k' ⊔ IntermediateField.adjoin ℚ (Set.range η) := le_sup_left
    generalize k' ⊔ IntermediateField.adjoin ℚ (Set.range η) = k₂ at this d2 rho_inv_mul_rho hFieldLeSup
    have := numberField_sup_adjoin_range k₂ hImageAlgebraic
    have d3 := finrank_sup_adjoin_le_of_orbit_bound A k₂ hImageAlgebraic (c := n) (by
      refine (Set.ncard_le_ncard (t := (fun x a => σ₀ (x a)) '' HasBoundedDuplicationModel k η) ?_ (hOrbitFinite2.image _)).trans
        ((Set.ncard_image_le hOrbitFinite2).trans hCardLe68)
      rintro _ ⟨τ, x, rfl⟩
      refine ⟨_, ⟨((ρ.trans σ₀).trans τ).trans σ₀.symm, fx _ (fun a ha => ?_) fun a => ?_, rfl⟩, by ext a; simp⟩
      · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, s1 a ha, x a (hFieldLeSup (hKLe18 (hKLeK ha))), RingEquiv.symm_apply_eq, s0 a ha]
      · simp only [RingEquiv.trans_apply]
        rw [hρ _ (mk a), x _ (hFieldLeSup (hConjMem6 a)), RingEquiv.symm_apply_apply])
    exact ((wt k').2.2.2 _ _ _ (n * n) (hFieldLeSup.trans le_sup_left)).2 (d3.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ d2))
      (H (ρ.trans σ₀) s1 (fun a => by rw [RingEquiv.trans_apply, hρ _ (mk a)]) _ (hKLe18.trans (hFieldLeSup.trans le_sup_left))
        (fun a => le_sup_left (a := k₂) (rho_inv_mul_rho a)) (mem_sup_adjoin_range k₂ fun a => σ₀ (ρ (η a))))
  · rintro O - ⟨σ, s1, s2⟩
    rcases ((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq with x | x
    · exact ⟨none, Finset.none_mem_insertNone, x⟩
    refine ⟨some _, Finset.some_mem_insertNone.2 ((Set.Finite.mem_toFinset _).2 ⟨σ.trans σ₀.symm,
      fx _ (fun a ha => ?_) fun a => ?_, rfl⟩), σ, s1, funext fun a => by simp⟩
    · rw [RingEquiv.trans_apply, exists_unramified_level O σ x s1 a ha, RingEquiv.symm_apply_eq, s0 a ha]
    · rw [RingEquiv.trans_apply, ← congrFun s2 a, RingEquiv.symm_apply_apply]
  · rw [Finset.sum_insertNone]
    simp only [Option.elim, Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ hOrbitFinite2]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCardLe68) (by positivity)).trans_eq ?_)
    push_cast; ring
lemma le_mul_pow_of_coupled_bounds {h L s σ δ n B C BoundedFrobeniusPrime logTerm5 heightThreshold W : ℝ} {c : ℕ} (h0 : 0 ≤ h) (hLNonneg21 : 0 ≤ L) (n0 : 0 ≤ n) (hBPos : 0 < B) (hDeltaPos14 : 1 ≤ δ) (hLambdaNonneg4 : 0 ≤ heightThreshold)
    (hWNonneg16 : 0 ≤ W) (hSLeDelta2 : s ≤ δ) (hσ : σ ≤ (1 + 4 * |C|) / B) (hB : 2 * |BoundedFrobeniusPrime| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B)
    (e1 : L ≤ logTerm5 * δ ^ 2 + (s * heightThreshold + n ^ 3 * (h * σ + s * (W * δ ^ (2 * c)))))
    (e3 : h ≤ BoundedFrobeniusPrime * (L + n * (h / B + W * δ ^ (2 * c)) + δ)) :
    n * δ + h + 2 ≤ (n + 2 * |BoundedFrobeniusPrime| * (|logTerm5| + heightThreshold + (n ^ 3 + n) * W + 1) + 2) * δ ^ (2 * c + 2) := by
  have δ0 : 0 ≤ δ := by linarith
  have hDeltaSqLePow : δ ^ 2 ≤ δ ^ (2 * c + 2) := pow_le_pow_right₀ hDeltaPos14 (by omega)
  have ZY : δ * (W * δ ^ (2 * c)) ≤ W * δ ^ (2 * c + 2) := by
    rw [mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hDeltaPos14 (by omega)) hWNonneg16
  have hYNonneg7 : 0 ≤ W * δ ^ (2 * c) := by positivity
  generalize W * δ ^ (2 * c) = Y at *
  generalize δ ^ (2 * c + 2) = Z at *
  have hDeltaLeZ : δ ≤ Z := by nlinarith
  have hSumUpperBound : L + n * (h / B + Y) + δ ≤ (n ^ 3 * (1 + 4 * |C|) + n) * (h / B) + (|logTerm5| + heightThreshold + (n ^ 3 + n) * W + 1) * Z := by
    have a1 : logTerm5 * δ ^ 2 ≤ |logTerm5| * Z := mul_le_mul (le_abs_self _) hDeltaSqLePow (by positivity) (abs_nonneg _)
    have a2 : s * heightThreshold ≤ Z * heightThreshold := mul_le_mul_of_nonneg_right (hSLeDelta2.trans hDeltaLeZ) hLambdaNonneg4
    have a3 := mul_le_mul_of_nonneg_left hσ (show (0 : ℝ) ≤ n ^ 3 * h by positivity)
    have hMulLeftLe := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hSLeDelta2 hYNonneg7).trans ZY) (show (0 : ℝ) ≤ n ^ 3 by positivity)
    have hScaledYBound := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hYNonneg7 hDeltaPos14).trans ZY) n0
    have hDivRearrange : n ^ 3 * h * ((1 + 4 * |C|) / B) = n ^ 3 * (1 + 4 * |C|) * (h / B) := by ring
    linarith
  have a1 := e3.trans (mul_le_mul (le_abs_self BoundedFrobeniusPrime) hSumUpperBound (by positivity) (abs_nonneg _))
  have a2 := mul_le_mul_of_nonneg_right hB (div_nonneg h0 hBPos.le)
  rw [mul_div_cancel₀ _ hBPos.ne'] at a2
  have a3 := mul_le_mul_of_nonneg_left hDeltaLeZ n0
  linarith

lemma isSymmSub_bot : depth4 (⊥ : Sub r) := fun S x => by rw [(Submodule.mem_bot ℚ).1 x]; exact isSymm_zero
lemma framework_assembly (l : auxiliaryForms) {M N : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {p T : CoordinateFamily (g + r)} (pm : p ∈ siegelBlockMatrices g r)
    (AuxiliaryBounds : T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p) (s : SizeAtMost2 (modular_uniform_below_budget g 𝔲 ⊔ beta2 ⊥ T) N) : D.KernelTestBounds (D.toFamily2 p) N := by
  obtain ⟨a1, a2⟩ := normalizer_admissible_and_hull_le l isSymmSub_bot AuxiliaryBounds.1
  have le : modular_uniform_below_budget g ⊥ ≤ modular_uniform_below_budget g 𝔲 := by
    unfold modular_uniform_below_budget
    refine LieSubalgebra.lieSpan_mono ?_
    rintro _ ⟨S, x, e⟩
    exact ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, hAuxBound2, -⟩ := sup_admissible_and_rank_increase l D.symm (a1.left_combined_of_linear_input l) ((normalizer_orbit_subset_hull_orbit l isSymmSub_bot AuxiliaryBounds.1).trans (locus_mono (sup_le_sup_left le _) T))
  refine ⟨_, T, a1.up le_sup_right u1.2.1, s, ?_⟩
  rw [AsympMonotone.toFamily2, ← hull_orbit_eq_of_mem l D.symm pm AuxiliaryBounds]
  exact congrArg _ (Set.Subset.antisymm (locus_mono (sup_le ((le_sup_left.trans a2).trans le_sup_right) le_sup_left) T) hAuxBound2)
lemma left_independent_input_proof {M c : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {V : Set (CoordinateFamily (g + r))} {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {X C : ℝ}
    (hTwoLe19 : 2 ≤ X) (bounded_family_statement_holds : ∀ s ∈ siegelBlockMatrices g r, ∀ (k N : ℕ) (S : Finset (CoordinateFamily (g + r))), 1 ≤ N →
      (∀ p ∈ S, p ∈ V ∧ F.dim (siegelBlockMatrices g r) D.coordForm (D.toFamily2 p) = k ∧ ∃ 𝔥, MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s p) ∧ SizeAtMost2 𝔥 N ∧
        ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T) → T ∈ D.toFamily2 p) → (∀ p ∈ S, ∀ q ∈ S, NonzeroScalarProportional (D.θ p) (D.θ q) → p = q) →
      C * (N : ℝ) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < S.card → ∃ p ∈ S, D.IsOptimalAt V p) (S : Finset (Fin D.n × Fin D.n → ℂ))
    (hS : ∀ a ∈ S, ∃ T', T' ∈ V ∧ D.complexDimension2 (D.toFamily2 T') = D.complexDimension2 (D.toFamily2 T) ∧ ¬ D.IsOptimalAt V T' ∧ coordinateRatio (D.θ T') = a ∧ smallAdmissibleCorrespondence 𝔲 ((X ^ 2) ^ c) T T') :
    (S.card : ℝ) ≤ |C| * X := by
  classical
  choose! f hAtZero3 f1 hConstraint f2 hChoiceSpec5 using hS
  have inj : Set.InjOn f S := fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha']
  have one : (1 : ℝ) ≤ X ^ 2 := by nlinarith
  have := _root_.mt (bounded_family_statement_holds T hT (D.complexDimension2 (D.toFamily2 T)) ⌊(X ^ 2) ^ c⌋₊ (S.image f) (Nat.le_floor (by exact_mod_cast one_le_pow₀ one))
    ?_ ?_) ?_
  · rw [Finset.card_image_of_injOn inj, not_lt] at this
    refine this.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans
      (pow_le_pow_right₀ one (Nat.le_succ c))) (by positivity)).trans_eq ?_
    rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
  · refine Finset.forall_mem_image.2 fun a ha => ?_
    obtain ⟨𝔮, N', hPrimeCond, hScaleCond, hDeltaLe, hTensorCond⟩ := hChoiceSpec5 a ha
    exact ⟨hAtZero3 a ha, f1 a ha, 𝔮, hScaleCond, budget_mono2 hDeltaLe (Nat.le_floor hPrimeCond), fun T'' h1 h2 => mem_orbit_hull _ (hTensorCond T (mem_own_lie_domain _ hT) T'' h1 h2)⟩
  · refine Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2 fun a' ha' e => ?_
    rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', ratios_eq_of_proportional e]]
  · rintro ⟨_, h, jp⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact hConstraint a ha jp
lemma finrank_adjoin_ratios_le (A : Siegel2.ValuationGaloisDescent.isAutomorphismMatrix) (E : Subfield ℂ) [FiniteDimensional ℚ E] (K : ComplexSubfield) [NumberField K] (hSubfield : ∀ ⦃a⦄, a ∈ E → a ∈ K)
    {κ : Type} [Fintype κ] {x : κ → ℂ} {d : ℕ} (dl : F.BoundedAlgebraicDegree E d x) {ξ : κ × κ → ℂ} (hξ : ξ = coordinateRatio x) : 1 ≤ d ∧
      ∃ (k : ComplexSubfield) (_ : NumberField k), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
        Module.finrank ℚ k ≤ d * Module.finrank ℚ K := by
  obtain ⟨L, fL, hLBound, hL⟩ := dl
  have hXiMemL : ∀ i, ξ i ∈ L := fun i => hξ ▸ hL _ _
  have hXiAlgebraic : ∀ i, IsAlgebraic ℚ (ξ i) := fun i =>
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, hXiMemL i⟩ : L)).algHom L.val).restrictScalars ℚ
  refine ⟨(Module.finrank_pos (R := E) (M := L)).trans_le hLBound, _, numberField_sup_adjoin_range K hXiAlgebraic, rfl, finrank_sup_adjoin_le_of_orbit_bound A K hXiAlgebraic ?_⟩
  have s : HasBoundedDuplicationModel K ξ ⊆ (fun (φ : L →ₐ[E] ℂ) i => φ ⟨ξ i, hXiMemL i⟩) '' Set.univ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap L ℂ), fun a => hσ _ (hSubfield a.2)⟩, trivial, rfl⟩
  refine (Set.ncard_le_ncard s).trans ((Set.ncard_image_le).trans ?_)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, AlgHom.card]

theorem every_atom_of_auxiliary_inputs (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (geometricInput : PointCountingStatement) (tensorInput : CurveInvarianceStatement) (wt : WeightedTensor) (h0 : GlobalSections2) (hb : HeightBoundStatement5) (radius2 : UniformLevelExistenceCondition) (lc : UniformFrobeniusCondition) :
    MixedShimura2.LargeGaloisOrbitStatement everyAtom := by
  classical
  intro g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (b.frobBase g) (EventuallyOnPositiveMultiples.conj2 (b.frobStep g) (EventuallyOnPositiveMultiples.conj2 (tensorInput g) (EventuallyOnPositiveMultiples.conj2 (geometricInput g)
    (EventuallyOnPositiveMultiples.conj2 (hb g) (EventuallyOnPositiveMultiples.conj2 (radius2 g) (lc g))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, al, hLevelEight, bounded_family_statement_holds, hb, radius2, lc⟩ r 𝔲 D E V hDCond hECond hV -
  have A := Siegel2.ValuationGaloisDescent.isAut_of G.f.fieldTag
  have hu : depth4 𝔲 := D.symm
  have hModelAux := (G.f.hDyadicTheta _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al r 𝔲 D).1).2.2
  let E₀ : ComplexSubfield := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
  have hNumberField : NumberField E := ⟨⟩
  have : NumberField E₀ := hNumberField
  have := numberField_sup_adjoin_range E₀ (η := fun _ : Unit => Special2.seq2 M) fun _ => is_algebraic_level_constant M0
  obtain ⟨K, _, hSubfield, hValueMemK⟩ : ∃ (K : ComplexSubfield) (_ : NumberField K), E₀ ≤ K ∧ Special2.seq2 M ∈ K := ⟨_, this, le_sup_left, mem_sup_adjoin_range E₀ _ ()⟩
  have hV' : F.Closed2 (siegelBlockMatrices g r) D.coordForm V := closed_of_coeff_set_subset (Set.subset_univ _) hV
  obtain ⟨n, hn⟩ := exists_bounded_conjugate_count G l b hg D
  obtain ⟨c, radius2⟩ := radius2 r
  obtain ⟨localConst, lc⟩ := lc r
  obtain ⟨C, bounded_family_statement_holds⟩ := bounded_family_statement_holds r 𝔲 D g r V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨BoundedFrobeniusPrime, hb⟩ := hb r 𝔲 D K V (closed_of_coeff_set_subset hSubfield hV)
  obtain ⟨logTerm5, hCompat⟩ := IsUniformizerLike.additional_joint_input_proof G.f.fieldTag K
  obtain ⟨N, hPos13, exists_unramified_level⟩ := IsUniformizerLike.exists_unramified_level K
  obtain ⟨auxConst, hAuxConst⟩ := exists_size_bound_sup (g := g) l 𝔲
  obtain ⟨B, hTwoLeB, hB⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |BoundedFrobeniusPrime| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B :=
    ⟨2 + 2 * |BoundedFrobeniusPrime| * (n ^ 3 * (1 + 4 * |C|) + n), le_add_of_nonneg_right (by positivity), by linarith⟩
  have A2 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  obtain ⟨radius, hRadius2⟩ := radius2 _ (A2 0).2
  obtain ⟨H, hHNonneg4, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ H = 2 * |BoundedFrobeniusPrime| * (|logTerm5| + Real.log N + (n ^ 3 + n) * ((2 * B) ^ 2) ^ c + 1) :=
    ⟨_, by have := Real.log_natCast_nonneg N; positivity, rfl⟩
  refine ⟨⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ localConst⌉₊ + (radius + auxConst), (2 * c + 2) * localConst, fun d p hp dl hDegreeBound => ?_⟩
  refine or_iff_not_imp_right.2 fun hNotRight => ?_
  have pm : p ∈ siegelBlockMatrices g r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, AuxiliaryBounds, nm, hn⟩ := hn p pm
  have hT := AuxiliaryBounds.1
  have hThetaSeparated : NonzeroScalarProportional (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (mem_orbit_hull _ AuxiliaryBounds)
  obtain ⟨-, hDependence3⟩ := (hModelAux (RingEquiv.refl ℂ) rfl).2 p T ⟨pm, hT, hThetaSeparated⟩
  obtain ⟨cardWitness, hCardSpec⟩ := (hDependence3 E fun _ _ => rfl).2 V hV
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = coordinateRatio (D.θ T) := ⟨_, rfl⟩
  obtain ⟨d1, k, _, hk, hFieldSpec⟩ := finrank_adjoin_ratios_le A E K hSubfield dl (hξ.trans (ratios_eq_of_proportional hThetaSeparated))
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ mem_sup_adjoin_range K ξ i
  subst hξ
  have hKLeK : K ≤ k := hk ▸ le_sup_left
  obtain ⟨hPowerAux3, hCardLe68⟩ := hn k (hKLeK hValueMemK) mk
  let ξ := coordinateRatio (D.θ T)
  let η := coordinateRatio (MixedShimura2.co M T)
  obtain ⟨k₁, _, hFieldLe, hEtaMem, hFieldExtension⟩ : ∃ (k₁ : ComplexSubfield) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ n * Module.finrank ℚ k := ⟨_, numberField_sup_adjoin_range k hPowerAux3, le_sup_left, mem_sup_adjoin_range k η, finrank_sup_adjoin_le_of_orbit_bound A k hPowerAux3 hCardLe68⟩
  obtain ⟨y, hy⟩ : ∃ y, specializationData4 M T k₁ y := ⟨fun i => ⟨η i, hEtaMem i⟩, hT, hFieldLe (hKLeK hValueMemK), fun _ => rfl⟩
  have hFixEx : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => h _ (hSubfield hECond)
  have hConjugateExclusion : ∀ (σ : ℂ ≃+* ℂ) T', (∀ a ∈ K, σ a = a) → F.GaloisRelated (siegelBlockMatrices g r) (MixedShimura2.co M) σ T T' → ¬ hasSmallSubSpecial 𝔲 radius T' := by
    rintro σ T' hσ powAct ⟨𝔫, n1, hIdealCondition, hIdealProperty, hIdealBound⟩
    obtain ⟨s1, s2, hShiftSpec⟩ := sup_admissible_and_rank_increase l hu n1 hIdealCondition
    refine hNotRight ⟨σ, T', _, fun a ha => hσ a (hSubfield ha), ⟨pm, powAct.2.1, proportional_of_coordinate_ratios_eq (fun z => D.discriminant_ne_zero_of_adjoint pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, hShiftSpec hIdealProperty, budget_mono2 (hAuxConst 𝔫 radius n1.2.1 hIdealBound) (Nat.le_add_left _ _)⟩
    rw [ratios_eq_of_galois_translate (gradedTranslate_theta_of_co D powAct), ratios_eq_of_proportional hThetaSeparated]; ext i; simp [coordinateRatio]
  obtain ⟨hOrbitFinite, hOrbitCardLeFinrank⟩ := orbit_finite_and_card_le_finrank K k mk
  let δ := Module.finrank ℚ k
  have hDeltaPos14 : 1 ≤ δ := Module.finrank_pos
  let 𝒮 := (hOrbitFinite.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (hOrbitFinite.diff (t := {ξ}))]; exact (Set.ncard_le_ncard Set.diff_subset hOrbitFinite).trans hOrbitCardLeFinrank
  let I := Nat.log 2 δ + 1
  have hDeltaLePow : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have hPowLeTwoDelta : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := exists_dyadic_scale_sum_le 𝒮 (fun i baseHom2 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ F.GaloisRelated (siegelBlockMatrices g r) (MixedShimura2.co M) σ T T') ∧
      coordinateRatio (D.θ T') = baseHom2 ∧ smallAdmissibleCorrespondence 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |C| B I (by linarith) (abs_nonneg C) (fun i S _ hS => left_independent_input_proof D hT (A2 i).1 bounded_family_statement_holds S fun a ha => by
    obtain ⟨T', ⟨σ, hσ, powAct⟩, e, nb⟩ := hS a ha
    obtain ⟨e', hDependence3⟩ := (hModelAux σ (hFixEx σ hσ)).2 T _ (gradedTranslate_theta_of_co D powAct)
    obtain ⟨v, j⟩ := (hDependence3 E fun a ha => hσ a (hSubfield ha)).2 V hV
    exact ⟨T', v.1 (cardWitness.1 hp), e', fun x => hDegreeBound (hCardSpec (j x)), e, nb⟩)
    ((Nat.cast_le.2 cS).trans (hDeltaLePow.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have hYProperty := ht_nonneg y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have hYNonneg7 : 0 ≤ Y := by rw [hY]; positivity
  have ValuationGaloisDescent : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(A2 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  have e1 := hCompat _ ξ k 𝒮 (fun t => Real.log N + n ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk (Set.Finite.coe_toFinset _)
    fun baseHom2 h' k' _ hKLe18 hConjMem6 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨indexWitness, hIndexSpec⟩ := hj fun a => σ₀ (ξ a)
      refine conjugate_place_bound_of_orbit_card A wt K k k' hk hPos13 exists_unramified_level hPowerAux3 hCardLe68 s0 hKLe18 hConjMem6 (by positivity) fun σ s1 s2 k₃ _ hShiftInput rho_inv_mul_rho hFieldInput => ?_
      generalize j _ = i at indexWitness hIndexSpec ⊢
      obtain ⟨T', -, -, powAct⟩ := b.hThetaSum g r M M0 hg.is_galois_of_algebraic_alg_closed _ (hFixEx _ s1) T hT
      have e' : coordinateRatio (D.θ T') = fun a => σ₀ (ξ a) := (ratios_eq_of_galois_translate (gradedTranslate_theta_of_co D powAct)).trans (funext s2)
      have e'' : coordinateRatio (MixedShimura2.co M T') = fun a => σ (η a) := ratios_eq_of_galois_translate powAct
      have p1 : specializationData4 M T k₃ fun a => ⟨η a, rho_inv_mul_rho a⟩ := ⟨hT, hShiftInput (hKLeK hValueMemK), fun _ => rfl⟩
      have p2 : specializationData4 M T' k₃ fun a => ⟨_, hFieldInput a⟩ := ⟨powAct.2.1, hShiftInput (hKLeK hValueMemK), fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, rho_inv_mul_rho a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (ht_eq h0 fun i => (hy.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, rho_inv_mul_rho a⟩) = ht y)]; exact add_le_add le_rfl (ValuationGaloisDescent i indexWitness)
      rw [← e'']
      rcases hIndexSpec with rfl | hPolar
      · exact ((hRadius2 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (hConjugateExclusion _ _ s1 powAct)).mono (fun O x => ⟨x, trivial,
          .inl fun o => ne (e'.symm.trans (ratios_eq_of_proportional ((D.sep T hT T' powAct.2.1).2 o)))⟩) le
      · obtain ⟨_, hRadius⟩ := radius2 _ (A2 i).2
        exact ((hRadius 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => hPolar ⟨T', ⟨_, s1, powAct⟩, e', x⟩).mono
          (fun O x => ⟨x, trivial⟩) le
  have hBPos : 0 < B := by linarith
  have e2 : LaurentPoly k (DiagonalTorsion M 𝔲 T) (n * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ n hFieldLe).2 hFieldExtension
    (((hRadius2 𝔲 T T k₁ y y hu hy hy).2.resolve_right (hConjugateExclusion (RingEquiv.refl ℂ) T (fun _ _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, trivial, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left hYProperty hBPos (by rw [pow_zero, mul_one]; nlinarith)) (ValuationGaloisDescent 0 (Nat.zero_le _))))
  have e3 := hb T (cardWitness.1 hp) k k₁ y _ hKLeK (hKLeK hValueMemK) mk hy nm (fun Φ a1 a2 a3 hMulLeftLe => by
    by_contra! x
    have := hLevelEight r 𝔲 D V Φ hV' a1 a3 hMulLeftLe (by rwa [a2])
    exact hDegreeBound (hCardSpec (by rwa [a2] at this))) e2
  have hLogDiscrNonneg : 0 ≤ logRootDiscriminant2 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY] at e1 e3
  have hAuxBound := le_mul_pow_of_coupled_bounds hYProperty hLogDiscrNonneg (Nat.cast_nonneg n) hBPos (Nat.one_le_cast.2 hDeltaPos14) (Real.log_natCast_nonneg N) (by positivity)
    (Nat.cast_le.2 cS) sj hB e1 e3
  rw [← hH] at hAuxBound
  obtain ⟨N', s1, s2⟩ := lc T k₁ y hy
  refine framework_assembly l D pm AuxiliaryBounds (budget_mono2 (hAuxConst _ _ (normalizer_admissible_and_hull_le l isSymmSub_bot hT).1.2.1 s1) ?_)
  · have x : (N' : ℝ) ≤ ((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ localConst * d ^ ((2 * c + 2) * localConst) := by
      rw [pow_mul (d : ℝ), ← mul_pow, mul_assoc, ← mul_pow]
      have hFinrankKOneLe : (Module.finrank ℚ k₁ : ℝ) ≤ n * δ := by exact_mod_cast hFieldExtension
      have hDeltaLeFinrankMul : (δ : ℝ) ≤ Module.finrank ℚ K * d := by exact_mod_cast mul_comm d _ ▸ hFieldSpec
      exact s2.trans (pow_le_pow_left₀ (by positivity) ((le_trans (by linarith) hAuxBound).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hDeltaLeFinrankMul _) (by positivity))) _)
    have x' : N' ≤ ⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ localConst⌉₊ * d ^ ((2 * c + 2) * localConst) := by
      exact_mod_cast x.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [add_mul]
    exact add_le_add x' ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos d1 _)))
end MixedShimura2.Special2
