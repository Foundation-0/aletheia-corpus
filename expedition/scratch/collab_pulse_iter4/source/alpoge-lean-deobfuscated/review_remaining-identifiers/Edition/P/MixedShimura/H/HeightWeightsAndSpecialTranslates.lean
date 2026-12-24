/- Reading edition
Collects auxiliary facts for the main argument, including refinement witness indices,
logarithmic height budgets closed under field operations, uniformizers for valuations on
ℂ, and preservation of special subvarieties under translation.
-/

import P.MixedShimura.P.PackedStagesAndCenteredEmbeddings
import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas
import P.MixedShimura.T.ThetaRatioQuadraticFactors
import P.MixedShimura.T.ThetaHeightAndDependencePrinciples
import P.Siegel.V.ValuationHeightAlternativeLemmas
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_refinement_witness_index (g r M : ℕ) : ∃ (m : ℕ) (I : RefinementWitness g r M m), ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : PreservesUpper g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (PreservesUpper g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 hSix h7 hEight i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem exists_nat_pow_compare_bound {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
theorem scaled_weight_fraction_le {h A : ℝ} {a n w P : ℕ} (h0 : 0 ≤ h) (A2 : 2 ≤ A) (a1 : A ≤ a) (hP : 2 * a * (n * w) < P) :
    n * (w * (h + 1) / P) ≤ h / A / 2 + 1 := by
  have p1 : (2 * a * (n * w) : ℝ) < P := by exact_mod_cast hP
  have hNwNonneg : (0 : ℝ) ≤ n * w := by positivity
  have p2 : 2 * A * (n * w) ≤ P := by nlinarith
  have P0 : (0 : ℝ) < P := lt_of_le_of_lt (by positivity) p1
  have e : h / A / 2 + 1 = (h + 2 * A) / (2 * A) := by field_simp
  rw [e, ← mul_div_assoc, div_le_div_iff₀ P0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ h + 1), mul_nonneg P0.le (by linarith : 0 ≤ 2 * A - 1)]

section
variable {k : ComplexSubfield} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' H : ℝ} {x y : k} {w w' : ℕ}
theorem valuation_bound_mono2 (h : LaurentPoly k P t) (e : ∀ O, Q O → P O) (ht : t ≤ t') : LaurentPoly k Q t' := fun S hS =>
  (h S fun v hWitness => let ⟨O, a, b⟩ := hS v hWitness; ⟨O, e O a, b⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem local_weight_of_never (ht : 0 ≤ t) (h : ∀ O, ¬ P O) : LaurentPoly k P t := fun S hS => by
  rw [Finset.eq_empty_of_forall_notMem fun v hWitness => let ⟨O, a, _⟩ := hS v hWitness; h O a, Finset.sum_empty]; positivity
theorem ht_nonneg {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
def DegreeAndLogHeightBound (H : ℝ) (x : k) (w : ℕ) : Prop := (Module.finrank ℚ k : ℝ) ≤ H ∧ Height.logHeight₁ x ≤ w * H
theorem DegreeAndLogHeightBound.mono (h : DegreeAndLogHeightBound H x w) (e : w ≤ w') : DegreeAndLogHeightBound H x w' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 e) ((Nat.cast_nonneg _).trans h.1))⟩
theorem DegreeAndLogHeightBound.of_logHeight_eq_zero (h : DegreeAndLogHeightBound H x w) (e : Height.logHeight₁ y = 0) (w' : ℕ) : DegreeAndLogHeightBound H y w' :=
  ⟨h.1, e ▸ mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.1)⟩
theorem DegreeAndLogHeightBound.mul (h : DegreeAndLogHeightBound H x w) (h' : DegreeAndLogHeightBound H y w') : DegreeAndLogHeightBound H (x * y) (w + w') :=
  ⟨h.1, (Height.logHeight₁_mul_le _ _).trans (by push_cast; linarith [h.2, h'.2])⟩
theorem DegreeAndLogHeightBound.inv2 (h : DegreeAndLogHeightBound H x w) : DegreeAndLogHeightBound H x⁻¹ w := ⟨h.1, (Height.logHeight₁_inv x).trans_le h.2⟩
theorem DegreeAndLogHeightBound.isBetweenAt_of_affine (h : DegreeAndLogHeightBound H x w) (h' : DegreeAndLogHeightBound H y w') : DegreeAndLogHeightBound H (x / y) (w + w') := div_eq_mul_inv x y ▸ h.mul h'.inv2
theorem DegreeAndLogHeightBound.pow (h : DegreeAndLogHeightBound H x w) (n : ℕ) : DegreeAndLogHeightBound H (x ^ n) (n * w) := ⟨h.1, by
  rw [Height.logHeight₁_pow, Nat.cast_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩
theorem DegreeAndLogHeightBound.sub2 (h : DegreeAndLogHeightBound H x w) (h' : DegreeAndLogHeightBound H y w') : DegreeAndLogHeightBound H (x - y) (w + w' + 1) := ⟨h.1, by
  have a := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at a
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)) hLogTwoLeOne
  push_cast; linarith [h.1, h.2, h'.2]⟩
theorem DegreeAndLogHeightBound.abelianProd {ι : Type} (h : DegreeAndLogHeightBound H x w) (s : Finset ι) {f : ι → k} (hf : ∀ i, DegreeAndLogHeightBound H (f i) 1) : DegreeAndLogHeightBound H (∏ i ∈ s, f i) s.card :=
  ⟨h.1, by simpa using (Height.logHeight₁_prod_le s f).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hf i).2)⟩
theorem exists_height_scale_bound {κ : Type} [Fintype κ] (y : κ → k) : ∃ H, (∀ i, DegreeAndLogHeightBound H (y i) 1) ∧
    ∀ (m w : ℕ) (ξ : Fin m → k), (∀ i, DegreeAndLogHeightBound H (ξ i) w) → ht ξ ≤ (m * w : ℕ) * (ht y + 1) := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have s : ∀ i, Height.logHeight₁ (y i) ≤ ∑ i, Height.logHeight₁ (y i) := fun i => Finset.single_le_sum
    (f := fun i => Height.logHeight₁ (y i)) (fun _ _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ i)
  refine ⟨∑ i, Height.logHeight₁ (y i) + Module.finrank ℚ k, fun i => ⟨?_, ?_⟩, fun m w ξ h => ?_⟩
  · linarith [s i, Height.zero_le_logHeight₁ (y i)]
  · push_cast; linarith [s i]
  · rw [ht, ht, div_add_one d.ne', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (h i).2).trans_eq ?_) d.le
    simp [mul_assoc]
theorem log_height_eq_of_automorphism (h0 : GlobalSections2) (σ : ℂ ≃+* ℂ) (e : σ x = y) : Height.logHeight₁ y = Height.logHeight₁ x := by
  have d : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hHeightEq : ∀ x : k, projectiveHeight ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun e => one_ne_zero (congrFun e 1),
      fun i => by fin_cases i <;> simp, by rw [← Height.logHeight₁_eq_logHeight, div_mul_cancel₀ _ d]⟩).1
  have := (h0.1 _ ![(x : ℂ), 1]).2.2.1 σ
  rw [show (fun i => σ (![(x : ℂ), 1] i)) = ![(y : ℂ), 1] from funext fun i => by fin_cases i <;> simp [e], hHeightEq, hHeightEq] at this
  exact (div_left_inj' d).1 this
omit [NumberField k] in
theorem target_matches {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) :
    (O.valuation.comap (algebraMap k ℂ)).IsEquiv (O'.valuation.comap (algebraMap k ℂ)) :=
  comap_valuation_isEquiv6 _ _ fun a => by rw [← ValuationSubring.mem_comap, ← e, ValuationSubring.mem_comap]
omit [NumberField k] in
theorem valuation_cast_eq_one_of_comap_eq {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ))
    (h : O.valuation (M : ℂ) = 1) : O'.valuation (M : ℂ) = 1 := by
  simpa using (target_matches e).eq_one_iff_eq_one (x := (M : k)).1 (by simpa using h)
theorem exists_uniformizer_of_prime_lt_one {O : ValuationSubring ℂ} {p : ℕ} (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) : ∃ π : k, π ≠ 0 ∧
    O.valuation (π : ℂ) < 1 ∧ (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ x : k, x ≠ 0 → ∃ b : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ b := by
  obtain ⟨π, hPiUniform, hPiMultiplier, hPiLift, ord⟩ := Siegel2.uniformHeightOrSubspace.AnalyticRigidity.exists_uniformizer8 _ (Nat.cast_ne_zero.2 pp.ne_zero)
    ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.valuation_comap_lt_one_iff (algebraMap k ℂ) O (p : k)).2 (by simpa using vp))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ a : ℕ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := fun x h x0 => by
    obtain ⟨a, e⟩ := ord x h x0
    rw [← map_pow] at e
    have := le_antisymm ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.comap_valuation_le_iff14 _ O _ _).1 e.le) ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.comap_valuation_le_iff14 _ O _ _).1 e.ge)
    rw [map_pow, map_pow] at this
    exact ⟨a, this⟩
  refine ⟨π, hPiUniform, (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.valuation_comap_lt_one_iff _ O _).1 hPiMultiplier, fun x h => (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.comap_valuation_le_iff14 _ O x π).1
    (hPiLift _ ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.valuation_comap_lt_one_iff _ O _).2 h)), fun x x0 => ?_⟩
  rcases (O.comap (algebraMap k ℂ)).mem_or_inv_mem x with h | h
  · obtain ⟨a, e⟩ := key x h x0
    exact ⟨a, by rw [e, _root_.zpow_natCast]⟩
  · obtain ⟨a, e⟩ := key _ h (inv_ne_zero x0)
    refine ⟨-a, ?_⟩
    rw [_root_.zpow_neg, _root_.zpow_natCast, ← e, ← map_inv₀]; simp
end

theorem span_closed_under_operations : depth4 (symmetricSpan r) := fun S h => by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem translate_mem_special_of_mem (hBase49 : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {γ : SubFamily (g + r)} (h : FixesLowVectors γ) (𝔲 : Sub r) {T T₁ : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r)
    (e : T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) : act2 γ.1 T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) (act2 γ.1 T) :=
  ((eq_zero_of_posDef_adjoint_trace hBase49 l h ((l.subvar g r _ ((l.hOptimalInput g r).2.2.1 γ h).1).2.1 𝔲)).2.2 T hT).2.2.1 ▸ Set.mem_image_of_mem _ e
theorem special_hull_eq_of_mem (l : auxiliaryForms) {𝔲 : Sub r} (hu : depth4 𝔲) {p T : CoordinateFamily (g + r)} (hp : p ∈ siegelBlockMatrices g r) (h : T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p) :
    specialHull 𝔲 T = specialHull 𝔲 p := by
  have a := (((l.hMatrixInput g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.hMatrixInput g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.mem_lie_domain_iff_admissible.1 (locus_mono le_sup_right p h)
  have b' := b.mem_lie_domain_iff_admissible.1 (locus_mono le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  exact le_antisymm (sup_le (a'.partner_le l) le_sup_right) (sup_le (b'.partner_le l) le_sup_right)
theorem is_special_of_mem_mono (hBase49 : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {X X' : ℝ} {T T₁ : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r)
    (e : T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g (symmetricSpan r)) T) (h : isSpecialUpTo X T₁) (hX : X ≤ X') : isSpecialUpTo X' T := by
  obtain ⟨γ, N, h1, h2, h3⟩ := h
  refine ⟨γ, N, h1, h2.trans hX, ?_⟩
  have e' := translate_mem_special_of_mem hBase49 l h1 _ hT e
  have m := arithmeticAction_mem_of_terms hBase49 l h1 hT
  generalize act2 γ.1 T = p at e' m
  generalize act2 γ.1 T₁ = p₁ at e' h3
  have hApplied := special_hull_eq_of_mem l span_closed_under_operations m e'
  rw [(((l.hMatrixInput g r).2.2 p m).2.2.2.2.2 _ span_closed_under_operations).2.2.2] at e'
  obtain ⟨S, hS, rfl⟩ := e'
  have hSymm : S.IsSymm := by
    clear h3 hApplied
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (span_closed_under_operations A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.hSymmetricInput g r).1 p m
  obtain ⟨-, e1, e2, -⟩ := (l.hSymmetricInput g r).2.1 (tau2 p) m.2 (lowerUnit p) _ (s.add hSymm)
  rw [← e S] at e1 e2
  unfold CutOutInWeight2 at h3 ⊢
  rwa [e1, e2, hApplied] at h3
theorem exists_threshold_small_admissible (hBase49 : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (g r : ℕ) : ∃ N : ℕ, ∀ (𝔲 : Sub r) (γ : SubFamily (g + r)) (X : ℝ), FixesLowVectors γ → N ≤ X →
    ∀ T ∈ siegelBlockMatrices g r, smallAdmissibleCorrespondence 𝔲 X T (act2 γ.1 T) := by
  obtain ⟨𝔭, p1, p2⟩ := (l.hMatrixInput g r).2.1
  obtain ⟨𝔥, hh⟩ := (l.orbitEquiv g r g r).2.2.2 𝔭 ⊥ 𝔭 (fun A => (p1 A).1) bot_le (fun A _ =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => by
      rw [(LieSubalgebra.mem_bot _).1 hy, lie_zero]; exact zero_mem _) le_rfl
  obtain ⟨N, hN⟩ := (l.closureProp (g + g) (r + r)).1 𝔥
  refine ⟨N, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.orbitEquiv g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [arithmeticAction_one_apply] at d2
  obtain ⟨zetaPart, hZetaSpec⟩ := exists_conjugate_lie2 (g := g + g) (r := r + r) hBase49 δ 𝔥
  obtain ⟨s1, -, hS1Spec⟩ := eq_zero_of_posDef_adjoint_trace hBase49 l d1 hZetaSpec
  have a0 : MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal T T) := (hh _).2 ⟨T, T, rfl, (p2 T hT).1, (p2 T hT).1, mem_own_lie_domain _ hT⟩
  obtain ⟨-, a1, a2, -⟩ := hS1Spec _ a0.1
  refine ⟨zetaPart, N, hX, d2 T hT T hT ▸ a1 a0, s1 N hN, fun T₀ h₀ T'' _ h => ?_⟩
  obtain ⟨Y, hYAdmissible, y2⟩ := a2.ge ((a1 a0).mem_lie_domain_iff_admissible.2 h)
  obtain ⟨S, S', rfl, hScaledNLe, hTagCapacity, hFirstIndexCard⟩ := (hh _).1 (a0.mem_lie_domain_iff_admissible.1 hYAdmissible)
  rw [d2 S hScaledNLe.1 S' hTagCapacity.1] at y2
  have c := fun j => (weighted_sum_submatrix_eq_cond j S (act2 γ.1 S')).symm.trans ((congrArg (fun A => A.submatrix (finiteIndex j) (finiteIndex j)) y2).trans
    (weighted_sum_submatrix_eq_cond j T₀ T''))
  obtain rfl : S = T₀ := c false
  obtain rfl : act2 γ.1 S' = T'' := c true
  refine ((eq_zero_of_posDef_adjoint_trace hBase49 l hγ (conj_transport_special_hull hBase49 l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨hTagCapacity.1, ?_⟩)
  rw [← sub_add_sub_cancel _ (inducedMap S)]
  exact add_mem (complex_lie_span_mono bot_le hFirstIndexCard.2) (complex_lie_span_mono le_sup_right h₀.2)
theorem exists_weight_encoding_dot_self (r : ℕ) : ∃ normSq8 : UpperIndex r → ℕ, normSq8 none = 0 ∧ ∀ o, (normSq8 o : ℚ) = pairIndicator o ⬝ᵥ pairIndicator o ∧ normSq8 o ≤ r ∧ (o ≠ none → 0 < normSq8 o) := by
  refine ⟨fun o => o.elim 0 fun p => (Finset.univ.filter fun j => j = p.1.1 ∨ j = p.1.2).card, rfl, ?_⟩
  rintro (_ | p)
  · simp [pairIndicator, dotProduct]
  refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp), fun _ => Finset.card_pos.2 ⟨p.1.1, by simp⟩⟩
  simp only [Option.elim, pairIndicator, dotProduct, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
end MixedShimura2.Special2.OrbitCountingAndSpecialization
