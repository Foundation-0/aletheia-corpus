/- Reading edition
Encodes compatibility through joint polynomial factorizations and uses bounded
representatives to replace a fiber polynomial while preserving the prescribed stabilizer
and transitivity.
-/

import P.SpecialPoints.H.HomogeneousFiberModelStatements
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.T.ThetaSetupBoundCalculus
import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.PureShimura.A.AutomorphicFormsAndChartDerivations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ThetaEval.ProjectiveImageBounds
open PureShimura2 PureShimuraBounds2.K MvPolynomial PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModelValuationsAndHeights.K Function
open Closure3 (natSmulCancels)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
section
variable {κ μ : Type} [Fintype μ] {N j d : ℕ} {Φ : MvPolynomial (κ ⊕ Option μ) ℂ} {x : κ → ℂ} {u : Fin N → μ → ℂ}
theorem scaled_factorization_smul (h : HasWeightedFiberFactorization Φ j x u) {s : ℂ} (s0 : s ≠ 0) : HasWeightedFiberFactorization Φ j (s • x) (s ^ j • u) := fun t t0 => by
  rw [smul_smul, smul_smul, ← mul_pow]; exact h _ (mul_ne_zero t0 s0)
theorem factorization_of_scaled_factorization (h : HasWeightedFiberFactorization Φ j x u) : pairConsistencyIndicator Φ x u := by simpa using h 1 one_ne_zero
theorem injective_smul_of_ne_zero (h : Injective u) {s : ℂ} (s0 : s ≠ 0) : Injective (s • u) := (smul_right_injective _ s0).comp h
variable [Fintype κ] [DecidableEq κ] [DecidableEq μ]
def unitMonomialSupport (p : (polynomialGrowthLiftSubring (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ)) : Prop := pairConsistencyIndicator (normalize_permutation_endpoints p.1) p.2.1 p.2.2
def HasDistinctWeightedFibers (Y : (κ → ℂ) → Prop) (j N : ℕ) (c : polynomialGrowthLiftSubring (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ x, Y x → ∃ u : Fin N → μ → ℂ, (∀ q q', u q = u q' → q = q') ∧ ∀ s : ℂ, s ≠ 0 → unitMonomialSupport (c, s • x, s ^ j • u)
def hCoeffIdentity (Y : (κ → ℂ) → Prop) (j N : ℕ) (p : (polynomialGrowthLiftSubring (κ ⊕ Option μ) d → ℂ) × (polynomialGrowthLiftSubring (κ ⊕ Option μ) d → ℂ)) : Prop :=
  ∃ c : polynomialGrowthLiftSubring (κ ⊕ Option (μ ⊕ μ)) d → ℂ, HasDistinctWeightedFibers Y j N c ∧ ∀ x, Y x → ∀ w : Fin N → μ ⊕ μ → ℂ, unitMonomialSupport (c, x, w) →
    unitMonomialSupport (p.1, x, fun q a => w q (.inl a)) ∧ unitMonomialSupport (p.2, x, fun q a => w q (.inr a))
variable (s : Sc) [CompatibleData complexEquality s] [levelPowerOperator s (Fintype.card κ) 2] [levelPowerOperator s d 2] [levelPowerOperator s N 2]
theorem factorization_predicate_bound [levelPowerOperator s (Fintype.card μ) 3] : coeffBound2 (s.affineLineGrading 40) (unitMonomialSupport (κ := κ) (μ := μ) (N := N) (d := d)) := by
  have k : coeffBound2 (s.affineLineGrading 40) fun p : (polynomialGrowthLiftSubring (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ) => ∀ T : Option μ → ℂ,
      eval (Sum.elim p.2.1 T) (normalize_permutation_endpoints p.1) = ∏ q, (T none - ∑ a, T (some a) * p.2.2 q a) := predicate_bound_at_level s 40
  intro _ p _ p' e h t₀ t
  exact k () p () p' e (fun T => (congrArg (fun z => eval (Sum.elim p.2.1 z) (normalize_permutation_endpoints p.1)) (funext fun o => by cases o <;> rfl)).trans
    (h (T none) fun a => T (some a))) fun o => o.elim t₀ t
variable {Y : (κ → ℂ) → Prop} (h : coeffBound2 (s.affineLineGrading 0) Y) [levelPowerOperator s j 2]
include h
theorem distinct_fiber_predicate_bound [levelPowerOperator s (Fintype.card μ) 3] : coeffBound2 (s.affineLineGrading 50) (HasDistinctWeightedFibers (μ := μ) (d := d) Y j N) := by
  have := (IsBoundedDefinable.of_dist_le2 (s := s) h).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := s) (factorization_predicate_bound (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold HasDistinctWeightedFibers
  exact predicate_bound_at_level s 50
theorem joint_factorization_predicate_bound [n : levelPowerOperator s (Fintype.card μ) 2] : coeffBound2 (s.affineLineGrading 60) (hCoeffIdentity (μ := μ) (d := d) Y j N) := by
  have := (IsBoundedDefinable.of_dist_le2 (s := s) h).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := s) (distinct_fiber_predicate_bound (μ := μ ⊕ μ) (N := N) (j := j) (d := d) s h)).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := s) (factorization_predicate_bound (κ := κ) (μ := μ ⊕ μ) (N := N) (d := d) s)).comp
  have : levelPowerOperator s (Fintype.card μ) 3 := ⟨n.le.trans s.up⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := s) (factorization_predicate_bound (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold hCoeffIdentity
  exact predicate_bound_at_level s 60
end
variable {D : Datum2} {M k N b : ℕ} {μ : Type} {u : Vec2 D.n ℝ → Fin N → μ → ℂ} {γ : IntGL D.n} (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance)
include cn
theorem fiber_action_iff_eq_of_injective (g : γ ∈ D.level2 M) (i : Injective (u D.y₀)) {q a : Fin N} (h : SingleStepContraction D k u γ q a) (q' : Fin N) : SingleStepContraction D k u γ q q' ↔ a = q' :=
  ⟨fun e => i (smul_right_injective _ (pow_ne_zero k (finite_coord_valuations_below_one cn (isAut_of_mem_congruence g) base_point_mem_domain).1) ((h _ base_point_mem_domain).symm.trans (e _ base_point_mem_domain))), fun e => e ▸ h⟩
theorem permutation_action_of_generators (ge : congruenceGeneration D M b) (h : ∀ γ ∈ D.level2 M, CellAssignment b γ → ∃ e : Equiv.Perm (Fin N), ∀ q, SingleStepContraction D k u γ q (e q)) (g : γ ∈ D.level2 M) :
    ∃ e : Equiv.Perm (Fin N), ∀ q, SingleStepContraction D k u γ q (e q) :=
  (Subgroup.closure_induction'' (p := fun γ _ => γ ∈ D.level2 M ∧ ∃ e : Equiv.Perm (Fin N), ∀ q, SingleStepContraction D k u γ q (e q))
    (fun x m => ⟨m.1, h x m.1 m.2⟩) (fun x m => ⟨inv_mem m.1, h _ (inv_mem m.1) fun i j => (m.2 i j).symm⟩)
    ⟨one_mem _, .refl _, fun q y m => by rw [arithmeticAction_one_apply, show EntrywiseAnalyticAt.domainActionMatrix D 1 = 1 from L.cast_integral_matrix_one, matrixPointMap_one cn m, one_pow, one_smul]; rfl⟩
    (fun x z _ _ ⟨a, e, p⟩ ⟨a', e', p'⟩ => ⟨mul_mem a a', e.trans e', fun q y m => by
      rw [arithmeticAction_mul_apply, p q _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence a') m), p' _ y m, smul_smul, ← mul_pow, action_mul6, (finite_coord_valuations_below_one cn (isAut_of_mem_congruence a') m).2.1]; rfl⟩) (ge.1 g)).2

omit cn
theorem exists_bounded_joint_factorization (exists_common_evaluation_basis2 : BoundedRelatedRepresentativeProperty) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (exists_model_with_given_periods : ScaleAtLeast65536 b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (complex_invariant_of_bounded_image : coeffBound2 b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → polynomialGrowthLiftSubring (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, HasDistinctWeightedFibers Y j N (a i)) →
      ∃ i l, i ≠ l ∧ hCoeffIdentity Y j N (a i, a l)) {a : polynomialGrowthLiftSubring (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : HasDistinctWeightedFibers Y j N a) :
    ∃ a', HasDistinctWeightedFibers Y j N a' ∧ productCoeff (A 20 b) (normalize_permutation_endpoints a') ∧ (hCoeffIdentity Y j N (a, a') ∨ hCoeffIdentity Y j N (a', a)) := by
  have e0 : (hFrame7 exists_model_with_given_periods).affineLineGrading 0 = b := rfl
  have nn : ∀ a i, a ≤ b → levelPowerOperator (hFrame7 exists_model_with_given_periods) a i := fun a i h => ⟨(h.trans e0.ge).trans (hFrame7 exists_model_with_given_periods).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : levelPowerOperator (hFrame7 exists_model_with_given_periods) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨le_affineLineGrading_of_le _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : levelPowerOperator (hFrame7 exists_model_with_given_periods) c 9 := ⟨t1.trans (le_affineLineGrading_of_le _ _ _)⟩
  have l1 : Fintype.card (polynomialGrowthLiftSubring (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := le_ack_six_of_scale_bound exists_model_with_given_periods _
  have hFactorialLe : N.factorial ^ c ≤ A 1 b := le_ack_six_of_scale_bound exists_model_with_given_periods _
  have hCardLe : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := le_ack_six_of_scale_bound exists_model_with_given_periods _
  have d0 : coeffBound2 ((hFrame7 exists_model_with_given_periods).affineLineGrading 0) Y := P.predicate_bound_mono complex_invariant_of_bounded_image e0.ge
  have d2 := P.predicate_bound_mono (joint_factorization_predicate_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (hFrame7 exists_model_with_given_periods) d0) (double_ack_level_le_ack_six exists_model_with_given_periods 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.predicate_bound_mono (distinct_fiber_predicate_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (hFrame7 exists_model_with_given_periods) d0) (double_ack_level_le_ack_six exists_model_with_given_periods 50)
  obtain ⟨a', p, q, e⟩ := exists_common_evaluation_basis2 _ (A 1 b) _ (HasDistinctWeightedFibers Y j N) (hCoeffIdentity Y j N) (exists_model_with_given_periods.trans (P.le_ack_iterate2 1 b)) l1 hFactorialLe d1 d2 h a g
  exact ⟨a', p, polynomial_bound_of_coeff_bounds (fun i => AlgebraicHeight.alg_bound_mono (q (i, ())) ((ThetaCoordinateBounds.ack_iterate_comp 9 1 b).trans_le (ThetaCoordinateBounds.ack_iterate_mono_index2 (by omega) b))) (hCardLe.trans (ThetaCoordinateBounds.ack_iterate_mono_index2 (by omega) b)), e⟩
variable {r j d m : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} {ν : Type} [Fintype ν] [DecidableEq ν] (W : HasLocalProductExpansion.LaurentPoly D M θ k)
theorem theta_mem_projective_cone {y} (hy : y ∈ D.X) : θ y ∈ natSmulCancels D.X θ := ⟨y, hy, 1, one_ne_zero, (one_smul _ _).symm⟩
include W
theorem exists_fiber_polynomial_of_injective_family (sym : AuxiliaryPolynomialExistence4) {v : _ → Fin N → ν → ℂ} (s : TaggedSlotIndex D M (k * j) v) (i : ∀ y ∈ D.X, Injective (v y)) :
    ∃ c : polynomialGrowthLiftSubring (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ, HasDistinctWeightedFibers (· ∈ natSmulCancels D.X θ) j N c ∧ ∀ y ∈ D.X, HasWeightedFiberFactorization (normalize_permutation_endpoints c) j (θ y) (v y) := by
  obtain ⟨Φ, d, h⟩ := sym D M k _ _ θ j N v W s
  obtain ⟨c, rfl⟩ : ∃ c : polynomialGrowthLiftSubring _ (N * (j + 1)) → ℂ, normalize_permutation_endpoints c = Φ := ⟨_, polynomial_of_coeffs_eq_self2 d⟩
  refine ⟨c, ?_, h⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩
  exact ⟨_, fun _ _ e => injective_smul_of_ne_zero (i y hy) (pow_ne_zero j t0) e, fun s s0 => scaled_factorization_smul (h y hy) t0 s s0⟩
variable (compatible_family_of_fiber_data : EquivariantFiberLiftExists) (n0 : ∀ y ∈ D.X, θ y ≠ 0)
include compatible_family_of_fiber_data n0
theorem exists_injective_family_of_distinct_fibers {c : polynomialGrowthLiftSubring (Fin r ⊕ Option ν) d → ℂ} (h : HasDistinctWeightedFibers (· ∈ natSmulCancels D.X θ) j N c) :
    ∃ v : _ → Fin N → ν → ℂ, TaggedSlotIndex D M (k * j) v ∧ (∀ y ∈ D.X, Injective (v y)) ∧ Corresponds (normalize_permutation_endpoints c) D v θ j :=
  compatible_family_of_fiber_data D M k _ _ θ j N (normalize_permutation_endpoints c) (fun i => mul_one k ▸ (W.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩) fun y hy =>
    ⟨n0 y hy, (h _ (theta_mem_projective_cone hy)).imp fun _ a => ⟨fun _ _ => a.1 _ _, a.2⟩⟩
variable (pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, pairConsistencyIndicator Φ x u → Injective u →
  ∀ u', pairConsistencyIndicator Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e)
include cn pm
theorem exists_pair_joint_factorization (sym : AuxiliaryPolynomialExistence4) (ge : congruenceGeneration D M b) {T : Finset (IntGL D.n)} (t2 : ∀ g, g ∈ T ↔ CellAssignment b g)
    (a : Fin (N.factorial ^ T.card + 1) → polynomialGrowthLiftSubring (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ) (ha : ∀ i, HasDistinctWeightedFibers (· ∈ natSmulCancels D.X θ) j N (a i)) :
    ∃ i l, i ≠ l ∧ hCoeffIdentity (· ∈ natSmulCancels D.X θ) j N (a i, a l) := by
  choose v v1 v2 v3 using fun i => exists_injective_family_of_distinct_fibers W compatible_family_of_fiber_data n0 (ha i)
  choose! e he using fun i => (v1 i).2
  obtain ⟨i, i', ne, q⟩ : ∃ i i', i ≠ i' ∧ (fun γ : T => e i γ) = fun γ : T => e i' γ := by
    classical exact Fintype.exists_ne_map_eq_of_card_lt _ (by simp [Fintype.card_perm])
  have hInjective : ∀ y ∈ D.X, Injective fun q => Sum.elim (v i y q) (v i' y q) := fun y hy _ _ h => v2 i y hy (funext fun a => congrFun h (.inl a))
  obtain ⟨c, g, p⟩ := exists_fiber_polynomial_of_injective_family W sym (v := fun y q => Sum.elim (v i y q) (v i' y q)) ⟨fun q => Sum.rec ((v1 i).1 q) ((v1 i').1 q), fun γ =>
    permutation_action_of_generators cn ge fun γ g s => ⟨e i γ, fun t y hy => by
      have := he i' γ g t y hy
      rw [← show e i γ = e i' γ from congrFun q ⟨γ, (t2 γ).2 s⟩] at this
      exact funext (Sum.rec (congrFun (he i γ g t y hy)) (congrFun this))⟩⟩ hInjective
  refine ⟨i, i', ne, c, g, ?_⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩ w h
  have z := pow_ne_zero j t0
  obtain ⟨f, rfl⟩ := (pm (p y hy t t0) (injective_smul_of_ne_zero (hInjective y hy) z) w).1 h
  exact ⟨(pm ((v3 i).1 y hy t t0) (injective_smul_of_ne_zero (v2 i y hy) z) _).2 ⟨f, rfl⟩, (pm ((v3 i').1 y hy t t0) (injective_smul_of_ne_zero (v2 i' y hy) z) _).2 ⟨f, rfl⟩⟩
theorem fin (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) {u : _ → Fin N → Fin m → ℂ} {Γ o} (intCast_mulVec_eq : ApproximableFamily D M (k * j) u Γ o) {Φ₀ Φ} (p₀ : ∀ y ∈ D.X, HasWeightedFiberFactorization Φ₀ j (θ y) (u y))
    (gc : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ pairConsistencyIndicator Φ (θ y) v) (g g' : Fin m → ν) {c : polynomialGrowthLiftSubring (Fin r ⊕ Option ν) d → ℂ}
    (gc' : HasDistinctWeightedFibers (· ∈ natSmulCancels D.X θ) j N c) (h : ∀ x ∈ natSmulCancels D.X θ, ∀ w : Fin N → ν → ℂ, pairConsistencyIndicator (normalize_permutation_endpoints c) x w →
      pairConsistencyIndicator Φ₀ x (fun q => w q ∘ g) ∧ pairConsistencyIndicator Φ x fun q => w q ∘ g') : ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', ApproximableFamily D M (k * j) u' Γ o' ∧ Corresponds Φ D u' θ j := by
  obtain ⟨sh, inj, le, st, tr⟩ := intCast_mulVec_eq
  obtain ⟨β, hβ⟩ := (monoElt D).1
  obtain ⟨cd, ch⟩ := ModelValuationsAndHeights.K.ex monoElt hβ
  obtain ⟨w, ⟨hWidthBound, hGeodesicDist⟩, -, ternaryWeights, C, hScaleLe⟩ := exists_injective_family_of_distinct_fibers W compatible_family_of_fiber_data n0 gc'
  obtain ⟨y₀, m₀, modelPoint⟩ := ch.modelPoint (fun (p : Fin N × Fin N × Fin m) y => w y p.1 (g p.2.2) - u y p.2.1 p.2.2) fun p =>
    (holomorphicAtIdentitySubalgebra D).sub_mem (hWidthBound _ _).1 (sh.1 _ _).1
  obtain ⟨f, hf⟩ := (pm (factorization_of_scaled_factorization (p₀ y₀ m₀)) (inj y₀ m₀) _).1 (h _ (theta_mem_projective_cone m₀) _ (factorization_of_scaled_factorization (ternaryWeights y₀ m₀))).1
  replace hf : ∀ y ∈ D.X, ∀ q, u y (f q) = w y q ∘ g := fun y hy q => funext fun a =>
    (sub_eq_zero.1 (modelPoint (q, f q, a) (sub_eq_zero.2 (congrFun (congrFun hf q) a)) y hy)).symm
  have i' : ∀ y ∈ D.X, Injective fun q => w y q ∘ g' := fun y hy => by
    obtain ⟨v, a1, a2⟩ := gc y hy
    obtain ⟨f', a3⟩ := (pm a2 a1 _).1 (h _ (theta_mem_projective_cone hy) _ (factorization_of_scaled_factorization (ternaryWeights y hy))).2
    rw [a3]
    exact a1.comp f'.injective
  have mv : ∀ {γ q q'}, SingleStepContraction D (k * j) w γ q q' → SingleStepContraction D (k * j) (fun y q => w y q ∘ g') γ q q' := fun p y hy => congrArg (· ∘ g') (p y hy)
  have key : ∀ γ ∈ D.level2 M, ∀ q q', SingleStepContraction D (k * j) u γ (f q) (f q') ↔ SingleStepContraction D (k * j) (fun y q => w y q ∘ g') γ q q' := fun γ a q q' => by
    obtain ⟨e, p⟩ := hGeodesicDist γ a
    have t : SingleStepContraction D (k * j) u γ (f q) (f (e q)) := fun y hy => by rw [hf y hy, hf _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence a) hy), p q y hy]; rfl
    exact (fiber_action_iff_eq_of_injective cn a (inj _ base_point_mem_domain) t _).trans (f.injective.eq_iff.trans (fiber_action_iff_eq_of_injective cn a (i' _ base_point_mem_domain) (mv (p q)) _).symm)
  obtain ⟨o, rfl⟩ := f.surjective o
  refine ⟨fun y q => w y q ∘ g', o, ⟨⟨fun q a => hWidthBound q _, fun γ a => (hGeodesicDist γ a).imp fun _ p q => mv (p q)⟩, i', le,
    fun γ a => (st γ a).trans (key γ a _ _), fun q => (tr (f q)).imp fun γ p => ⟨p.1, (key γ p.1 _ _).1 p.2⟩⟩,
    fun y hy t t0 => (h _ ⟨y, hy, t, t0, rfl⟩ _ (ternaryWeights y hy t t0)).2, C, fun y hy => le_trans ?_ (hScaleLe y hy)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => (pi_norm_comp_le _ _).trans (norm_le_pi_norm _ q)
attribute [local irreducible] normalize_permutation_endpoints A
theorem transfer_family_of_joint_factorization (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) {u : _ → Fin N → Fin m → ℂ} {Γ o} (intCast_mulVec_eq : ApproximableFamily D M (k * j) u Γ o) {c₀ c : polynomialGrowthLiftSubring (Fin r ⊕ Option (Fin m)) d → ℂ}
    (p₀ : ∀ y ∈ D.X, HasWeightedFiberFactorization (normalize_permutation_endpoints c₀) j (θ y) (u y)) (gc : HasDistinctWeightedFibers (· ∈ natSmulCancels D.X θ) j N c)
    (e : hCoeffIdentity (· ∈ natSmulCancels D.X θ) j N (c₀, c) ∨ hCoeffIdentity (· ∈ natSmulCancels D.X θ) j N (c, c₀)) :
    ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', ApproximableFamily D M (k * j) u' Γ o' ∧ Corresponds (normalize_permutation_endpoints c) D u' θ j := by
  have g : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ pairConsistencyIndicator (normalize_permutation_endpoints c) (θ y) v := fun y hy => by
    obtain ⟨v, a, a'⟩ := gc _ (theta_mem_projective_cone hy)
    exact ⟨v, fun _ _ => a _ _, factorization_of_scaled_factorization (j := j) fun s s0 => a' s s0⟩
  obtain ⟨c', a, h⟩ | ⟨c', a, h⟩ := e
  · exact fin cn W compatible_family_of_fiber_data n0 @pm monoElt intCast_mulVec_eq p₀ g Sum.inl Sum.inr (c := c') a fun x i w p => ⟨(h x i w p).1, (h x i w p).2⟩
  · exact fin cn W compatible_family_of_fiber_data n0 @pm monoElt intCast_mulVec_eq p₀ g Sum.inr Sum.inl (c := c') a fun x i w p => ⟨(h x i w p).2, (h x i w p).1⟩
theorem exists_bounded_fiber_polynomial (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (sym : AuxiliaryPolynomialExistence4) (exists_common_evaluation_basis2 : BoundedRelatedRepresentativeProperty) {u : _ → Fin N → Fin m → ℂ} {Γ o} (exists_model_with_given_periods : ScaleAtLeast65536 b) (l : D.n + r + j + N + m ≤ b)
    (ge : congruenceGeneration D M b) (complex_invariant_of_bounded_image : coeffBound2 b (· ∈ natSmulCancels D.X θ)) (intCast_mulVec_eq : ApproximableFamily D M (k * j) u Γ o) : ∃ (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ)
      (u' : _ → Fin N → Fin m → ℂ), ∃ o', productCoeff (A 20 b) Φ ∧ ApproximableFamily D M (k * j) u' Γ o' ∧ Corresponds Φ D u' θ j := by
  obtain ⟨c₀, g₀, p₀⟩ := exists_fiber_polynomial_of_injective_family W sym intCast_mulVec_eq.1 intCast_mulVec_eq.2.1
  obtain ⟨T, t1, t2⟩ := ThetaChartSetup.exists_finset_bounded_matrices D.n b
  have hFamily := exists_pair_joint_factorization (j := j) (ν := Fin m) cn W compatible_family_of_fiber_data n0 @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := exists_bounded_joint_factorization (Y := (· ∈ natSmulCancels D.X θ)) exists_common_evaluation_basis2 exists_model_with_given_periods l t1 complex_invariant_of_bounded_image hFamily g₀
  obtain ⟨u', o', h⟩ := transfer_family_of_joint_factorization cn W compatible_family_of_fiber_data n0 @pm monoElt intCast_mulVec_eq p₀ gc e
  exact ⟨normalize_permutation_endpoints c, u', o', al, h⟩
omit W n0 pm
theorem bounded_polynomial_data (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (sym : AuxiliaryPolynomialExistence4) (shiftDerivation : existsWeightZeroQuotient) (exists_common_evaluation_basis2 : BoundedRelatedRepresentativeProperty) : BoundedFiberPolynomialExists := by
  intro D M k r θ _ _ _ B W j N m u Γ o b
  exact exists_bounded_fiber_polynomial cn W compatible_family_of_fiber_data B.model.ne (fun h i => ((shiftDerivation _ _ _ _ _ _ h).2.1 i).2) monoElt sym exists_common_evaluation_basis2

end PureShimuraBounds2.ThetaEval.ProjectiveImageBounds
