/- Reading edition
Transfers smoothness and degree bounds through coordinate pullbacks, establishes initial
chain zero bounds, and derives closure rules for complex functions of bounded degree.
-/

import Mathlib
import P.AdditionalResults.T.TowerZeroBoundsForFunctionExtensions
import P.AdditionalResults.D.DifferentialControlForFibreMaps
import P.AdditionalResults.P.PfaffianCountingForStripCharts
import P.AdditionalResults.P.PfaffianCountingResults

set_option autoImplicit false

namespace GrowthBounds.RegularZeroBounds

open EffectiveZilberPink.K EffectiveZilberPink.K.ChartCalculus EffectiveZilberPink.K.AckermannDomination EffectiveZilberPink.K.AdjointBasics EffectiveZilberPink.K.FrameStability EffectiveZilberPink.K.StripCoordinates Set Module Function
open PfaffianCounting (hasGraphSizeBound W pull partialDeriv Condition HasBoundedPartials IsPfaffianChain)

variable {I κ : Type} {n d : ℕ} {L : List (hasGraphSizeBound I)}

theorem mem_block_pullback_iff {e : Fin n × I ↪ κ} {f : hasGraphSizeBound κ} : f ∈ wittAdditionPullback e L ↔ ∃ i, ∃ h ∈ L, pull (fun j => e (i, j)) h = f := by
  simp [wittAdditionPullback]

theorem degree_bound_block_pullback (e : Fin n × I ↪ κ) (i : Fin n) {f : hasGraphSizeBound I} (h : f ∈ W L ^ d) :
    ArithmeticCompatibleForms (listFrame (wittAdditionPullback e L)) d fun x => f (x ∘ fun j => e (i, j)) :=
  chart_fn_pullback (C := listFrame L) (D := listFrame (wittAdditionPullback e L)) _ (fun _ _ => trivial) (by
    rintro _ (⟨j, rfl⟩ | u)
    exacts [Or.inl ⟨e (i, j), rfl⟩, Or.inr (mem_block_pullback_iff.2 ⟨i, _, u, rfl⟩)]) (chart_fn_of_mem_span_pow d f h)

theorem mem_W_pow_of_subset {L' : List (hasGraphSizeBound I)} (h : ∀ u ∈ L, u ∈ L') {f : hasGraphSizeBound I} (hf : f ∈ W L ^ d) : f ∈ W L' ^ d :=
  mem_span_pow_of_chart_fn (mono18 (C := listFrame L) (C' := listFrame L') subset_rfl (union_subset_union_right _ h) (chart_fn_of_mem_span_pow d f hf))

theorem complex_degree_iff_linear_tests {f : ComplexFunction I} : ComplexDegreeBound L d f ↔ IsPolyMap (listFrame L) d f :=
  ⟨fun h => (poly_map_complex_iff_re_im d f).2 ⟨chart_fn_of_mem_span_pow d _ h.1, chart_fn_of_mem_span_pow d _ h.2⟩,
    fun h => ((poly_map_complex_iff_re_im d f).1 h).imp mem_span_pow_of_chart_fn mem_span_pow_of_chart_fn⟩

theorem complex_degree_block_pullback (e : Fin n × I ↪ κ) (i : Fin n) {f : ComplexFunction I} (h : ComplexDegreeBound L d f) :
    IsPolyMap (listFrame (wittAdditionPullback e L)) d fun x => f (x ∘ fun j => e (i, j)) := (poly_map_complex_iff_re_im d _).2 ⟨degree_bound_block_pullback e i h.1, degree_bound_block_pullback e i h.2⟩

variable [Fintype I] [Fintype κ]

theorem linear_map_degree_one (L : List (hasGraphSizeBound κ)) (l : (κ → ℝ) →L[ℝ] ℝ) : ArithmeticCompatibleForms (listFrame L) 1 l :=
  degree_bound_of_coord_bounds (C := listFrame L) (F := id) (fun i => .gen (Or.inl ⟨i, rfl⟩)) l

theorem smooth_chart_of_smooth_generators {L : List (hasGraphSizeBound κ)} (h : ∀ f ∈ L, Condition f) : IsCOneChart (listFrame L) := ⟨isOpen_univ, by
  rintro g (⟨i, rfl⟩ | hg)
  exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (h g hg 1).contDiffOn]⟩

theorem smooth_block_pullback (e : Fin n × I ↪ κ) (h : ∀ f ∈ L, Condition f) : ∀ f ∈ wittAdditionPullback e L, Condition f := fun f hf k => by
  obtain ⟨i, g, hg, rfl⟩ := mem_block_pullback_iff.1 hf
  exact (h g hg k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)

theorem fderiv_precomp_coords {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (I → ℝ) → V} (h : ContDiff ℝ 1 f) (ε : I → κ)
    (x ζ : κ → ℝ) : fderiv ℝ (fun x => f (x ∘ ε)) x ζ = fderiv ℝ f (x ∘ ε) (ζ ∘ ε) := by
  rw [HasFDerivAt.fderiv (f := fun x => f (x ∘ ε)) ((h.differentiable one_ne_zero _).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun j => (.proj (ε j) : (κ → ℝ) →L[ℝ] ℝ)).hasFDerivAt)]
  rfl

variable [DecidableEq I] [DecidableEq κ]

theorem linear_map_eq_sum_single {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : (I → ℝ) →L[ℝ] V) (η : I → ℝ) :
    l η = ∑ k, η k • l (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' η]
  simp only [map_sum, map_smul]

theorem derivative_bound_block_pullback (e : Fin n × I ↪ κ) (h : HasBoundedPartials d L) : HasBoundedPartials d (wittAdditionPullback e L) := fun f hf =>
  ⟨smooth_block_pullback e (fun g hg => (h g hg).1) f hf, fun j => by
    obtain ⟨i, g, hg, rfl⟩ := mem_block_pullback_iff.1 hf
    exact mem_span_pow_of_chart_fn (.congr (fun x _ => (fderiv_precomp_coords ((h g hg).1 1) _ x _).trans (linear_map_eq_sum_single _ _))
      (chart_fn_finset_sum Finset.univ fun k => chart_fn_const_mul (degree_bound_block_pullback e i ((h g hg).2 k)) _))⟩

theorem identity_frame_of_derivative_bound (h : HasBoundedPartials d L) (h2 : 2 ≤ d) : AdmissibleFrame (listFrame L) d fun _ => ContinuousLinearMap.id ℝ _ := by
  refine ⟨smooth_chart_of_smooth_generators fun g hg => (h g hg).1, fun _ _ => bijective_id, ?_, ?_, fun x _ ζ u => ?_⟩
  · rintro _ (⟨i, rfl⟩ | hg) e
    · exact .congr (fun x _ => by rw [(hasFDerivAt_apply i x).fderiv]; rfl) (.mono d.zero_le (.const (e i)))
    · exact .congr (fun x _ => linear_map_eq_sum_single _ e) (chart_fn_finset_sum Finset.univ fun k => chart_fn_const_mul (chart_fn_of_mem_span_pow d _ ((h _ hg).2 k)) _)
  · obtain ⟨ρ, a, b⟩ := (mass_normalized_level_linear_chart (Y := I → ℝ) h2).boundedCoannihilator
    obtain ⟨f, u, v⟩ := chart_fn_pullback_exists (C := listFrame L) id 1 (by rintro _ ⟨l, rfl⟩; exact ⟨l, linear_map_degree_one L l, fun _ _ => rfl⟩) a
    exact ⟨ρ, .congr v (one_mul d ▸ u), b⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u
    exact ⟨_, Or.inl ⟨i, rfl⟩, by rw [(hasFDerivAt_apply i x).fderiv]; exact hi⟩

omit [DecidableEq κ] in
theorem weighted_simplex_iff_injective_fderiv {L : List (hasGraphSizeBound κ)} (hL : IsCOneChart (listFrame L)) {H : κ → hasGraphSizeBound κ} (h : ∀ i, ArithmeticCompatibleForms (listFrame L) d (H i)) (p : κ → ℝ) :
    PfaffianCounting.weightedSimplex H p ↔ Injective (fderiv ℝ (fun x i => H i x) p) := by
  rw [fderiv_pi fun i => differentiable_at_of_chart_fn hL (h i) (mem_univ p), injective_iff_map_eq_zero]
  exact forall_congr' fun ζ => imp_congr_left funext_iff.symm

theorem chart_zero_bound_of_tower_bound {c b S : ℕ} (h : TowerZeroBound L c b) (hL : ∀ f ∈ L, Condition f) (e : Fin n × I ↪ κ) (h1 : b ≤ S) (h2 : n ≤ S) :
    HasZeroCountBound (listFrame (wittAdditionPullback e L)) fun M => PfaffianCounting.slotDegree c (max M S) := by
  intro M V _ _ _ hM
  let g := (Module.finBasis ℝ V).equivFunL
  let φ := ((ContinuousLinearEquiv.refl ℝ (κ → ℝ)).prodCongr g).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ (Fin (finrank ℝ V)) fun _ => ℝ).symm
  have hEmbeddingAux := smooth_chart_of_smooth_generators (smooth_block_pullback (e.trans (Embedding.inl (β := Fin (finrank ℝ V)))) hL)
  refine subring_counting_of_local_diffeo φ 1 M _ hEmbeddingAux (isOpen_univ.prod isOpen_univ) (fun _ _ => trivial) φ.injective.injOn
    (fun y _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ fun V' _ _ _ F hF Z hZ => ?_
  · rintro _ (⟨_, ⟨i, rfl⟩ | u, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨.inl i, rfl⟩), fun _ _ => rfl⟩
    · obtain ⟨i, f, hf, rfl⟩ := mem_block_pullback_iff.1 u
      exact ⟨_, .gen (Or.inr (mem_block_pullback_iff.2 ⟨i, f, hf, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, linear_map_degree_one _ ((l.comp (.snd ℝ _ _)).comp φ.symm.toContinuousLinearMap), fun y _ =>
        congrArg (fun p : _ × V => l p.2) (φ.symm_apply_apply y).symm⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  obtain ⟨u⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (hZ z hz).2.2).finrank_eq.symm
  have pu := fun i => hF ((ContinuousLinearMap.proj (φ := fun _ => ℝ) i).comp u.toContinuousLinearMap)
  refine h _ n _ (max M S) (fun i x => u (F x) i) Z (le_max_of_le_right h1) (le_max_of_le_left (by simpa using hM))
    (le_max_of_le_right h2) (fun i => mem_span_pow_of_chart_fn ((pu i).mono (by omega))) fun p hp =>
      ⟨fun i => by rw [(hZ p hp).2.1, map_zero]; rfl, (weighted_simplex_iff_injective_fderiv hEmbeddingAux pu p).2 ?_⟩
  show Injective (fderiv ℝ (u ∘ F) p)
  rw [u.comp_fderiv]
  exact u.injective.comp (hZ p hp).2.2.1

theorem slot_degree_mono {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : PfaffianCounting.slotDegree a x ≤ PfaffianCounting.slotDegree b y := (PfaffianCounting.A.function_span_algebra.2.2 a b x y).2.1 h h'
theorem slot_degree_comp (a b x : ℕ) : PfaffianCounting.slotDegree a (PfaffianCounting.slotDegree b x) = PfaffianCounting.slotDegree (a + b) x := (PfaffianCounting.A.function_span_algebra.2.2 a b x x).1
theorem pow_four_le_two_pow {x : ℕ} (h : 16 ≤ x) : x ^ 4 ≤ 2 ^ x := (PfaffianCounting.A.function_span_algebra.2.2 0 0 x x).2.2 h

theorem initial_chain_zero_bound : InitialChainZeroBound := by
  intro I _ _ L b hb hl hL κ _ _ n e S H P h1 h2 h3 hH hP
  have a := pow_four_le_two_pow (hb.trans h1)
  have c : ∀ T : List (Fin n), IsPfaffianChain b (T.flatMap fun i => L.map (pull fun j => e (i, j))) := fun T => by
    induction T with
    | nil => trivial
    | cons i T ih => exact ((PfaffianCounting.A.function_span_algebra.1 κ _ b 0).2.2.2.2.2.2.1
        (((PfaffianCounting.A.function_span_algebra.1 I L b 0).2.2.2.2.2.2.1 hL).2.2.2 κ _)).2.2.1 _ ih
  have l : (wittAdditionPullback e L).length ≤ S * S := by simpa [wittAdditionPullback] using Nat.mul_le_mul h3 (hl.trans h1)
  have s : S * S + S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  exact (PfaffianCounting.AlgIndependence.conditional_height_results.1 κ (2 ^ S) (wittAdditionPullback e L) H P ⟨by omega, by omega, ((PfaffianCounting.A.function_span_algebra.1 κ _ b 0).2.2.2.2.2.2.1 (c _)).2.1 _
    (by omega)⟩ (fun i => mem_span_pow_mono _ (by omega) (hH i)) hP).trans_eq (slot_degree_comp 3 1 S)

theorem scheme_class_from_zero_bound : SchemeClassFromZeroBound := by
  intro I _ _ L c b hb hc hL h
  refine ⟨⟨fun {κ} _ _ S L₁ => b ≤ S ∧ Fintype.card κ ≤ S ∧ ∃ n ≤ S, ∃ e : Fin n × I ↪ κ, ∀ f, f ∈ L₁ ↔ f ∈ wittAdditionPullback e L,
    hc, ?_⟩, fun κ _ _ e S h1 h2 => ⟨h1, h2, 1, by omega, (Equiv.uniqueProd I (Fin 1)).toEmbedding.trans e,
      fun f => by simp [mem_block_pullback_iff]⟩⟩
  rintro κ _ _ S L₁ ⟨h1, h2, n, h3, e, he⟩
  refine ⟨by omega, h2, fun f hf => (derivative_bound_block_pullback e hL f ((he f).1 hf)).imp_right fun u j =>
    mem_span_pow_mono _ h1 (mem_W_pow_of_subset (fun g hg => (he g).2 hg) (u j)), fun S' u => ⟨by omega, by omega, n, by omega, e, he⟩,
    ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, n + n, by omega,
      (((finSumFinEquiv.symm.prodCongr (Equiv.refl I)).trans (Equiv.sumProdDistrib _ _ _)).toEmbedding.trans
        (e.sumMap e)).trans Embedding.some, fun f => ?_⟩,
    fun H P hH => h κ n e S H P h1 h2 h3 fun i => mem_W_pow_of_subset (fun g hg => (he g).1 hg) (hH i)⟩
  simp only [List.mem_append, List.mem_map, he, mem_block_pullback_iff]
  rw [finSumFinEquiv.surjective.exists, Sum.exists]
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  exact or_congr ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩
    ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩

theorem partial_linear_map_comp_complex (l : ℂ →L[ℝ] ℝ) {f : ComplexFunction I} (h : IsSmoothComplexFunction f) (j : I) : partialDeriv j (fun x => l (f x)) = fun x => l (complexPartial j f x) :=
  funext fun x => by
    rw [partialDeriv, HasFDerivAt.fderiv (f := fun x => l (f x))
      (l.hasFDerivAt.comp x ((h 1).differentiable (by simp) x).hasFDerivAt)]; rfl

theorem complex_degree_closure_rules : ComplexDegreeClosureRules := by
  intro I _ _ L D D' f f'
  have hConstBound : ∀ (d : ℕ) (z : ℂ), ComplexDegreeBound L d fun _ => z := fun d z => complex_degree_iff_linear_tests.2 fun l => .mono d.zero_le (.const _)
  have mono : ∀ {d d' g}, ComplexDegreeBound L d g → d ≤ d' → ComplexDegreeBound L d' g := fun h u => h.imp (mem_span_pow_mono L u) (mem_span_pow_mono L u)
  have add : ∀ {d g g'}, ComplexDegreeBound L d g → ComplexDegreeBound L d g' → ComplexDegreeBound L d (g + g') := fun h u => ⟨add_mem h.1 u.1, add_mem h.2 u.2⟩
  have mul : ∀ {d d' g g'}, ComplexDegreeBound L d g → ComplexDegreeBound L d' g' → ComplexDegreeBound L (d + d') (g * g') := fun h u =>
    complex_degree_iff_linear_tests.2 ((adjoint_pairs_proof _ _).2.2.2.2.2.2 _ _ _ _ (complex_degree_iff_linear_tests.1 h) (complex_degree_iff_linear_tests.1 u))
  refine ⟨hConstBound D, fun u hu => ⟨hu, zero_mem _⟩, fun h => ⟨mono h, add h, mul h, ?_, fun L' u => h.imp (mem_W_pow_of_subset u) (mem_W_pow_of_subset u),
    fun α hα => ?_⟩, fun ν F P hF hP => ?_, fun ν _ F => ?_⟩
  · rw [two_mul, pow_add, funext fun x => Complex.sq_norm (f x)]
    exact add_mem (Submodule.mul_mem_mul h.1 h.1) (Submodule.mul_mem_mul h.2 h.2)
  · have a := ((PfaffianCounting.A.function_span_algebra.1 I L α D).2.2.2.2.2.2.2 hα).1
    have s : IsSmoothComplexFunction f := fun k => Complex.equivRealProdCLM.comp_contDiff_iff.1 (((a _ h.1).1 k).prodMk ((a _ h.2).1 k))
    exact ⟨s, fun j => ⟨partial_linear_map_comp_complex Complex.reCLM s j ▸ (a _ h.1).2 j, partial_linear_map_comp_complex Complex.imCLM s j ▸ (a _ h.2).2 j⟩⟩
  · classical
    have hPowBound : ∀ a k, ComplexDegreeBound L (k * D) (F a ^ k) := fun a k => by
      induction k with
      | zero => exact hConstBound _ 1
      | succ k ih => rw [pow_succ, add_one_mul]; exact mul ih (hF a)
    have pr : ∀ (s : Finset ν) (m : ν →₀ ℕ), ComplexDegreeBound L ((∑ a ∈ s, m a) * D) (∏ a ∈ s, F a ^ m a) := fun s m => by
      induction s using Finset.induction_on with
      | empty => exact hConstBound _ 1
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, add_mul]; exact mul (hPowBound a _) ih
    rw [show (fun x => MvPolynomial.eval (fun a => F a x) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) *
      ∏ a ∈ m.support, F a ^ m a from funext fun x => by simp [MvPolynomial.eval_eq]]
    exact Finset.sum_induction _ _ (fun _ _ => add) (hConstBound _ 0) fun m hm => mono (mul (hConstBound 0 _) (pr _ m))
      ((zero_add _).le.trans (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hm).trans hP)))
  obtain ⟨L', hL⟩ : ∃ L' : List (hasGraphSizeBound I), ∀ g, g ∈ L' ↔ g ∈ L ∨ ∃ a, g = (fun x => (F a x).re) ∨ g = fun x => (F a x).im :=
    ⟨L ++ Finset.univ.toList.flatMap fun a => [fun x => (F a x).re, fun x => (F a x).im], fun g => by simp⟩
  have sub := fun u (h : u ∈ L) => (hL u).2 (Or.inl h)
  refine ⟨L', fun g => (hL g).1, sub, fun a => ⟨mem_span_pow_of_chart_fn (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inl rfl⟩)))),
    mem_span_pow_of_chart_fn (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inr rfl⟩))))⟩, fun h hF g hg => ?_⟩
  rcases (hL g).1 hg with u | ⟨a, rfl | rfl⟩
  · exact (h g u).imp_right fun v j => mem_W_pow_of_subset sub (v j)
  · exact ⟨fun k => Complex.reCLM.contDiff.comp ((hF a).1 k), fun j => (partial_linear_map_comp_complex Complex.reCLM (hF a).1 j).symm ▸ ((hF a).2 j).1⟩
  · exact ⟨fun k => Complex.imCLM.contDiff.comp ((hF a).1 k), fun j => (partial_linear_map_comp_complex Complex.imCLM (hF a).1 j).symm ▸ ((hF a).2 j).2⟩

end GrowthBounds.RegularZeroBounds
