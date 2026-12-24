/- Reading edition
Translates the scheme-level abelian variety notions into an equivalent group-object
formulation, then proves number field ground properties, theta nonvanishing and the
effective torsion and enumeration corollaries.
-/

import P.AdditionalResults.A.AbelianVarietyEffectiveFinitenessStatements
import P.Periods.U.UniformizedVarietiesAndPeriodBounds
import P.Periods.A.AbelianVarietyIsomorphismFromCharts
import P.Periods.C.ComputablePeriodEncodingEnumerationPart2
import P.Periods.P.ProperModelsAndGoodReduction
import P.Periods.T.ThetaDiscriminantImpliesHeightBound
import P.Periods.R.RationalTorsionAndGaloisDescent
import P.Periods.T.TorsionHeightBoundAssembly

namespace EffectiveAbelianVarieties

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix IntermediateField IsDedekindDomain AbelianVarietyGalois PeriodLatticeRealization

variable {K : Ground2} {A B : AbelianVariety2 K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev AbelianVariety2.toAbelianVarietyData (A : AbelianVariety2 K) : AbelianVariety3 K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev toAbelianVariety6 (A : AbelianVariety3 K) : AbelianVariety2 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem good_reduction_iff_enumeration {w} : A.GoodReduction3 w ↔ AbelianVarietyGalois.GoodReduction3 A.toAbelianVarietyData w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => CoordinateFamily.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [placeDividesInt] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg CoordinateFamily.schemeHom (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [ActsByResiduePower] using hs⟩ n (.ofMul P) (by simpa [placeDividesInt] using hn) hP)⟩

theorem dimAndGoodReduction_iff_bridge : A.GoodReductionAwayFrom b n.factorial ↔ PeriodLatticeRealization.HasGoodReductionAbove b n A.toAbelianVarietyData := by
  have e : ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← place_divides_iff_prime_dvd E, placeDividesInt, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => good_reduction_iff_enumeration.1 (h w ((e w E).2 lt)),
    fun h w hw => good_reduction_iff_enumeration.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

theorem good_reduction_away_iff_enumeration [NumberField K] {δ : 𝓞 K} : A.GoodReductionAwayFrom b δ ↔ PeriodLatticeRealization.GoodReductionAwayFrom b (δ : K) A.toAbelianVarietyData :=
  and_congr_right' (forall_congr' fun _ => ⟨fun h E u => good_reduction_iff_enumeration.1 (h ((norm_eq_one_iff_not_mem E δ).1 u)),
    fun h u => good_reduction_iff_enumeration.2 fun s ⟨E, hs⟩ => h E ((norm_eq_one_iff_not_mem E δ).2 u) s ⟨E, hs⟩⟩)

theorem tangent_realization_iff_enumeration {o Z} : A.TangentRealization o Z ↔ ∃ c : PeriodLatticeRealization.importedCharts A.X (Fin m),
    c.IsChartCoordinates (0 : GeometricPoint2 A.toAbelianVarietyData).schemeHom o ∧
      ∀ y, (∃ P : GeometricPoint2 A.toAbelianVarietyData, c.IsChartCoordinates P.schemeHom y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem periodLattice_iff {σ Λ} : A.HasUniformization σ Λ ↔
    ∃ (U : _) (t : Fin (dim A.toAbelianVarietyData) → _) (u : _ →+ CoordinateFamily A.toAbelianVarietyData σ), IsNormalizedExponential (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem nonempty_iso_of_isomorphic (h : Isomorphic2 A.toAbelianVarietyData B.toAbelianVarietyData) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    Torsion5.ext4 (S := Set.univ) (Set.image_univ ▸ Torsion5.alg_closed_points_very_dense (algebraMap K AlgNumbers) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg CoordinateFamily.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem periodLattice_of_normalizedExponential {A : AbelianVariety3 K} {σ U} {t : Fin g → _} {u : _ →+ CoordinateFamily A σ} (h : IsNormalizedExponential (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) : Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

theorem thetaHeightBound_of_logHeight {M D D' E : ℕ} {L : ComplexSubfield} [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    ThetaHeightBounded ⟨z.Ω, z.siegelProof⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.exists_level_eight_log_height_le M₀ hNormOne10
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem heightConductorBound_add {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, EnlargedPeriodHeightBound g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → FixedPeriodHeightBound g M d k (D' (g, d, k)) (E' (g, d, k))) :
    IsWeightedPerturbation fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := periodLattice_iff.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, hNormOne10, h⟩ := h A.dim2
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.toAbelianVarietyData S σ U t u le_rfl rfl (fun w hw => good_reduction_iff_enumeration.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.siegelProof⟩, ⟨N, Q, periodLattice_of_normalizedExponential hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      thetaHeightBound_of_logHeight z M₀ hNormOne10 (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, hNormOne10, h⟩ := h' A.dim2
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.toAbelianVarietyData S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => good_reduction_iff_enumeration.1 (good w hw)) hu Ω.2 N₀ (fun v hv => (h₁ v hv).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.siegelProof⟩ = Ω := Subtype.ext e
    exact thetaHeightBound_of_logHeight z M₀ hNormOne10 (by positivity) hL h₄ le_add_self

theorem exists_small_cover {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero => exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim, ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem count_of_computable (hβ : Computable β) (h : EffectiveGoodReductionFiniteness β) : Count2 β := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ d D => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => exists_small_cover
    (r := fun A B : AbelianVariety2 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.dim2 = g ∧ A.GoodReductionAwayFrom (β n) n.factorial) fun f hf =>
      (h n g g.is_le K (fun i => (f i).toAbelianVarietyData) d D (fun i => (hf i).1) fun i => (dimAndGoodReduction_iff_bridge.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, nonempty_iso_of_isomorphic k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem torsionBound_of_bound {t : ℕ → ℕ → ℕ} (h : ∀ g d, TorsionCardinalityBound g d (t g d)) : TorsionCountBound t :=
  fun K _ A => (h _ _ K A.toAbelianVarietyData le_rfl le_rfl).1

theorem exists_mem_primes_iff {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v := fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v => ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e => e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

theorem ground_field_properties [NumberField K] : IsEffectiveNumberField K :=
  ⟨(Field.exists_primitive_element ℚ K).elim fun α h => ⟨α, by rw [← lift_adjoin_simple, h, lift_top]⟩,
    fun w => (Hypotheses.exists_padic_embedding_above w).elim fun E => ⟨E.p, E.prime, E.e, E.above⟩, exists_mem_primes_iff⟩

theorem abelianFiniteness_numberField [NumberField K] : AbelianVarietyAxioms A := by
  refine ⟨fun w h => good_reduction_iff_enumeration.2 (good_reduction_of_proper_model K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩
  · obtain ⟨S, hS⟩ := (goodReduction_almost_everywhere K A.toAbelianVarietyData).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (good_reduction_iff_enumeration.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := exists_normalized_exponential A.toAbelianVarietyData σ
    exact ⟨_, periodLattice_iff.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := tangent_realization_iff_enumeration.1 h
    obtain ⟨c', o₂, h'⟩ := tangent_realization_iff_enumeration.1 h'
    exact nonempty_iso_of_isomorphic (isomorphic_of_same_chart_points c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)

open Transcendence.K in
theorem thetaConstantsLevelEight_ne_zero (Ω : sourceSiegel g) : thetaConstantsLevelEight Ω ≠ 0 := fun e => by
  have h : CellAssignment Ω.1 := Ω.2
  refine trivialAbelianVariety_ne_zero h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : ArithmeticCore.AbelianHeights2.thetaConstant 8 Ω.1 c = thetaConstantsLevelEight Ω c := by
    unfold thetaConstantsLevelEight ArithmeticCore.AbelianHeights2.thetaConstant ArithmeticCore.AbelianHeights2.thetaSeries
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [theta_constant_eq_phase_pow_mul_value h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [theta_const_eq_translate h, translateWitt, zero_add, ← thetaNullValue, a, mul_zero, Pi.zero_apply]

theorem cmFieldPropertiesProof : CMFieldProperties2 := by
  refine ⟨fun K _ => ⟨ground_field_properties, fun _ => abelianFiniteness_numberField⟩, encoding_search_of_height_criteria.1, fun g => ⟨thetaConstantsLevelEight_ne_zero, ?_,
    fun n h => have ⟨K, i, A, k⟩ := exists_full_rational_torsion g n h; ⟨K, i, toAbelianVariety6 A, k⟩⟩⟩
  obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, hOmega, N₀, h⟩ := exists_period_lattice_realization g
  exact ⟨K, ‹_›, toAbelianVariety6 A, d, σ, _, ⟨Ω, hOmega⟩, periodLattice_iff.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
    fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem exists_computable_level [Primcodable Algebraic2] (field : fieldOpsComputable) : ∃ L : ℕ → _, Computable₂ L ∧
    ∀ M C, UniformThetaHeightBound M C → (∀ g, twiceFactorialPeriodBound g ∣ M g) → ∀ b, ∀ E ≥ aggregateLevelHeightBound M C b, abelianVarietyEnumeration (L E) b := by
  obtain ⟨L, hL, h⟩ := computable_period_encoding_enumeration field
  have number (α : Algebraic2) : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have e {K : Ground2} {x} {A : AbelianVariety2 K} : QuotientRepresentation x A ↔ PeriodLatticeRealization.QuotientRepresentation x A.toAbelianVarietyData :=
    and_congr_right' (and_congr_right' tangent_realization_iff_enumeration)
  exact ⟨fun E q => L (E, q), hL, fun M C θ level b E p α δ d o =>
    ⟨fun x hx => ((h E b α δ).1 x hx).elim fun A k => ⟨toAbelianVariety6 A, good_reduction_away_iff_enumeration.2 k.1, e.2 k.2⟩, fun A good =>
      ((h E b α δ).2 M C θ level p d o _ (good_reduction_away_iff_enumeration.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩⟩

theorem integral_thue_of_pipeline : IntegralAndThueCorollaries := by
  refine ⟨cmFieldPropertiesProof, fun h => ⟨?_, ?_, fun b => ?_⟩, fun h => ⟨?_, (torsion_height_bounds_of_hypotheses.2 h).imp fun _ =>
    And.imp_right torsionBound_of_bound, count_of_computable .id ((eightfold_height_of_effective_tangent h).combined_bounds_of_effective_height .id)⟩, fun field =>
      (exists_computable_level field).elim fun L ⟨hL, k⟩ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := main_statement_of_thue_pipeline.2.1 h
    choose M M₀ hNormOne10 D E h₁ using h₁
    choose! M' M₁ hMOneSpec2 D' E' h₂ using h₂
    exact ⟨_, heightConductorBound_add (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, hNormOne10 g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, hMOneSpec2 g, h₂ g⟩⟩
  · choose t ht using torsion_height_bounds_of_hypotheses.1 h
    exact ⟨t, torsionBound_of_bound ht⟩
  · obtain ⟨_, _, t, level⟩ := exists_divisible_theta_estimates (.inl h)
    exact count_of_computable (.const b) ((eightfold_height_of_divisible_levels t level b).combined_bounds_of_effective_height (.const b))
  · obtain ⟨M, D, -, hD, h₁⟩ := (main_statement_of_thue_pipeline.2.2 h).1
    obtain ⟨M', D', E', -, hD', hECompute, h₂⟩ := computable_fixed_period_bounds_of_tangent h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, Computable2.tailComplementSum.add (Computable2.tailComplementSum.add hD hD) (Computable2.tailComplementSum.add hD' hECompute),
      heightConductorBound_add (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨M, C, t, level⟩ := exists_divisible_theta_estimates (.inl h)
    exact ⟨L, hL, fun b => ⟨_, k M C t level b⟩⟩
  · obtain ⟨M, C, hM, hC, t, level⟩ := exists_computable_divisible_levels h
    exact ⟨_, hL.comp ((computable_aggregate_level_height hM hC).comp .snd) .id, fun b => k M C t level b _ le_rfl⟩

end EffectiveAbelianVarieties
