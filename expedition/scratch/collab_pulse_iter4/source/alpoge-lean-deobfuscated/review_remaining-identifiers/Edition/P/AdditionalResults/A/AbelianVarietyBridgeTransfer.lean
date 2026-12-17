/- Reading edition
Transfers good reduction, chart encodings, period lattice realizations and isomorphisms
between two formalizations of abelian varieties, deducing the finiteness and enumeration
statements from the parallel development.
-/

import P.AdditionalResults.A.AbelianVarietyFinitenessStatements
import P.Periods.U.UniformizedVarietiesAndPeriodBounds
import P.Periods.C.ComputableAbelianVarietyEnumeration
import P.Periods.C.ConstantBoundConsequences
import P.Periods.A.AbelianVarietyIsomorphismFromCharts
import P.Periods.P.PeriodPresentationAssembly
import P.Periods.P.ProperModelsAndGoodReduction

namespace PeriodLatticeMain

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix AbelianVarietyGalois PeriodLatticeRealization

variable {K : Ground2} {A B : AbelianVariety2 K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev AbelianVariety2.toAbelianVarietyData (A : AbelianVariety2 K) : AbelianVariety3 K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev toAbelianVariety6 (A : AbelianVariety3 K) : AbelianVariety2 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem good_reduction_iff_enumeration {w} : A.GoodReduction3 w ↔ AbelianVarietyGalois.GoodReduction3 A.toAbelianVarietyData w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => CoordinateFamily.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [placeDividesInt] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg CoordinateFamily.schemeHom (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [ActsByResiduePower] using hs⟩ n (.ofMul P) (by simpa [placeDividesInt] using hn) hP)⟩

theorem dimAndGoodReduction_iff_bridge : A.HasGoodReductionAbove b n ↔ PeriodLatticeRealization.HasGoodReductionAbove b n A.toAbelianVarietyData := by
  have e : ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← place_divides_iff_prime_dvd E, placeDividesInt, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => good_reduction_iff_enumeration.1 (h w ((e w E).2 lt)),
    fun h w hw => good_reduction_iff_enumeration.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

theorem tangent_realization_iff_enumeration {o Z} : A.TangentRealization o Z ↔ ∃ c : PeriodLatticeRealization.importedCharts A.X (Fin m),
    c.IsChartCoordinates (0 : GeometricPoint2 A.toAbelianVarietyData).schemeHom o ∧
      ∀ y, (∃ P : GeometricPoint2 A.toAbelianVarietyData, c.IsChartCoordinates P.schemeHom y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem uniformization_iff {σ Λ} : A.IsAnalyticUniformization σ Λ ↔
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

theorem uniformizes_of_normalizedExponential {A : AbelianVariety3 K} {σ U} {t : Fin g → _} {u : _ →+ CoordinateFamily A σ} (h : IsNormalizedExponential (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) : Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

theorem thetaHeightBounded_of_logHeight_le {M D D' E : ℕ} {L : ComplexSubfield} [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    ThetaHeightBounded ⟨z.Ω, z.siegelProof⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.exists_level_eight_log_height_le M₀ hNormOne10
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem isWeightedPerturbation_sum {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, EnlargedPeriodHeightBound g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → FixedPeriodHeightBound g M d k (D' (g, d, k)) (E' (g, d, k))) :
    IsWeightedPerturbation fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := uniformization_iff.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, hNormOne10, h⟩ := h A.dim2
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.toAbelianVarietyData S σ U t u le_rfl rfl (fun w hw => good_reduction_iff_enumeration.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.siegelProof⟩, ⟨N, Q, uniformizes_of_normalizedExponential hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      thetaHeightBounded_of_logHeight_le z M₀ hNormOne10 (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, hNormOne10, h⟩ := h' A.dim2
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.toAbelianVarietyData S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => good_reduction_iff_enumeration.1 (good w hw)) hu Ω.2 N₀ (fun v hv => (h₁ v hv).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.siegelProof⟩ = Ω := Subtype.ext e
    exact thetaHeightBounded_of_logHeight_le z M₀ hNormOne10 (by positivity) hL h₄ le_add_self

theorem projective_chart_bounds_hold (h : EffectiveProjectivePresentationBound β) : ProjectiveChartBounds β := by
  obtain ⟨H, L, hH, hL, h⟩ := h
  refine ⟨H, L, hH, hL, fun n K _ A ⟨d, D⟩ good => ?_⟩
  obtain ⟨m, hm, d, hd, c, o, F, h₁, h₂, h₃, h₄⟩ := h n K A.toAbelianVarietyData (d.trans (min_le_left _ _)) good.1
    ⟨d.trans (min_le_right _ _), D⟩ (dimAndGoodReduction_iff_bridge.1 good).2
  exact ⟨m, hm, d, hd, o, F, h₂, h₃, tangent_realization_iff_enumeration.2 ⟨c, h₁, h₄⟩⟩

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

theorem count_of_effectiveGoodReduction (hβ : Computable β) (h : EffectiveGoodReductionFiniteness β) : Count2 β := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ ⟨d, D⟩ => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => exists_small_cover
    (r := fun A B : AbelianVariety2 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.dim2 = g ∧ A.HasGoodReductionAbove (β n) n) fun f hf =>
      (h n g g.is_le K (fun i => (f i).toAbelianVarietyData) d D (fun i => (hf i).1) fun i => (dimAndGoodReduction_iff_bridge.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, nonempty_iso_of_isomorphic k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem theta_period_bound_of_input {H : ℕ → ℕ} {L : ℕ → _} (hH : Computable H)
    (h : ∀ n, ForBoundedPeriodLattices (β n) n (BoundedPeriodPresentation (H n) (L n))) :
    thetaPeriodLevelBound β := ⟨H, hH, fun n K _ A σ Λ ⟨d, D⟩ good hΛ => by
  obtain ⟨U, t, u, hu, rfl⟩ := uniformization_iff.1 hΛ
  obtain ⟨Ω, N, hPos22, N₀, h₁, h₂, ⟨L, _, i, y, κ, e, hL, hy⟩, -⟩ := h n K A.toAbelianVarietyData σ U t u (d.trans (min_le_left _ _))
    good.1 ⟨d.trans (min_le_right _ _), D⟩ (dimAndGoodReduction_iff_bridge.1 good).2 hu
  exact ⟨⟨Ω, hPos22⟩, ⟨N, N₀, h₁, h₂⟩, L, ‹_›, i, y, κ, e, hL, (Real.log_le_self (mulHeight_pos y).le).trans hy⟩⟩

theorem cmFieldPropertiesProof : CMFieldProperties2 := by
  refine ⟨fun K _ A => ⟨fun w h => good_reduction_iff_enumeration.2 (good_reduction_of_proper_model K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩,
    fun g => ?_⟩
  · obtain ⟨S, hS⟩ := (goodReduction_almost_everywhere K A.toAbelianVarietyData).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (good_reduction_iff_enumeration.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := exists_normalized_exponential A.toAbelianVarietyData σ
    exact ⟨_, uniformization_iff.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := tangent_realization_iff_enumeration.1 h
    obtain ⟨c', o₂, h'⟩ := tangent_realization_iff_enumeration.1 h'
    exact nonempty_iso_of_isomorphic (isomorphic_of_same_chart_points c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, hPos22, N₀, h⟩ := exists_period_lattice_realization g
    exact ⟨K, ‹_›, toAbelianVariety6 A, d, σ, _, ⟨Ω, hPos22⟩, uniformization_iff.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem integral_thue_of_pipeline : IntegralAndThueCorollaries := by
  refine ⟨cmFieldPropertiesProof, fun h => ⟨?_, fun b => ?_⟩, fun h => ⟨?_, projective_chart_bounds_hold (bound_consequences.2.1 h),
    count_of_effectiveGoodReduction .id ((eightfold_height_of_effective_tangent h).combined_bounds_of_effective_height .id), ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := main_statement_of_thue_pipeline.2.1 h
    choose M M₀ hNormOne10 D E h₁ using h₁
    choose! M' M₁ hMOneSpec2 D' E' h₂ using h₂
    exact ⟨_, isWeightedPerturbation_sum (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, hNormOne10 g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, hMOneSpec2 g, h₂ g⟩⟩
  · obtain ⟨_, _, t, level⟩ := exists_divisible_theta_estimates (.inl h)
    obtain ⟨H, L, hH, -, k⟩ := (effective_period_data_and_finiteness (.inl h)).1 b
    exact ⟨projective_chart_bounds_hold (bound_consequences.1 h b),
      count_of_effectiveGoodReduction (.const b) ((eightfold_height_of_divisible_levels t level b).combined_bounds_of_effective_height (.const b)), theta_period_bound_of_input hH k⟩
  · obtain ⟨M, D, -, hD, h₁⟩ := (main_statement_of_thue_pipeline.2.2 h).1
    obtain ⟨M', D', E', -, hD', hECompute, h₂⟩ := computable_fixed_period_bounds_of_tangent h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, Computable2.tailComplementSum.add (Computable2.tailComplementSum.add hD hD) (Computable2.tailComplementSum.add hD' hECompute),
      isWeightedPerturbation_sum (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨H, L, hH, -, k⟩ := (tangent_implies_period_presentations h).1
    exact theta_period_bound_of_input hH fun n K _ A σ U t u _ d small => k n K A σ U t u small d

theorem enumeration_of_bridge [Primcodable AlgNumbers] (h : PeriodLatticeRealization.abelianVarietyEnumeration β) : abelianVarietyEnumeration β :=
  have e {K : Ground2} {x} {A : AbelianVariety2 K} : QuotientRepresentation x A ↔ PeriodLatticeRealization.QuotientRepresentation x A.toAbelianVarietyData :=
    and_congr_right' (and_congr_right' tangent_realization_iff_enumeration)
  h.imp fun _ h => ⟨h.1, fun α n _ hn ⟨d, D⟩ => (h.2 α n hn d D).imp
    (fun k x hx => (k x hx).elim fun A k => ⟨toAbelianVariety6 A, dimAndGoodReduction_iff_bridge.2 k.1, e.2 k.2⟩)
    fun k _ good => (k _ (dimAndGoodReduction_iff_bridge.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem enumeration_statement_of_bridge (h : PeriodLatticeRealization.enumerationStatement) : enumerationStatement :=
  ⟨h.1, fun c => (h.2 c).imp (fun k G b => enumeration_of_bridge (k G b)) fun k G => enumeration_of_bridge (k G)⟩

end PeriodLatticeMain
