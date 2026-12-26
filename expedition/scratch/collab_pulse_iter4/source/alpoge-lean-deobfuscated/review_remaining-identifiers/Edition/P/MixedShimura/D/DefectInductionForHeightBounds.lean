/- Reading edition
Defines a dimension-indexed defect monotonicity hypothesis along ultralimits, shows
symmetry of generators below parabolic Lie algebras, and expresses the defect as special
dimension minus rank minus fiber dimension.
-/

import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def TaggedLimitLowerSemicontinuity (cls : SchemeClass) (g r M n : ℕ) : Prop := ∀ 𝔲 (D : AsympMonotone g r M 𝔲) 𝔮 T₀, IsAdmissibleExtension 𝔮 T₀ → modular_uniform_below_budget g 𝔲 ≤ 𝔮 →
  cls g r M 𝔲 (orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T₀)) → hFinMod 𝔮 T₀ < n + Module.finrank ℚ 𝔲 →
  ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → CoordinateFamily (g + r)) q, (∀ m, p m ∈ siegelBlockMatrices g r) →
    (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T₀)) → D.HasTaggedMatrixLimit F.AlgNumbers 𝒰 p q →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.specialDefect (D.pointClosureOver F.AlgNumbers q) ≤ D.specialDefect (D.pointClosureOver F.AlgNumbers (p m))

theorem symm_of_unipotentLie_le (l : auxiliaryForms) {𝔲 : Sub r} {𝔥 : Lie (g + r)} (h : modular_uniform_below_budget g 𝔲 ≤ 𝔥) (hp : ∀ A ∈ 𝔥, IsParabolicInfinitesimal A) :
    ∀ S ∈ 𝔲, S.IsSymm := fun S hS => by
  obtain ⟨h1, c, hc⟩ := hp _ (h (((l.hML2 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩))
  obtain ⟨a, v, S', -, hs, e⟩ := ((l.hML2 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  rw [(((l.hML2 g r).1 ℚ 0 (-c) 0 0 a 0 v S S').2.1.1 e).2.2.2]; exact hs

theorem defect_eq_dim_sub_finrank (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {M : ℕ} {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲} (ha : D.HasBoundedAnnihilatingPolynomial) {T : CoordinateFamily (g + r)}
    (hT : T ∈ siegelBlockMatrices g r) : D.specialDefect (D.pointClosureOver F.AlgNumbers T) = (hFinMod (specialHull 𝔲 T) T : ℤ) - Module.finrank ℚ 𝔲 - D.algebraicCoordinateDimension T := by
  have e : D.algebraicCoordinateDimension T = D.complexDimension2 (D.pointClosureOver F.AlgNumbers T) := rfl
  rw [AsympMonotone.defect_eq_dim_sub_of_least G ha.1 F.AlgNumbers hT, ← AsympMonotone.fiber_dim_add_finrank_eq l ha hT, e]; push_cast; ring

theorem eventually_specialDefect_le_of_taggedLimit (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {cls : SchemeClass} (st : SchemeClassClosureProperties cls) {M n : ℕ} (alg : ∀ 𝔲 (D : AsympMonotone g r M 𝔲), D.HasBoundedAnnihilatingPolynomial)
    (ih : TaggedLimitLowerSemicontinuity cls g r M n) {𝔲 uPrime2 : Sub r} {D : AsympMonotone g r M 𝔲} {D₁ : AsympMonotone g r M uPrime2} {𝔮 parabolicAlg 𝔟 ambientLie : Lie (g + r)}
    {T₀ q q' : CoordinateFamily (g + r)} (h₀ : IsAdmissibleExtension 𝔮 T₀) (hn : hFinMod 𝔮 T₀ < n + 1 + Module.finrank ℚ 𝔲) (le : parabolicAlg ≤ 𝔮)
    (s : AdmissibleLieDecomposition parabolicAlg 𝔟 ambientLie uPrime2) (hu : modular_uniform_below_budget g 𝔲 ≤ 𝔟) (hc : cls g r M uPrime2 (orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T₀))) (hq : IsAdmissibleExtension parabolicAlg q)
    (hb : Module.finrank ℚ 𝔲 < hFinMod 𝔟 q) (w : q' ∈ lieLocus 𝔟 q) (mem_adjoin : IsAdmissibleExtension ambientLie q') {𝒰 : Ultrafilter ℕ} {a a' : ℕ → CoordinateFamily (g + r)}
    (lim : D₁.HasTaggedMatrixLimit F.AlgNumbers 𝒰 a' q') (ev : ∀ᶠ m in (𝒰 : Filter ℕ), a' m ∈ lieLocus 𝔟 (a m) ∧ a m ∈ siegelBlockMatrices g r ∧ IsAdmissibleExtension ambientLie (a' m) ∧
      D₁.algebraicCoordinateDimension (a' m) = 0 ∧ hFinMod 𝔟 q + D₁.algebraicCoordinateDimension q' + D.algebraicCoordinateDimension (a m) ≤ hFinMod (𝔟 ⊓ specialHull 𝔲 (a m)) (a m) + D.algebraicCoordinateDimension q) :
    ∀ᶠ m in (𝒰 : Filter ℕ), D.specialDefect (D.pointClosureOver F.AlgNumbers q) ≤ D.specialDefect (D.pointClosureOver F.AlgNumbers (a m)) := by
  obtain ⟨a'', h1, h2⟩ := exists_choice_of_eventually_exists (P := fun x => IsAdmissibleExtension ambientLie x) (Q := fun m x => x = a' m)
    (ev.mono fun m h => ⟨_, h.2.2.1, rfl⟩)
  have lim' : D₁.HasTaggedMatrixLimit F.AlgNumbers 𝒰 a'' q' := lim.congr (h2.mono fun m h => by
    rw [← h]; exact ⟨mem_own_locus _ _ (h1 m).1, mem_own_locus _ _ (h1 m).1⟩)
  obtain ⟨m1, hComparisonSpec, -⟩ := l.indepBound g r _ _ _ 𝔲 uPrime2 q q' s hu hq w mem_adjoin
  have e1 := h₀.mixed_dim_eq_kernel_add_projected l (hq.up le h₀.2.1)
  have e2 := locus_dim_mono le q
  have e3 := locus_dim_mono (inf_le_left : 𝔟 ⊓ specialHull 𝔲 q ≤ 𝔟) q
  have := ih uPrime2 D₁ ambientLie q' mem_adjoin (s.le.2.2.2.trans inf_le_left)
    ((st _ _ _ _ _ hc D₁.symm).1 _ (orbit_hull_mono _ fun T h => h₀.mem_lie_domain_iff_admissible.2
      ((mem_adjoin.mem_lie_domain_iff_admissible.1 h).up (s.le.2.2.1.trans le) h₀.2.1))) (by omega) 𝒰 a'' q' (fun m => (h1 m).1)
    (Eventually.of_forall fun m => mem_orbit_hull _ (mem_adjoin.mem_lie_domain_iff_admissible.2 (h1 m))) lim'
  filter_upwards [this, h2, ev] with m hm e h
  obtain ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n, hRest12, hWitnessConclusion⟩ := h
  have am : IsAdmissibleExtension parabolicAlg (a m) := ⟨scaled_C_zero_add_beta_le_C_zero_aux, hq.2.1, by
    simpa using (degreeBlock parabolicAlg).sub_mem (complex_lie_span_mono s.le.2.2.1 cubic_constant_bound_le_n.2.2) (complex_lie_span_mono s.le.1 x1.2)⟩
  obtain ⟨comparisonWitness, -⟩ := l.indepBound g r _ _ _ 𝔲 uPrime2 _ _ s hu am x1 cubic_constant_bound_le_n
  rw [e, defect_eq_dim_sub_finrank G l (alg _ _) mem_adjoin.1, defect_eq_dim_sub_finrank G l (alg _ _) cubic_constant_bound_le_n.1] at hm
  rw [defect_eq_dim_sub_finrank G l (alg _ _) hq.1, defect_eq_dim_sub_finrank G l (alg _ _) scaled_C_zero_add_beta_le_C_zero_aux]
  omega

theorem uniform_family_holds (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (hAux68 : UltralimitSpecializationStatement) (wz : boundedThetaComparisonData) (hbMem : AdaptedValuationEstimates) : InducedHomFamilyExists := by
  intro cls st ar g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (b.frobBase g) (EventuallyOnPositiveMultiples.conj2 (b.stabilizer2 g) (EventuallyOnPositiveMultiples.conj2 (b.frobStep g) (EventuallyOnPositiveMultiples.conj2 (wz g) (EventuallyOnPositiveMultiples.conj2 (hbMem g)
    (EventuallyOnPositiveMultiples.conj2 (b.modelPairs g) (ar g))))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, wz, hbMem, pr, ar⟩ r
  have alg : ∀ 𝔲 (D : AsympMonotone g r M 𝔲), D.HasBoundedAnnihilatingPolynomial := al r
  have hFamilySpec3 := b.hMLeB2 g r M c 𝒯 hg
  have pl := fun (𝒰 : Ultrafilter ℕ) (p : ℕ → CoordinateFamily (g + r)) => hAux68 g r M c 𝒯 hg F.AlgNumbers 𝒰 p inferInstance le_rfl
  have hGrowthRateEq2 : ∀ 𝔲 (D : AsympMonotone g r M 𝔲), ∀ T ∈ siegelBlockMatrices g r, D.algebraicCoordinateDimension T = growthRate F.AlgNumbers (D.θ T) := fun 𝔲 D T hT =>
    (((b.hBoundInput3 g r M c 𝒯 hg 𝔲 D).2.1 F.AlgNumbers).2.2 T hT).2.2.1 inferInstance
  have main : ∀ n, TaggedLimitLowerSemicontinuity cls g r M n := by
    intro n
    induction n with
    | zero =>
      intro 𝔲 D 𝔮 T₀ h₀ hu _ hn
      have := (((l.hMatrixInput g r).2.2 T₀ h₀.1).2.2.2.2.2 𝔲 D.symm).2.2.1
      have := locus_dim_mono hu T₀
      omega
    | succ n ih =>
      intro 𝔲 D 𝔮 T₀ h₀ hu hc hn 𝒰
      have hs := (alg 𝔲 D).1
      have sl : ∀ 𝔟 T, IsAdmissibleExtension (𝔮 ⊓ 𝔟.normalizer) T → 𝔟 ≤ 𝔮 → modular_uniform_below_budget g 𝔲 ≤ 𝔟 → ∃ ambientLie uPrime2, AdmissibleLieDecomposition (𝔮 ⊓ 𝔟.normalizer) 𝔟 ambientLie uPrime2 ∧
          cls g r M uPrime2 (orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T₀)) ∧ Nonempty (AsympMonotone g r M uPrime2) := fun 𝔟 T hT h1 h2 => by
        have hLiftedCondition := hT.up inf_le_left h₀.2.1
        obtain ⟨ambientLie, uPrime2, s, c'⟩ := (st _ _ _ _ _ hc D.symm).2.2.1 𝔮 _ 𝔟 T hT inf_le_left hLiftedCondition (by rw [h₀.lie_domain_eq_of_admissible hLiftedCondition])
          (le_inf h1 𝔟.le_normalizer) inf_le_right h2
        exact ⟨ambientLie, uPrime2, s, c', mu r uPrime2 (symm_of_unipotentLie_le l ((s.le.2.2.2.trans inf_le_right).trans h1) h₀.2.1)⟩
      have pos : ∀ (p : ℕ → CoordinateFamily (g + r)) q, (∀ m, p m ∈ siegelBlockMatrices g r) →
          (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T₀) ∧ 0 < D.algebraicCoordinateDimension (p m)) → D.HasTaggedMatrixLimit F.AlgNumbers 𝒰 p q →
          ∀ᶠ m in (𝒰 : Filter ℕ), D.specialDefect (D.pointClosureOver F.AlgNumbers q) ≤ D.specialDefect (D.pointClosureOver F.AlgNumbers (p m)) := by
        intro p q hp ev lim
        have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
        obtain ⟨z, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun z m => D.algebraicCoordinateDimension (p m) = z)
          (Set.finite_Iic (D.algebraicCoordinateDimension q))).1 (hl.mono fun m h => ⟨_, D.dim_mono8 G (point_closure_subset_of_mem_closed (locus_closed _ _ _ _) h), rfl⟩)
        obtain ⟨a₀, h1, h2⟩ := exists_choice_of_eventually_exists (P := fun x => IsAdmissibleExtension 𝔮 x ∧ D.algebraicCoordinateDimension x = z)
          (Q := fun m x => D.pointClosureOver F.AlgNumbers x = D.pointClosureOver F.AlgNumbers (p m)) ((ev.and hz).mono fun m h => by
            obtain ⟨⟨⟨γ, hγ, T, hT, e⟩, -⟩, hPointSpec⟩ := h
            have : D.pointClosureOver F.AlgNumbers (p m) = D.pointClosureOver F.AlgNumbers T := by rw [e]; exact locus_eq_of_proportional _ (D.proportional_arithmetic_action G l hγ hT.1)
            exact ⟨T, ⟨h₀.mem_lie_domain_iff_admissible.1 hT, by rw [← hPointSpec]; unfold AsympMonotone.algebraicCoordinateDimension; rw [this]⟩, this.symm⟩)
        have z0 : 0 < z := by
          obtain ⟨m, ⟨-, h⟩, e⟩ := (ev.and hz).exists
          omega
        obtain ⟨𝔟, q₁, hBaseSpec, hPointSpec2, hBaseBound, hPointBound, hConstructionBound, hExistsSequences⟩ := wz r 𝔲 D 𝔮 𝒰 a₀ z hu z0 h1
        obtain ⟨ambientLie, uPrime2, s, c', ⟨D₁⟩⟩ := sl 𝔟 q₁ hBaseBound hPointSpec2 hBaseSpec
        obtain ⟨a, a', q', w, mem_adjoin, lim', hSequenceSpec⟩ := hExistsSequences ambientLie uPrime2 D₁ s
        have tendsto_zero_of_pow_dvd : D.HasTaggedMatrixLimit F.AlgNumbers 𝒰 a₀ q := lim.congr (h2.mono fun m h =>
          ⟨by rw [← h]; exact mem_own_locus _ _ (h1 m).1.1, by rw [h]; exact mem_own_locus _ _ (hp m)⟩)
        have := eventually_specialDefect_le_of_taggedLimit G l st alg ih (D := D) h₀ hn inf_le_left s hBaseSpec c' hBaseBound hConstructionBound w mem_adjoin lim' (a := a) (hSequenceSpec.mono fun m h =>
          ⟨h.2.1, h.2.2.1.1, h.2.2.2.1, h.2.2.2.2.1, by
            have : D.algebraicCoordinateDimension (a m) = z := by rw [← (h1 m).2]; unfold AsympMonotone.algebraicCoordinateDimension; rw [h.1]
            rw [this]; exact h.2.2.2.2.2⟩)
        rw [hPointBound.tagged_limit_fiber_unique tendsto_zero_of_pow_dvd]
        filter_upwards [this, hSequenceSpec, h2] with m x y e
        rwa [y.1, e] at x
      intro p q hp ev lim
      rcases 𝒰.em fun m => 0 < D.algebraicCoordinateDimension (p m) with h | h
      · exact pos p q hp (ev.and h) lim
      have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
      have cS := AsympMonotone.special_set_closed_over_algebraics G hs (⟨𝔮, T₀, h₀, hu, rfl⟩ : D.SpecialSet2 _)
      have hPointSetSubset : D.pointClosureOver F.AlgNumbers q ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T₀) := point_closure_subset_of_mem_closed cS (lim.mem_hom_iff_intertwines cS ev)
      have hModelSpec := G.f.binaryTag _ _ _ D.θ D.𝒯 D.model
      rcases 𝒰.em fun m => D.IsOptimalAt (D.pointClosureOver F.AlgNumbers q) (p m) with hj | hj
      · obtain ⟨a, h1, h2⟩ := exists_choice_of_eventually_exists (P := fun x => x ∈ D.pointClosureOver F.AlgNumbers q ∧ 0 < D.algebraicCoordinateDimension x)
          (Q := fun m x => p m ∈ D.pointClosureOver F.AlgNumbers x ∧ D.specialDefect (D.pointClosureOver F.AlgNumbers x) ≤ D.specialDefect (D.pointClosureOver F.AlgNumbers (p m)))
          ((hj.and h).mono fun m hm => by
            obtain ⟨⟨W, hWSpec, hWCondition, hWRelation, hScaleLe, hDimAddBound⟩, h0⟩ := hm
            obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := hModelSpec.1 W F.AlgNumbers hWSpec algebraic_numbers_countable
            have e : D.complexDimension2 W ≤ D.complexDimension2 (D.pointClosureOver F.AlgNumbers x) := D.dim_mono8 G scaled_C_zero_add_beta_le_C_zero_aux
            have hDimXLeSum : D.complexDimension2 (D.toFamily2 x) ≤ D.complexDimension2 (D.toFamily2 (p m)) + D.complexDimension2 W := hDimAddBound x x1
            have e0 : D.complexDimension2 (D.pointClosureOver F.AlgNumbers (p m)) = 0 := Nat.eq_zero_of_not_pos h0
            refine ⟨x, ⟨hWRelation x1, lt_of_lt_of_le hScaleLe e⟩, scaled_C_zero_add_beta_le_C_zero_aux hWCondition, ?_⟩
            rw [AsympMonotone.defect_eq_dim_sub_of_least G hs F.AlgNumbers (hWRelation x1).1, AsympMonotone.defect_eq_dim_sub_of_least G hs F.AlgNumbers (hp m)]
            omega)
        have := pos a q (fun m => (h1 m).1.1) (Eventually.of_forall fun m => ⟨hPointSetSubset (h1 m).1, (h1 m).2⟩)
          (lim.up (h2.mono fun m y => ⟨(h1 m).1, y.1⟩))
        filter_upwards [this, h2] with m x y using x.trans y.2
      obtain ⟨t, t1, t2, hEstimate13⟩ := exists_finite_coeff_closed (D.closed_set_dimension_axioms G) (locus_closed (siegelBlockMatrices g r) D.θ F.AlgNumbers q) F.AlgNumbers.zero_mem
      obtain ⟨E, hESpec, E2, hECondition⟩ := exists_number_field_of_finite_subset (t1.insert _) (Set.insert_subset (exp_inv_two_sq_mem_algebraic_numbers hM) t2)
      have hImageRelation : F.Closed2 (siegelBlockMatrices g r) (F.formsOver D.θ E) (D.pointClosureOver F.AlgNumbers q) :=
        closed_of_coeff_set_subset ((Set.subset_insert _ _).trans E2) hEstimate13
      have hInsertedMem := E2 (Set.mem_insert _ _)
      obtain ⟨c₁, k₁, hA⟩ := ar r 𝔲 D E _ hESpec hInsertedMem hImageRelation ((st _ _ _ _ _ hc D.symm).1 _ hPointSetSubset)
      have bounded_rat_cast_real : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ c₀ i, D.θ (p m) i / D.θ (p m) c₀ ∈ F.AlgNumbers := h.mono fun m h0 =>
        (ratio_rank_zero_iff_ratios_mem k.hRK (D.discriminant_ne_zero_of_adjoint (hp m))).1 (by rw [← hGrowthRateEq2 _ _ _ (hp m)]; omega)
      have hModelCondition := G.f.hDyadicTheta _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs
      rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.GaloisRelated (siegelBlockMatrices g r) D.θ σ (p m) p' →
        ∀ d, F.BoundedAlgebraicDegree E d (D.θ p') → D.KernelTestBounds (D.toFamily2 p') (c₁ * d ^ k₁) with hx | hx
      · have fin := k.transport3 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs (hbMem r 𝔲 D) E (algebraic_numbers_countable.mono hECondition).to_subtype hInsertedMem _ hImageRelation c₁ k₁
        obtain ⟨S, -, hS⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun S m => S = D.toFamily2 (p m)) fin).1 (by
          filter_upwards [hl, bounded_rat_cast_real, hj, hx] with m x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hRest12
          exact ⟨_, ⟨p m, x1, fun c₀ i => is_algebraic_of_mem_algebraic_numbers E (scaled_C_zero_add_beta_le_C_zero_aux c₀ i), cubic_constant_bound_le_n, rfl, hRest12⟩, rfl⟩)
        obtain ⟨m₀, e₀⟩ := hS.exists
        have hSSpec : D.SpecialSet2 S := by rw [e₀]; exact (hs.least _ (hp m₀)).1.1
        have hQMemS : q ∈ S := lim.mem_hom_iff_intertwines (AsympMonotone.special_set_closed_over_algebraics G hs hSSpec) (hS.mono fun m e => by rw [e]; exact (hs.least _ (hp m)).1.2)
        have e1 : D.complexDimension2 (D.toFamily2 q) ≤ D.complexDimension2 S := D.dim_mono8 G ((hs.least q lim.1).2 ⟨hSSpec, hQMemS⟩)
        filter_upwards [hS, h] with m e h0
        have e0 : D.complexDimension2 (D.pointClosureOver F.AlgNumbers (p m)) = 0 := Nat.eq_zero_of_not_pos h0
        rw [AsympMonotone.defect_eq_dim_sub_of_least G hs F.AlgNumbers lim.1, AsympMonotone.defect_eq_dim_sub_of_least G hs F.AlgNumbers (hp m), ← e]
        omega
      obtain ⟨𝒩, localSets, hFamilySpec2⟩ := exists_finite_lie_orbit_representatives G l hg hFamilySpec3 h₀ c₁
      have hEventuallyExistsWitness : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ nPrime ∈ 𝒩, ∃ x, (IsAdmissibleExtension 𝔮 x ∧ TorsionMatrixCompatibility nPrime x ∧ modular_uniform_below_budget g 𝔲 ≤ nPrime ∧
          lieLocus nPrime x ⊆ lieLocus (specialHull 𝔲 x) x ∧ Module.finrank ℚ 𝔲 < hFinMod nPrime x ∧ D.algebraicCoordinateDimension x = 0 ∧ x ∈ D.pointClosureOver F.AlgNumbers q) ∧
          D.pointClosureOver E x = D.pointClosureOver E (p m) ∧ D.complexDimension2 (D.toFamily2 x) = D.complexDimension2 (D.toFamily2 (p m)) := by
        filter_upwards [hl, bounded_rat_cast_real, hj, hx] with m x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hRest12
        simp only [not_forall] at hRest12
        obtain ⟨σ, hσ, p', c1, d, hd, hDSpec⟩ := hRest12
        obtain ⟨d1, d2⟩ := (hModelCondition.2.2 σ (hσ _ hInsertedMem)).2 _ _ c1
        obtain ⟨d3, hTransfer⟩ := d2 E hσ
        obtain ⟨hPointTransfer, hIndexTransfer⟩ := hTransfer _ hImageRelation
        obtain ⟨σ', p'', 𝔫, hσ', c2, n1, hNewPointSpec, hSubspaceSpec, hPeriod, hPeriodCondition⟩ := (hA d p' (hPointTransfer.1 x1) hd fun j => cubic_constant_bound_le_n (hIndexTransfer j)).resolve_left hDSpec
        obtain ⟨e1, e2⟩ := (hModelCondition.2.2 σ' (hσ' _ hInsertedMem)).2 _ _ c2
        obtain ⟨e3, hSigmaPrimeTransfer⟩ := e2 E hσ'
        have v'' := (hSigmaPrimeTransfer _ hImageRelation).1.1 (hPointTransfer.1 x1)
        obtain ⟨nPrime, m', γ, hγ, g1, g2, hGammaRelation, hGammaConclusion⟩ := hFamilySpec2 p'' (hPointSetSubset v'') 𝔫 n1 hPeriodCondition
        have hGammaSpec := fixes_low_of_mem_level_group l hγ
        have par := D.proportional_arithmetic_action G l hγ n1.1
        obtain ⟨gammaN, hGammaN⟩ := exists_conjugate_lie2 G γ 𝔫
        obtain ⟨t1, -, t2, hEstimate13⟩ := (eq_zero_of_posDef_adjoint_trace G l hGammaSpec hGammaN).2.2 _ n1.1
        obtain ⟨-, -, hActionSpec, hActionConclusion⟩ := (eq_zero_of_posDef_adjoint_trace G l hGammaSpec (conj_transport_special_hull G l hGammaSpec 𝔲 n1.1)).2.2 _ n1.1
        have lq : D.pointClosureOver F.AlgNumbers (act2 γ.1 p'') = D.pointClosureOver F.AlgNumbers p'' := locus_eq_of_proportional _ par
        refine ⟨nPrime, m', _, ⟨g1, g2, hGammaConclusion 𝔲 hNewPointSpec, by rw [hGammaRelation, ← hActionSpec]; exact Set.image_mono hSubspaceSpec, ?_, ?_, ?_⟩, ?_, ?_⟩
        · have := (dim_le_inf_of_subset l (t1 n1) g2 (by rw [hGammaRelation, t2])).trans (locus_dim_mono inf_le_right _)
          omega
        · have : D.algebraicCoordinateDimension p'' = 0 := by
            rw [hGrowthRateEq2 _ _ _ n1.1]; exact (ratio_rank_zero_iff_ratios_mem k.hRK (D.discriminant_ne_zero_of_adjoint n1.1)).2 (conjugate_ratio_mem_algebraics c2 (conjugate_ratio_mem_algebraics c1 scaled_C_zero_add_beta_le_C_zero_aux))
          rw [← this]; unfold AsympMonotone.algebraicCoordinateDimension; rw [lq]
        · have y : act2 γ.1 p'' ∈ D.pointClosureOver F.AlgNumbers p'' := by rw [← lq]; exact mem_own_locus _ _ g1.1
          exact point_closure_subset_of_mem_closed (locus_closed _ _ _ _) v'' y
        · exact (locus_eq_of_proportional _ par).trans (e3.trans d3)
        · have a1 := AsympMonotone.fiber_dim_add_finrank_eq l (alg 𝔲 D) g1.1
          have a2 := AsympMonotone.fiber_dim_add_finrank_eq l (alg 𝔲 D) n1.1
          have a3 : D.complexDimension2 (D.toFamily2 p'') = D.complexDimension2 (D.toFamily2 (p m)) := e1.trans d1
          omega
      obtain ⟨nPrime, -, hEventuallyWitness⟩ := (Ultrafilter.eventually_exists_mem_iff localSets).1 hEventuallyExistsWitness
      obtain ⟨a, h1, h2⟩ := exists_choice_of_eventually_exists hEventuallyWitness
      have nb : ∀ m, TorsionMatrixCompatibility (nPrime ⊓ 𝔮) (a m) := fun m => ((l.hPartitionInput g r nPrime _ (h1 m).2.1).2.2.2.1 𝔮 ((h1 m).1.left_combined_of_linear_input l)).1
      have a1 : ∀ m, IsAdmissibleExtension (𝔮 ⊓ (nPrime ⊓ 𝔮).normalizer) (a m) := fun m => (h1 m).1.admissible_inf_normalizer l (nb m)
      have ub : modular_uniform_below_budget g 𝔲 ≤ nPrime ⊓ 𝔮 := le_inf (h1 0).2.2.1 hu
      obtain ⟨ambientLie, uPrime2, s, c', ⟨D₁⟩⟩ := sl _ (a 0) (a1 0) inf_le_right ub
      choose a' w' hAdmissibleExt _ using fun m => s.ex (a m) (a1 m)
      obtain ⟨q₁, hq₁, q₁', hQPrimeSpec, c₀, hConstSpec, n0, hSequenceRelation, hSequenceConclusion⟩ := (pl 𝒰 a fun m => (a1 m).1).1 a' fun m => (hAdmissibleExt m).1
      obtain ⟨-, 𝒬, hFamilySpec, hPairCriterion⟩ := pr r _ _ ambientLie uPrime2 _ _ s (a1 0) (w' 0) (hAdmissibleExt 0)
      obtain ⟨γ, hγ, γ', hγ', r1, r2, hGammaPairSpec⟩ := (hPairCriterion q₁ hq₁ q₁' hQPrimeSpec).1 fun P hP => by
        obtain ⟨o, e, he⟩ := hFamilySpec P hP
        have := (ultralimit_product hSequenceConclusion P o).2 (Eventually.of_forall fun m => by
          have z := (hPairCriterion _ (a1 m).1 _ (hAdmissibleExt m).1).2 ⟨1, one_mem _, 1, one_mem _, by rw [arithmeticAction_one_apply]; exact a1 m,
            by rw [arithmeticAction_one_apply]; exact hAdmissibleExt m, by rw [arithmeticAction_one_apply, arithmeticAction_one_apply]; exact w' m⟩ P hP
          exact (eval_homogeneous_div_mul he _ _ _ _).trans (by rw [z, mul_zero]))
        exact (mul_eq_zero.1 ((eval_homogeneous_div_mul he _ _ _ _).symm.trans this)).resolve_left
          (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n0 hSequenceRelation)))
      have L1 : D.HasTaggedMatrixLimit F.AlgNumbers 𝒰 a (act2 γ.1 q₁) :=
        (((pl 𝒰 a fun m => (a1 m).1).2 𝔲 D).1 q₁ hq₁ c₀ n0 (hSequenceConclusion.comp Sum.inl)).admissible_of_choice r1.1 (D.proportional_arithmetic_action G l hγ hq₁)
      have L2 : D₁.HasTaggedMatrixLimit F.AlgNumbers 𝒰 a' (act2 γ'.1 q₁') :=
        (((pl 𝒰 a' fun m => (hAdmissibleExt m).1).2 uPrime2 D₁).1 q₁' hQPrimeSpec hConstSpec hSequenceRelation (hSequenceConclusion.comp Sum.inr)).admissible_of_choice r2.1 (D₁.proportional_arithmetic_action G l hγ' hQPrimeSpec)
      have trdeg_le_of_relation_bounds : ∀ x x', IsAdmissibleExtension (𝔮 ⊓ (nPrime ⊓ 𝔮).normalizer) x → x' ∈ lieLocus (nPrime ⊓ 𝔮) x → IsAdmissibleExtension ambientLie x' → D₁.algebraicCoordinateDimension x' ≤ D.algebraicCoordinateDimension x :=
        fun x x' theta_mem_projective_cone y2 hDimSplit => by
          rw [hGrowthRateEq2 _ _ _ theta_mem_projective_cone.1, hGrowthRateEq2 _ _ _ hDimSplit.1]
          exact ratio_rank_le_of_dependence k.hRK (D.discriminant_ne_zero_of_adjoint theta_mem_projective_cone.1) (D₁.discriminant_ne_zero_of_adjoint hDimSplit.1) ((pr r _ _ ambientLie uPrime2 _ _ s theta_mem_projective_cone y2 hDimSplit).1 𝔲 D D₁ ub)
      have finite_witness_of_valuation_tests : ∀ m, hFinMod (nPrime ⊓ 𝔮) (act2 γ.1 q₁) = hFinMod (nPrime ⊓ 𝔮) (a m) := fun m => by
        have theta_mem_projective_cone := (l.indepBound g r _ _ _ 𝔲 uPrime2 _ _ s ub r1 hGammaPairSpec r2).2.1
        have y2 := (l.indepBound g r _ _ _ 𝔲 uPrime2 _ _ s ub (a1 m) (w' m) (hAdmissibleExt m)).2.1
        have hDimSplit := r1.mixed_dim_eq_kernel_add_projected l (a1 m)
        have hBound51 := r2.mixed_dim_eq_kernel_add_projected l (hAdmissibleExt m)
        omega
      have hInfLe4 : ∀ m, hFinMod nPrime (a m) ≤ hFinMod (nPrime ⊓ 𝔮 ⊓ specialHull 𝔲 (a m)) (a m) := fun m =>
        (dim_le_inf_of_subset l (h1 m).2.1 ((((l.hMatrixInput g r).2.2 _ (h1 m).1.1).2.2.2.2.2 𝔲 D.symm).1.left_combined_of_linear_input l) (h1 m).2.2.2.1).trans
          (locus_dim_mono (le_inf (le_inf inf_le_left (inf_le_right.trans (sup_le ((h1 m).1.partner_le l) hu))) inf_le_right) _)
      have key := eventually_specialDefect_le_of_taggedLimit G l st alg ih (D := D) h₀ hn inf_le_left s ub c' r1 (by
          have theta_mem_projective_cone := hInfLe4 0
          have y2 := locus_dim_mono (inf_le_left : nPrime ⊓ 𝔮 ⊓ specialHull 𝔲 (a 0) ≤ _) (a 0)
          have hDimSplit := (h1 0).2.2.2.2.1
          have hBound51 := finite_witness_of_valuation_tests 0
          omega) hGammaPairSpec r2 L2 (a := a) (Eventually.of_forall fun m => ⟨w' m, (a1 m).1, hAdmissibleExt m, by
          have theta_mem_projective_cone := trdeg_le_of_relation_bounds _ _ (a1 m) (w' m) (hAdmissibleExt m)
          have y2 := (h1 m).2.2.2.2.2.1
          omega, by
          have theta_mem_projective_cone := trdeg_le_of_relation_bounds _ _ r1 hGammaPairSpec r2
          have y2 := finite_witness_of_valuation_tests m
          have hDimSplit := hInfLe4 m
          have hBound51 := locus_dim_mono (inf_le_left : nPrime ⊓ 𝔮 ≤ nPrime) (a m)
          have hIndexBound := (h1 m).2.2.2.2.2.1
          omega⟩)
      have sub : D.pointClosureOver F.AlgNumbers (act2 γ.1 q₁) ⊆ D.pointClosureOver F.AlgNumbers q := point_closure_subset_of_mem_closed (locus_closed _ _ _ _)
        (L1.mem_hom_iff_intertwines (locus_closed _ _ _ _) (Eventually.of_forall fun m => (h1 m).2.2.2.2.2.2))
      have scaledUltralimit : D.HasTaggedMatrixLimit E 𝒰 a q := (lim.dropUnit hECondition).congr (h2.mono fun m y =>
        ⟨by rw [← y.1]; exact mem_own_locus _ _ (a1 m).1, by rw [y.1]; exact mem_own_locus _ _ (hp m)⟩)
      have hQMemActionSet : q ∈ D.pointClosureOver E (act2 γ.1 q₁) := by rw [scaledUltralimit.tagged_limit_fiber_unique (L1.dropUnit hECondition)]; exact mem_own_locus _ _ lim.1
      have hLimitComparison := ratio_rank_le_of_mem_locus k.hRK (D.discriminant_ne_zero_of_adjoint lim.1) hQMemActionSet
      have hGrowthRateEq : ∀ T ∈ siegelBlockMatrices g r, D.algebraicCoordinateDimension T = growthRate E (D.θ T) := fun T hT => by
        rw [hGrowthRateEq2 _ _ _ hT]
        exact ((k.hRK _ _ E _ _ (D.discriminant_ne_zero_of_adjoint hT) (D.discriminant_ne_zero_of_adjoint hT)).2.2.2 F.AlgNumbers hECondition).2 fun t ht => is_algebraic_of_mem_algebraic_numbers E ht
      have eq : D.pointClosureOver F.AlgNumbers (act2 γ.1 q₁) = D.pointClosureOver F.AlgNumbers q := by
        by_contra hNonzero
        have dq := (b.hBoundInput3 g r M c 𝒯 hg 𝔲 D).1
        have : D.algebraicCoordinateDimension (act2 γ.1 q₁) < D.algebraicCoordinateDimension q := ((G.f.hNSucc _ _ _ (D.closed_set_dimension_axioms G)).2.2.2.2 _
          (hModelSpec.2 dq F.AlgNumbers inferInstance _ r1.1).1).2 _ (hModelSpec.2 dq F.AlgNumbers inferInstance _ lim.1).1 (sub.ssubset_of_ne hNonzero)
        rw [hGrowthRateEq _ r1.1, hGrowthRateEq _ lim.1] at this
        omega
      rw [← eq]
      filter_upwards [key, h2, h] with m x y h0
      have e0 : D.complexDimension2 (D.pointClosureOver F.AlgNumbers (p m)) = 0 := Nat.eq_zero_of_not_pos h0
      have e1 : D.complexDimension2 (D.pointClosureOver F.AlgNumbers (a m)) = 0 := (h1 m).2.2.2.2.2.1
      have e2 := y.2
      rw [AsympMonotone.defect_eq_dim_sub_of_least G hs F.AlgNumbers (a1 m).1] at x
      rw [AsympMonotone.defect_eq_dim_sub_of_least G hs F.AlgNumbers (hp m)]
      omega
  intro 𝔲 D 𝒰 p q hp lim hc
  obtain ⟨𝔮, T, h1, h2, h3, h4⟩ := (st _ _ _ _ _ hc D.symm).2.1
  exact main (hFinMod 𝔮 T + 1) 𝔲 D 𝔮 T h1 h2 h4 (by omega) 𝒰 p q hp
    ((((pl 𝒰 p hp).2 𝔲 D).2 q lim).1.mono fun m h => h3 ⟨h, hp m⟩) lim
end MixedShimura2
