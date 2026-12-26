/- Reading edition
Defines an eventual condition on odd moduli with distinct indices and logarithmic growth
bounded by the scale, then derives height, delta, generation and little-o distance
estimates for triple constructions.
-/

module
public import P.Auxiliary.O.OddModulusPairSupportBoxLaws

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

theorem normalized_distance_le_of_sq_le {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have e : √(9 / 2 * (c / l)) * l ^ 2 = √(9 / 2 * (c / l) * (l ^ 2) ^ 2) := by
    rw [Real.sqrt_mul' (9 / 2 * (c / l)) (by positivity : (0 : ℝ) ≤ (l ^ 2) ^ 2),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ l ^ 2)]
  have key : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have : 9 / 2 * (c / l) * (l ^ 2) ^ 2 = 9 / 2 * (l ^ 2 * (c * l)) := by field_simp
    rw [this]
    gcongr
  have sq : D ^ 2 ≤ (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 := by
    have : (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 =
        12 * δ * (√(9 / 2 * (c / l)) * l ^ 2) + 9 * δ ^ 2 := by field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 12 * δ)]
  calc D ≤ |D| := le_abs_self D
    _ ≤ _ := Real.abs_le_sqrt sq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R) (q l₁ l₂ : ℕ → ℕ)
def AsympMonotone (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev coordinateApproximation (v : Fin 3) (i : ℕ) : S.A.M.F := scaledCoordinateSumTriple S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.rho2 i) v
variable {S q l₁ l₂} {c : ℝ}

theorem AsympMonotone.ResidueVector (h : S.AsympMonotone q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.twentiethRoot i ^ 3 := by
  filter_upwards [h.2, S.eventually_lambda_bounds] with i hi hb
  obtain ⟨-, -, -, hq⟩ := hi
  obtain ⟨-, hlt⟩ := hb
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  push_cast
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ (S.lam i : ℝ) ^ 2 * (c * S.lam i) := by gcongr
    _ = c * (S.lam i : ℝ) ^ 3 := by ring
    _ ≤ c * R.twentiethRoot i ^ 3 := by
      have := h.1
      gcongr

theorem AsympMonotone.delta (h : S.AsympMonotone q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.rho2 i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.rho2 i ≤ 2 + 2 * c := by
  filter_upwards [h.ResidueVector, R.eventually_rho_bounds] with i hc hb
  obtain ⟨h1, h3, -⟩ := hb
  have hr : (0 : ℝ) < R.rho2 i := by exact_mod_cast h1
  refine ⟨by exact_mod_cast hr, ?_⟩
  have : ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) / R.rho2 i ≤ c := by
    rw [div_le_iff₀ hr]
    exact hc.trans (mul_le_mul_of_nonneg_left h3 h.1)
  rw [mul_div_assoc]
  linarith

theorem AsympMonotone.coordinate_bounds_and_support (h : S.AsympMonotone q l₁ l₂ c) (v : Fin 3) : S.HasEventualStepAndDegreeBounds 1 (S.coordinateApproximation q l₁ l₂ v) ∧
    ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted S.A.F (coordinatePairSupport (q i) (l₁ i) (l₂ i))) Unit ((S.coordinateApproximation q l₁ l₂ v i).step
        a) := by
  have key : ∀ᶠ i in (R.U : Filter ℕ), (S.A.isFiniteBasic (S.coordinateApproximation q l₁ l₂ v i) ∧
      LocalModels.IsIntegerStep (S.coordinateApproximation q l₁ l₂ v i) (1 * R.rho2 i) ∧
      S.d.D (S.coordinateApproximation q l₁ l₂ v i) ≤ R.twentiethRoot i ^ (22 + 1)) ∧
      ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted S.A.F (coordinatePairSupport (q i) (l₁ i) (l₂ i))) Unit ((S.coordinateApproximation q l₁ l₂ v
          i).step a) := by
    filter_upwards [h.2, h.ResidueVector, S.tendsto_lambda_ultrafilter.eventually_ge_atTop 1, R.eventually_le_twentieth_root (S.c₀ * (c + 2)),
        R.eventually_le_twentieth_root 1]
      with i hi hIndexBound22 hLamBound2 hEventually17 h1
    obtain ⟨hq, -, hNonzero, -⟩ := hi
    have hl : ((S.lam i : ℕ) : ℝ≥0) ≠ 0 := by
      have : S.lam i ≠ 0 := fun e => by norm_num [e] at hLamBound2
      exact_mod_cast this
    obtain ⟨fin, hD, word⟩ := discretize_rvFiltration_basic_and_deg (ρ := R.rho2 i) S.hA hl (triple_dependsOn_support (q := q i) (l₁ :=
        l₁ i) (l₂ := l₂ i) v)
    have norm2 := ((triple_pair_norms_and_gram S.A.toEquivariantModel (S.lam i) (q := q i) (l₁ := l₁ i) (l₂ :=
        l₂ i) (by omega) hNonzero).2 v).1
    rw [triple_eq_shiftedStep] at norm2
    simp only [FinitePlace2.coordinateApproximation, scaledCoordinateSumTriple, triple_eq_shiftedStep]
    refine ⟨⟨fin, by rw [one_mul]; exact isIntegerStep_discretize _ _, ?_⟩, word⟩
    set N := MetricCone.norm2 (component2 S.A.toEquivariantModel (S.lam i) (modularSumTriple (q i) (l₁ i) (l₂ i) v))
    have C0 := S.hA.nonneg
    have hOneLePowCube : 1 ≤ R.twentiethRoot i ^ 3 := one_le_pow₀ h1
    have hN : N + 1 ≤ (c + 2) * R.twentiethRoot i ^ 3 := by nlinarith [sq_nonneg (N - 1 / 2), h.1, norm2, hIndexBound22,
        hOneLePowCube]
    calc _ ≤ S.c₀ * (N + 1) := hD
      _ ≤ S.c₀ * ((c + 2) * R.twentiethRoot i ^ 3) := by gcongr
      _ = S.c₀ * (c + 2) * R.twentiethRoot i ^ 3 := by ring
      _ ≤ R.twentiethRoot i ^ (22 + 1) := mul_pow_le_pow_of_lt hEventually17 h1 (by norm_num)
  exact ⟨key.mono fun _ h => h.1, key.mono fun _ h => h.2⟩

theorem AsympMonotone.triple_pair_dist_isLittleO (h : S.AsympMonotone q l₁ l₂ c) : (fun i => dist (rationalTripleFiltration S.A (S.coordinateApproximation q l₁ l₂ · i))
    (scaledPairFiltration S.A.toEquivariantModel (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i :
        ℝ) := by
  set δ := 2 + 2 * c
  have t0 : Tendsto (fun i => (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp S.tendsto_lambda_ultrafilter
  have lim : Tendsto (fun i => √(12 * δ * √(9 / 2 * (c / S.lam i)) + 9 * (δ /
      S.lam i) ^ 2)) (R.U : Filter ℕ) (𝓝 0) := by
    have := ((((t0.const_mul c).const_mul (9 / 2)).sqrt.const_mul (12 * δ)).add
      (((t0.const_mul δ).pow 2).const_mul 9)).sqrt
    simpa [div_eq_mul_inv] using this
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [h.delta, h.2, S.tendsto_lambda_ultrafilter.eventually_gt_atTop 0,
      lim.eventually (eventually_le_nhds hε)]
    with i hd hi hl hφ
  obtain ⟨hq, ho, hNonzero, hL⟩ := hi
  have d := triple_pair_dist_sq_le S.hA hq ho hNonzero hd.1 hd.2
  have b := normalized_distance_le_of_sq_le (by exact_mod_cast hl) (by linarith [h.1] : (0 : ℝ) ≤
      δ) (by push_cast; exact hL) d
  push_cast at b
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact b.trans (mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg _))

theorem AsympMonotone.residue_zero_iff_exists_nsmul (h : S.AsympMonotone q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.IsAdmissibleExtension (y v)) {I : ℕ →
    Finset CoordSlot}
    (hI : ∀ i, Disjoint (I i) (coordinatePairSupport (q i) (l₁ i) (l₂ i)))
    (copyTailWeight : ∀ i v a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 →
             S.PrimeFiltrationFamily}
    (hw : ∀ v, S.ControlledApprox (fun p => S.A.restrictValue p.2 (y v p.1)) (w v)) :
    S.ControlledApprox (fun p => residueTripleFiltration S.A p.2 fun v => w v p ⊞₂ coordinateSumTriple (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1)
        (l₂ p.1) v)
      fun p => residueTripleFiltration S.A p.2 (w · p) ⊞₂ scaledPairFiltration (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) :=
          by
  have my := fun v => growth_bounds_of_admissible (hy v)
  have hW := fun v => (h.coordinate_bounds_and_support v).1
  have hw' : ∀ v, (fun p => dist (S.A.restrictValue p.2 (y v p.1)) (w v p)) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 :
      ℝ) := hw
  have he := ((IsLittleO.sum fun v (_ : v ∈ Finset.univ) => hw' v).const_mul_left 2).add
    ((S.const_isLittleO_lambda_at_primes (6 + 3 * (2 + 2 * c))).add (h.triple_pair_dist_isLittleO.comp_tendsto R.tendsto_fst_primesFilter))
  have ty := triple_growth_and_reduction_bounds (by norm_num) my
  have hLim := triple_growth_and_reduction_bounds (by norm_num) hW
  have one : ∀ {z : ℕ → S.A.M.F}, (∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (z i) ∧ LocalModels.IsIntegerStep (z i) (3 *
      (1 * R.rho2 i)) ∧
      S.d.D (z i) ≤ R.twentiethRoot i ^ 60) → ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (z i) ∧ LocalModels.IsIntegerStep (z i) (3 *
          R.rho2 i) ∧
      S.d.D (z i) ≤ R.twentiethRoot i ^ 60 := fun hz => hz.mono fun _ hi => by rwa [one_mul] at hi
  have bound : ∀ᶠ p in R.indexedPrimeFilter, dist (residueTripleFiltration S.A p.2 fun v => w v p ⊞₂ coordinateSumTriple (S.A.res p.2) (S.lam p.1) (q
      p.1) (l₁ p.1) (l₂ p.1) v)
      (residueTripleFiltration S.A p.2 (w · p) ⊞₂ scaledPairFiltration (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) ≤
      2 * ∑ v, dist (S.A.restrictValue p.2 (y v p.1)) (w v p) + ((6 + 3 * (2 + 2 * c)) +
        dist (rationalTripleFiltration S.A (S.coordinateApproximation q l₁ l₂ · p.1)) (scaledPairFiltration S.A.toEquivariantModel (S.lam p.1) (q p.1) (l₁ p.1)
            (l₂ p.1))) := by
    filter_upwards [R.tendsto_fst_primesFilter.eventually h.delta, R.tendsto_fst_primesFilter.eventually h.2,
      R.tendsto_fst_primesFilter.eventually (eventually_all.2 my),
          R.tendsto_fst_primesFilter.eventually (eventually_all.2 fun v => (h.coordinate_bounds_and_support v).2),
      eventually_all.2 fun v => eventually_reduce_box_dist_le_one (my v).eventually_integer_step_three_mul (hW v).eventually_integer_step_three_mul, ty.2,
      (triple_growth_and_reduction_bounds (le_refl 2) fun v => (my v).box (hW v)).2, eventually_reduce_box_dist_le_one (one ty.1) (one hLim.1)]
      with p hd hi hyi hfw h₁ h₄ h₂ h₃
    obtain ⟨hq, -, hNonzero, -⟩ := hi
    have add := triple_box_of_disjoint_support (ρ := R.rho2 p.1) (fun v => by simpa using (hyi v).2.1) (fun v => isIntegerStep_discretize
        _ _) (hI p.1)
      (copyTailWeight p.1) hfw
    have := reduced_triple_box_dist_le p.2 (y := (y · p.1)) (f := (S.coordinateApproximation q l₁ l₂ · p.1))
      (u := scaledPairFiltration S.A.toEquivariantModel (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (f' :=
          coordinateSumTriple S.A.toEquivariantModel (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (w := (w · p)) add
      (fun v => (coordinate_approx_dist_le (by omega) hNonzero hd.1 v).trans hd.2) h₁ h₂ h₃ h₄
    simpa only [reduce_triple_filtration, reduce_scaledPairFiltration] using this
  exact IsBigO.trans_isLittleO (.of_bound' (bound.mono fun p hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
end FinitePlace2

end AuxiliaryTheory.GrowthScaleModels
