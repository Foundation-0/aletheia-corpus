/- Reading edition
Controls the steps and support of coordinate filtrations and proves that their triple
combination approximates the scaled pair filtration with error negligible relative to λ.
-/

module

public import P.Auxiliary.P.PrimePowerApproximationOfThreeForms

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

theorem normalized_distance_le_of_sq_le {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace AdmissibleModelData
variable {R : GrowthScale} (S : AdmissibleModelData R) (q l₁ l₂ : ℕ → ℕ)
def AsympMonotone (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev coordinateApproximation (v : Fin 3) (i : ℕ) : S.A.M.F := scaledCoordinateSumTriple S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.rho2 i) v
variable {S q l₁ l₂} {c : ℝ}

theorem AsympMonotone.ResidueVector (h : S.AsympMonotone q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.twentiethRoot i ^ 3 := by
  filter_upwards [h.2, S.eventually_lambda_bounds] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem AsympMonotone.delta (h : S.AsympMonotone q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.rho2 i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.rho2 i ≤ 2 + 2 * c := by
  filter_upwards [h.ResidueVector, R.eventually_rho_bounds] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith

theorem AsympMonotone.coordinate_bounds_and_support (h : S.AsympMonotone q l₁ l₂ c) (v : Fin 3) : S.HasEventualStepAndDegreeBounds 1 (S.coordinateApproximation q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted S.A.F (coordinatePairSupport (q i) (l₁ i) (l₂ i))) Unit ((S.coordinateApproximation q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.ResidueVector, S.tendsto_lambda_ultrafilter.eventually_gt_atTop 0, R.eventually_le_twentieth_root c, R.eventually_le_twentieth_root (2 * S.c₀), R.eventually_le_twentieth_root 1] with
    i ⟨hDeltaLe4, _, hl, _⟩ hc relativeMass hScaledBound hcPrimePos t1
  obtain ⟨f, hD, w⟩ := discretize_rvFiltration_basic_and_deg (ρ := R.rho2 i) (l := S.lam i) S.hA (by exact_mod_cast relativeMass.ne')
    (triple_dependsOn_support (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← triple_eq_shiftedStep] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact isIntegerStep_discretize _ _, hD.trans ?_⟩, w⟩
  have hNormLe : MetricCone.norm2 (tripleFiltration S.A.toEquivariantModel (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.twentiethRoot i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [((triple_pair_norms_and_gram _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (mul_pow_le_pow_of_lt hScaledBound t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.twentiethRoot i ^ 2 + R.twentiethRoot i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.twentiethRoot i ^ 2 := by ring
    _ ≤ _ := mul_pow_le_pow_of_lt hcPrimePos t1 (by norm_num)

theorem AsympMonotone.triple_pair_dist_isLittleO (h : S.AsympMonotone q l₁ l₂ c) : (fun i => dist (rationalTripleFiltration S.A (S.coordinateApproximation q l₁ l₂ · i))
    (scaledPairFiltration S.A.toEquivariantModel (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendsto_lambda_ultrafilter.const_div_atTop c
    have h₂ := S.tendsto_lambda_ultrafilter.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendsto_lambda_ultrafilter.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨hDeltaLe4, odd, hl, hq⟩ ⟨r, hδ⟩ relativeMass small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  exact (normalized_distance_le_of_sq_le relativeMass (by linarith [h.1]) hq (triple_pair_dist_sq_le S.hA hDeltaLe4 odd hl r hδ)).trans (by gcongr)

theorem AsympMonotone.residue_zero_iff_exists_nsmul (h : S.AsympMonotone q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.IsAdmissibleSeq (y v)) {I : ℕ → Finset CoordSlot}
    (hI : ∀ i, Disjoint (I i) (coordinatePairSupport (q i) (l₁ i) (l₂ i)))
    (copyTailWeight : ∀ i v a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.PrimeFiltrationFamily}
    (hw : ∀ v, S.ControlledApprox (fun p => S.A.reduceFiltration p.2 (y v p.1)) (w v)) :
    S.ControlledApprox (fun p => residueTripleFiltration S.A p.2 fun v => w v p ⊞₂ tripleFiltration (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
      fun p => residueTripleFiltration S.A p.2 (w · p) ⊞₂ scaledPairFiltration (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) := by
  have my := fun v => growth_bounds_of_admissible (hy v)
  have hRow := fun v => (h.coordinate_bounds_and_support v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), rationalTripleFiltration S.A (fun v => y v i ⊞₂ S.coordinateApproximation q l₁ l₂ v i) =
      rationalTripleFiltration S.A (y · i) ⊞₂ rationalTripleFiltration S.A (S.coordinateApproximation q l₁ l₂ · i) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 hRow, eventually_all.2 fun v => (h.coordinate_bounds_and_support v).2] with i my hRow wf
    exact triple_box_of_disjoint_support (fun v => (my v).2.1) (fun v => (hRow v).2.1) (hI i) (copyTailWeight i) wf
  have h₁ := eventually_all.2 fun v => eventually_reduce_box_dist_le_one (my v).deriv_le_of_monomial_bound (hRow v).deriv_le_of_monomial_bound
  have h₂ := (triple_growth_and_reduction_bounds le_rfl fun v => (my v).box (hRow v)).2
  obtain ⟨ty, h₄⟩ := triple_growth_and_reduction_bounds one_le_two my
  have hTwoLe := (triple_growth_and_reduction_bounds one_le_two hRow).1
  simp only [one_mul] at ty hTwoLe
  have h₃ := eventually_reduce_box_dist_le_one ty hTwoLe
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.reduceFiltration p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (rationalTripleFiltration S.A (S.coordinateApproximation q l₁ l₂ · p.1)) (scaledPairFiltration S.A.toEquivariantModel (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.const_isLittleO_lambda_at_primes _).add (h.triple_pair_dist_isLittleO.comp_tendsto R.tendsto_fst_primesFilter))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendsto_fst_primesFilter.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨hDeltaLe4, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← reduce_scaledPairFiltration]
  simp only [← reduce_triple_filtration]
  exact (reduced_triple_box_dist_le p.2 add (fun v => (coordinate_approx_dist_le (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end AdmissibleModelData

end AuxiliaryTheory.GrowthScaleModels
