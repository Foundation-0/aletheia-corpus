/- Reading edition
Shows residue triple filtrations of controlled approximations stay controlled, constructs
prime power approximations of two-component families, and combines these to prove a
numerical inequality involving the triple norm limit.
-/

module
public import P.Auxiliary.T.TripleNormLimitAndShearStep
public import P.Auxiliary.P.PrimePowerShiftInequality
public import P.Auxiliary.H.HeightModelWeightsAndGramDistances
import P.Auxiliary.E.EntropyLogarithmicErrorBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
private theorem controlledApprox_residueTriple {w w' : Fin 3 → S.PrimeFiltrationFamily} (h : ∀ v, S.ControlledApprox (w v) (w' v)) :
    S.ControlledApprox (fun p => residueTripleFiltration S.A p.2 (w · p)) fun p => residueTripleFiltration S.A p.2 (w' · p) := by
  refine IsBigO.trans_isLittleO (g := fun p => ∑ v, dist (w v p) (w' v p)) (.of_bound' (.of_forall fun p => ?_))
    (IsLittleO.sum (s := Finset.univ) fun v _ => h v)
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
  exact (dist_and_norm_charPGlued_le (S.A.res p.2).mass p.2 standardThreePoints_injective (w · p) (w' · p) _).1

theorem controlled_triple_filtration_reduction {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.IsAdmissibleExtension (y v)) :
    S.ControlledApprox (fun p => S.A.restrictValue p.2 (S.degree_blockSum_ge (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _) (fun v => S.A.restrictValue p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine controlledApprox_of_dist_le_one (((triple_growth_and_reduction_bounds (k := 1) (by norm_num) fun v => growth_bounds_of_admissible (h v)).2).mono fun p hp => ?_)
  convert hp using 3
  exact triple_eq_of_fin_three fun v => y v p.1

theorem exists_independent_pair_approximation {Z : Fin 2 → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.PrimePowerApproximation Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.indexedPrimeFilter, Indep (fun ω α => E p α ω) (PrimeCoordinates.pair2 (natCoordinate (q p.1) (l₁ p.1)) (natCoordinate (q p.1) (l₂ p.1)))) ∧
      S.ControlledApprox (fun p => perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _)
          (fun v => zetaSumTriple (S.ζ p) (E p) v ⊞₂ coordinateSumTriple (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _) (zetaSumTriple (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ scaledPairFiltration (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness hDataZ.1 hDataZ.prime_power_equidistribution
  obtain ⟨PeriodMethod, hIE⟩ := hE.exists_injective_variable_code
  choose q odd hq using fun i => exists_odd_nat_near (R.J i * (2 * R.P₀ i) ^ R.n)
  choose Iy hIySpec using fun v i => ((S.rep_spec2 (S.processSumTriple Z v)).1.fin i).exists_on
  let I i := PeriodMethod i ∪ Finset.univ.biUnion fun v => Iy v i
  choose l₁ l₂ hNonzero hd using fun i => exists_injective_variable_code (q i) (I i)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i * (2 * R.P₀ i) ^ R.n :=
    (R.tendsto_scale_atTop.eventually_gt_atTop 0).mono fun i h =>
      mul_pos h (pow_pos (mul_pos two_pos (Nat.cast_pos.2 (Nat.ceil_pos.2 (pow_pos h 10)))) _)
  have hq' := pos.mono fun i h => hq i h
  have mod : S.AsympMonotone q l₁ l₂ (11 * R.n + 2) := ⟨by positivity, by
    filter_upwards [hq', GrowthScale.eventually_log_q_le_log_J_mul (hq'.mono fun i h => h.2.2), S.eventually_lambda_bounds] with i h hl hLamLowerBound
    exact ⟨h.1, odd i, hNonzero i, hl.trans (mul_le_mul_of_nonneg_left hLamLowerBound.1 (by positivity))⟩⟩
  refine ⟨q, l₁, l₂, E, hE, hq'.mono fun i h => ⟨hNonzero i, h.2⟩, ?_, ?_⟩
  · filter_upwards [hIE] with p hp
    exact PrimeCoordinates.indep_of_disjoint_supports hp pair_dependsOn_support
      ((hd p.1).mono_left Finset.subset_union_left)
  · exact mod.residue_zero_iff_exists_nsmul (y := fun v => S.rep (S.processSumTriple Z v)) (fun v => (S.rep_spec2 _).1) hd
      (fun i v => hIySpec v i (I i) ((Finset.subset_biUnion_of_mem (fun v => Iy v i) (Finset.mem_univ v)).trans
        Finset.subset_union_right))
      fun v => S.controlledApprox_form_reduction hDataZ hz hE v

theorem tendsto_interpolation_norm {Z : Fin 2 → IntegerProcess} {z} (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.PrimePowerApproximation Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => MetricCone.norm2 (perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _)
        (zetaSumTriple (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.indexedPrimeFilter
      (𝓝 (S.tripleNormLimit (S.exists_geometric_base_change.ζ 1 (Z 0)) (S.exists_geometric_base_change.ζ 1 (Z 0 + Z 1)) (S.exists_geometric_base_change.ζ 1 (Z 1)))) := by
  have rep := fun v => S.rep_spec2 (S.processSumTriple Z v)
  have lim : Tendsto (fun p : ℕ × Nat.Primes => MetricCone.norm2 (S.A.restrictValue p.2 (S.degree_blockSum_ge (S.rep (S.processSumTriple Z 0) p.1)
      (S.rep (S.processSumTriple Z 1) p.1) (S.rep (S.processSumTriple Z 2) p.1))) / S.lam p.1) R.indexedPrimeFilter
      (𝓝 (S.tripleNormLimit (S.processSumTriple Z 0) (S.processSumTriple Z 1) (S.processSumTriple Z 2))) :=
    ((S.tendsto_tripleNormLimit (rep 0) (rep 1) (rep 2)).comp R.tendsto_fst_primesFilter).congr fun p => by
      simp only [Function.comp_apply, ArithmeticModel.norm_reduce]
  exact ((S.controlled_triple_filtration_reduction (y := fun v => S.rep (S.processSumTriple Z v)) fun v => (rep v).1).trans
    (S.controlledApprox_residueTriple fun v => S.controlledApprox_form_reduction hDataZ hz hE v)).tendsto_scaled_norm lim

theorem posHyp (hn : 0 < R.n) : ∀ (Z : Fin 2 → IntegerProcess) z, R.JointBoxLaw Z z → (∀ α, 0 < R.budget (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.tripleNormLimit (S.exists_geometric_base_change.ζ 1 (Z 0)) (S.exists_geometric_base_change.ζ 1 (Z 0 + Z 1)) (S.exists_geometric_base_change.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z hDataZ _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, hzSpec⟩ := S.exists_independent_pair_approximation hDataZ hz
  set h0 : S.PrimeFiltrationFamily := fun p => perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _) (zetaSumTriple (S.ζ p) (E p))
    (0 : AlgebraicClosure (ZMod p.2))
  set fs : S.PrimeFiltrationFamily := fun p => scaledPairFiltration (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)
  set e : ℕ × Nat.Primes → ℝ := fun p => dist (perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (zeroOneInfinity _)
    (fun v => zetaSumTriple (S.ζ p) (E p) v ⊞₂ coordinateSumTriple (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
    (0 : AlgebraicClosure (ZMod p.2))) (h0 p ⊞₂ fs p)
  set N : ℕ × Nat.Primes → ℝ := fun p => MetricCone.norm2 (h0 p)
  set g : ℕ × Nat.Primes → ℝ := fun p => √(1 / R.twentiethRoot p.1)
  set k : ℕ × Nat.Primes → ℝ := fun p => S.numerator p.1 / (S.lam p.1 : ℝ) ^ 2
  have hEventually := R.tendsto_fst_primesFilter.eventually ((hq.and (R.tendsto_scale_atTop.eventually_ge_atTop 2)).and
    ((S.eventually_entropy_error_bounds (by positivity) (GrowthScale.eventually_log_q_le_log_J_mul (hq.mono fun i h => h.2.2))).and
      (S.tendsto_lambda_ultrafilter.eventually_gt_atTop 0)))
  have ev : ∀ᶠ p in R.indexedPrimeFilter, (2 * k p - 3 / 2 * (S.kappa42 p.1 / S.lam p.1)) * R.n ≤ √(R.n * k p) *
      (2 * √(Real.log 2) + 2 * (e p / S.lam p.1 + √(5 * (R.n * k p) - (N p / S.lam p.1) ^ 2))) +
      30 * (g p * √(R.n * k p) + g p) := by
    filter_upwards [S.scheme_tensor_admissible, hE.1, hi, hEventually, tendsto_comap.eventually R.eventually_mem_primeWindow]
      with p hζ hu hind ⟨⟨⟨hNonzero, hProductLeQ, _⟩, hSum8⟩, ⟨hFixed7, fL⟩, lp⟩ joinShiftedUnit
    have hBound := (R.mem_coefficient_window_iff joinShiftedUnit (by linarith)).2.2.2
    have pow : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by gcongr; exact_mod_cast hBound
    have one : (1 : ℝ) ≤ (2 * R.P₀ p.1) ^ R.n :=
      one_le_pow₀ (by exact_mod_cast (p.2.2.two_le.trans hBound).trans' (by norm_num))
    have hTwoLeQ : 2 ≤ q p.1 := by exact_mod_cast hSum8.trans ((le_mul_of_one_le_right (by linarith) one).trans hProductLeQ)
    have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      nlinarith
    have key := prime_power_shift_inequality hζ hu hTwoLeQ hNonzero hind hε (one_div_le_one_div_of_le (by norm_num) hSum8) le_rfl
    have hP := weighted_pair_of_combination_laws hζ hu
    dsimp only at hP
    have hEstimate := normalize_prime_power_inequality (l := ((S.lam p.1 : ℝ≥0) : ℝ)) (e := e p) (N := N p) (by exact_mod_cast lp) hFixed7 fL
      (key.trans (by
        gcongr
        calc _ ≤ e p + dist (h0 p ⊞₂ fs p) (weightedPairCombination (S.ζ p) (E p) ⊞₂ fs p) := dist_triangle _ _ _
          _ ≤ e p + dist (h0 p) (weightedPairCombination (S.ζ p) (E p)) := by
            gcongr
            exact (dist_box_eq_of_compatible _ _ _ _).trans_eq (by rw [dist_self, add_zero])
          _ ≤ _ := by gcongr; exact (le_abs_self _).trans (Real.abs_le_sqrt hP)))
    simpa only [NNReal.coe_natCast] using hEstimate
  have kl : Tendsto k R.indexedPrimeFilter (𝓝 S.κ) := S.tendstoKappa.comp R.tendsto_fst_primesFilter
  have hTendsZero : Tendsto g R.indexedPrimeFilter (𝓝 0) := R.tendsto_sqrt_inv_twentieth_root.comp R.tendsto_fst_primesFilter
  have sq := (kl.const_mul (R.n : ℝ)).sqrt
  have lhs := ((kl.const_mul 2).sub ((S.tendstoRatio.comp R.tendsto_fst_primesFilter).const_mul (3 / 2))).mul_const (R.n : ℝ)
  have rhs := (sq.mul ((tendsto_const_nhds (x := 2 * √(Real.log 2))).add ((hzSpec.tendsto_div_nhds_zero.add
    ((((kl.const_mul (R.n : ℝ)).const_mul 5).sub ((S.tendsto_interpolation_norm hDataZ hz hE).pow 2)).sqrt)).const_mul 2))).add
    (((hTendsZero.mul sq).add hTendsZero).const_mul 30)
  simpa only [zero_add, zero_mul, add_zero, mul_zero] using le_of_tendsto_of_tendsto lhs rhs ev
end FinitePlace2

end AuxiliaryTheory.GrowthScaleModels
