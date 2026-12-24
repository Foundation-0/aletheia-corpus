/- Reading edition
Defines a frame approximation property for combination systems over finite sets of
separated intervals and proves existence, transfer along cores, and a separated scale
approximation from degree estimates.

In separated_approx_of_degree_estimates, the tower lemma supplies one exponent c
for all levels before the scale J and the interval centres are chosen. For each
large enough b the conclusion uses the same C in two places. Taking C at least
10 * ((n + 4) * C₀ + 21) makes C * log J ≤ z strong enough to apply the lift
at scale (J, l). Taking C at least b * c absorbs its additive error because
l ^ c ≤ ((log J) ^ b) ^ c = (log J) ^ (b * c). The maximum meets both needs.

The combination systems are chosen for all eligible primes before l, j and L.
Only then does the proof take the site at l from each system to form the
structural data for the lift. The witness y and exceptional primes can depend
on this later choice.
-/

module
public import P.CoordinateModels.E.ExtendedRepresentationModels
public import P.PrimeCoordinates.S.SeparatedScaleApproximationPropertyPart2
public import P.PrimeCoordinates.S.SteppedTowerConstantsAndGeodesicMixing
import P.CoordinateModels.L.LiftingOrderedLevelsToGreaterDepth
import P.PrimeCoordinates.N.NontrivialPrimeFieldClosureElement
import P.PrimeCoordinates.M.ModularReductionLevelLift
import P.PrimeCoordinates.G.GeodesicMixRowInterpolation
import P.PrimeCoordinates.B.BoundedInputLiftInduction
import P.PrimeCoordinates.B.BoxLawLiftInductionStep
import all P.PrimeCoordinates.I.IntervalModelToAuxiliaryStructure
import all P.PrimeCoordinates.U.UniformTowerBoxLiftBounds
@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates

def intervalFirstMomentSum (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (upperWindow η l ^ 2 - lo η l ^ 2) / 2
def intervalLengthSum (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (upperWindow η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def HasFrameApproximation (𝒥 : CombinationSystem W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, upperWindow η l ≤ lam) →
    ∃ ζ : GrowthScaleModels.PrimePowerCombination W n,
    GrowthScaleModels.PrimePowerCombinationLaws ζ (intervalFirstMomentSum η Λ) (intervalLengthSum η Λ) lam ∧ IsAdmissibleZeta ζ (intervalFirstMomentSum η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n))
      (a : σ × Fin n → ℝ≥0),
      Uniform2 (fun ω α => E α ω) →
      dist (ζ E a) (GrowthScaleModels.schemeTensor 𝒥 E a) ^ 2 ≤
        n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * dyadicScale η))

theorem exists_lifted_interval_model [W.IsDense] {D : WeightedSupportSystem W} {l : ℝ} (h : PrimeCoordinates.WindowBounds p η l)
    (L : OrderedLevels D η l) (n : ℕ) :
    ∃ T : IntervalDimensionModel D n η l, ∀ j, T.G j = (L.G j).up n :=
  WeightedStepFiberCompatibility.nonempty_interval_dimension_model h L n

private def shiftedUnitUnion (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, joinShiftedUnit η l

private theorem interval_union_is_open : IsOpen (shiftedUnitUnion η Λ) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem interval_sq_gap_pos {l : ℝ} (h : PrimeCoordinates.WindowBounds p η l) :
    0 < (upperWindow η l ^ 2 - lo η l ^ 2) / 2 := by
  have hLPos : (0 : ℝ) < l := by linarith [h.one_le_scale]
  rw [upperWindow, lo]; nlinarith [mul_pos (mul_pos hLPos hLPos) h.hEtaPos, sq_nonneg (l * η)]

omit [NeZero p] in
private theorem within_bounds_of_window_union (h : DigitCombination.SeparatedWindows p η Λ) (hNonzero : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam) :
    withinBounds p (indicatorWeight (shiftedUnitUnion η Λ)) lam := by
  refine ⟨isWindowWeight_identityIndicator interval_union_is_open.measurableSet (Set.iUnion₂_subset hI), fun μ => ?_, ?_⟩
  · by_cases hμ : μ ∈ shiftedUnitUnion η Λ
    · obtain ⟨l, hl', hMuMemComponent⟩ := Set.mem_iUnion₂.1 hμ
      rw [indicatorWeight, Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe]
      exact hMuMemComponent.2.le.trans (hl l hl')
    · rw [indicatorWeight, Set.indicator_of_notMem hμ]; exact zero_le
  · have k : logInner p (indicatorWeight (shiftedUnitUnion η Λ)) (indicatorWeight (shiftedUnitUnion η Λ)) = _ := (routing_union_moments h hl).1
    rw [k]
    exact Finset.sum_pos (fun l hl' => interval_sq_gap_pos (h.par l hl')) hNonzero

open Classical in
private theorem frame_approximation_of_scheme [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
    (h : DigitCombination.SeparatedWindows p η Λ) (L : ∀ l : Λ, OrderedLevels D η l) (𝒥 : CombinationSystem W n η Λ)
    (e : ∀ (l : Λ) (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        ((L l).G (j + 1)).up n E) :
    HasFrameApproximation 𝒥 := by
  intro hNonzero hI lam hl
  have ok := within_bounds_of_window_union h hNonzero hI hl
  obtain ⟨k, k₁, hScaleSpec⟩ := routing_union_moments h hl
  refine ⟨S.primePowerCombination (indicatorWeight (shiftedUnitUnion η Λ)) n, by rw [intervalFirstMomentSum, intervalLengthSum, ← k, ← k₁]; exact S.scheme_tensor_admissible ok.pf ok.le,
    by rw [intervalFirstMomentSum, ← k]; exact S.exact interval_union_is_open (Set.iUnion₂_subset hI) ok n, fun E a hE => ?_⟩
  rw [S.schemeTensor_eq_window_comb hI 𝒥 (fun l j E hE => (e l j E hE).trans (S.link η l (h.par l l.2) (hI l l.2)
    (L l) (j + 1) _ (RowInterpolation.nondegenerate_reduce (Nat.succ_le_of_lt j.2) hE)).symm) hE a]
  exact (S.dist_sq_comb_le ok.pf (isWindowWeight.sum2 fun l hl => (isWindowWeight_windowIndicator (hI l hl)).smul _) hE a).trans
    (mul_le_mul_of_nonneg_left hScaleSpec (by positivity))

private theorem HasFrameApproximation.transfer_along_core_comb (c : Core W) {𝒥 : CombinationSystem c.W' n η Λ} (h : HasFrameApproximation 𝒥)
    {targetSystem : CombinationSystem W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → SampleDomain → ZMod (p ^ n)) a,
      targetSystem.comb E a = c.shiftIncrement (𝒥.comb E a)) :
    HasFrameApproximation targetSystem := by
  intro hNonzero hI lam hl
  obtain ⟨ζ, hz, hx, hd⟩ := h hNonzero hI lam hl
  refine ⟨pushforwardFrame c ζ, frame_laws_pushforward c hz, IsAdmissibleZeta.shiftIncrement c hx, fun E a hE => ?_⟩
  rw [GrowthScaleModels.schemeTensor, e]
  exact (c.isometry_pushforward.dist_eq _ _).symm ▸ hd E a hE

open Classical in
theorem exists_combination_with_frame_approx (W : ResidueClosureModel p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η)
    (h4 : η < 1 / 4) (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p)
    (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : CombinationSystem W n η Λ, (𝒥.SatisfiesFiberIdentity ∧ HasFrameApproximation 𝒥) ∧ ∀ l : Λ, ∃ S : ImportedHeightTransferSite W n l η,
      ∀ (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        S.shiftIncrement (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := exists_dense_core (exists_ne_zero_and_ne_one p) W
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := c.W')
  obtain ⟨S⟩ := scheme_nonempty D hp
  have par : ∀ l ∈ Λ, PrimeCoordinates.WindowBounds p η l := fun l hl' =>
    PrimeCoordinates.WindowBounds.of_two_le hp h0 h4 (hl l hl').1 (hl l hl').2
  let L : ∀ l : Λ, OrderedLevels D η l := fun l => (exists_lp_isometry_of_opposite_pairs (par l l.2)).some
  choose T hT using fun l : Λ => exists_lifted_interval_model (par l l.2) (L l) n
  obtain ⟨𝒥, hFamilySpec, unit⟩ := exists_system_recovering_tower par hd T hp ⟨h0, h4⟩
  obtain ⟨targetSystem, hWitnessSpec, he⟩ := c.exists_pushforward_combination_family 𝒥 hFamilySpec
  refine ⟨targetSystem, ⟨hWitnessSpec, HasFrameApproximation.transfer_along_core_comb c (frame_approximation_of_scheme S ⟨par, hd⟩ L 𝒥
    fun l j E hE => (unit l j E hE).trans (by rw [hT l])) he⟩, fun l => ?_⟩
  let site : ImportedHeightTransferSite W n l η :=
    { W := c.W'
      φ := c.φ
      size2 := c.size2 Unit
      pushforward_action := c.g
      mapAdaptedPath := c.F
      T := toFiniteFieldModel (T l) (par l l.2) }
  refine ⟨site, fun j E hE => ?_⟩
  rw [he]
  exact congrArg c.shiftIncrement (unit l j E hE)

end Prime

theorem separated_approx_of_degree_estimates {A : ArithmeticModel} (d : DegreeTheory A) {C} (h : d.DegreeEstimates C) :
    SeparatedScaleApproximation d fun p _ _ _ 𝒥 => HasFrameApproximation (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := exists_uniform_tower_approx_exponent (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := eventually_of_lambda_in_log_pow_band (hc.and ((eventually_size_and_log_bounds n (by omega : 1 ≤ C₀)).and (eventually_mul_lambda_pow_le_J 2 1)))
  refine ⟨max b₀ 2, fun b hb' => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b (le_of_max_le_left hb'), eventually_ge_atTop 7,
    Real.tendsto_log_atTop.eventually_ge_atTop 3] with J hIndexJ hJGrowth hThreeLeLogJ Λ hΛ hdisj
  set η := (Real.log J)⁻¹ ^ 2 with hη
  have hTwoLeB : 2 ≤ b := le_of_max_le_right hb'
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have hNineLeLogJPow : 9 ≤ Real.log J ^ b := le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) hTwoLeB)
  have hEtaLtQuarter : η < 1 / 4 := by
    rw [hη, inv_pow]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; nlinarith)
  have hLambdaBounds : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ J := fun l hl => by
    have := (hIndexJ l (hΛ l hl).1 (hΛ l hl).2).2.2
    rw [pow_one] at this
    exact ⟨by linarith [(hΛ l hl).1], this⟩
  have ex := fun (p : Nat.Primes) (hp : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    exists_combination_with_frame_approx (A.res p) n η Λ (by positivity) hEtaLtQuarter
      (fun l hl => ⟨(hLambdaBounds l hl).1, (hLambdaBounds l hl).2.trans (hJC.trans hp)⟩) hdisj
      (by exact_mod_cast (show (7 : ℝ) ≤ (p : ℕ) by linarith))
  choose 𝒥 hMeasurable3 site hScaleInv using ex
  refine ⟨𝒥, fun p h h' => hMeasurable3 p h h', fun l j z L hz hz' hL => ?_⟩
  have P := hIndexJ l (hΛ l l.2).1 (hΛ l l.2).2
  let 𝒮 : StructuralData A n C₀ ⟨J, l⟩ := fun q => site q.1 q.2.1 q.2.2 l
  have hTenMulScaleLeZ : 10 * Sc.logSizeBound ⟨J, l⟩ n C₀ ≤ z := by
    have h4 : Sc.logSizeBound ⟨J, l⟩ n C₀ ≤ ((n + 4) * C₀ + 21) * Real.log J := P.2.1.2.1
    have := mul_le_mul_of_nonneg_right (show (10 * ((n + 4) * C₀ + 21) : ℝ) ≤
      (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) by exact_mod_cast le_max_right _ _)
      (show 0 ≤ Real.log J by linarith)
    linarith
  obtain ⟨y, hy, hlift⟩ := P.1 j 𝒮 z hTenMulScaleLeZ hz' L hL
  obtain ⟨badLocus, hcard, hLiftSpec⟩ := hlift
  have hLCastNonneg : 0 ≤ (l : ℝ) := by linarith [(hΛ l l.2).1]
  refine ⟨y, badLocus, hy.fin, hy.mean, ?_, ?_, ?_, hcard, fun p h h' hp E I hE hIAux hLiftAux hpr => ?_⟩
  · exact hy.range.2 _ (by simp only [Sc.t]; linarith)
  · exact (hy.range.mono (show (⟨J, l⟩ : Sc).t + 1 ≤ Real.log J + 2 by
      simp only [Sc.t]; linarith)).1
  · refine hy.ht.trans ?_
    have e : Sc.residueRatio ⟨J, l⟩ * (((j : ℕ) + 1 : ℕ) : ℝ) * z =
        (1 + 3 / √(Real.log J)) * (j + 1) * lo η l * dyadicScale η * z := by
      simp only [Sc.residueRatio, Sc.t, Sc.etaOfScale]; push_cast; ring
    rw [e]
    gcongr
    calc (l : ℝ) ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ hLCastNonneg (hΛ l l.2).2 c
      _ = Real.log J ^ (b * c) := (pow_mul _ _ _).symm
      _ ≤ Real.log J ^ _ := pow_le_pow_right₀ (by linarith) (by exact_mod_cast le_max_left _ _)
  · have dep : DependsOn (fun ω => E ω ≠ (L ω : ZMod ((p : ℕ) ^ n))) (I : Set CoordSlot) :=
      fun ω ω' e => by simp only [dependsOn_iff_kerOn.2 hIAux e, dependsOn_iff_kerOn.2 hLiftAux e]
    have hat : PrimePowerApproximation ⟨J, l⟩ E L := ⟨hE, by
      simpa [project2, prob_eq_local dep] using hpr⟩
    rw [hScaleInv p h h' l j E hE]
    refine (hLiftSpec ⟨p, h, h'⟩ hp E hat).trans ?_
    simp only [Sc.invLogPow, Sc.t]
    linarith [show (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 by positivity]

end AuxiliaryTheory.CoordinateModels
