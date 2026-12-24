/- Reading edition
Defines the scale parameter from log J, prime counts in a window, good approximations and
certificate structures, then assembles hypotheses into approximating filtrations with
controlled height and reduction errors.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLawsPart3
public import P.PrimeCoordinates.C.CombinationSystemConstraintsPart2
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
public import P.Auxiliary.M.ModularEquidistributionTools
public import P.Auxiliary.S.SumCertificatesForFiltrationSums
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxesPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ScaleAssembly
open MetricCone

theorem loc_sample (z : ℝ) : Loc (PrimeCoordinates.centeredCoord z 0) := by
  exact ⟨_, PrimeCoordinates.centeredCoord_dependsOn_singleton z 0⟩
theorem dependence_sample_nonpos {z : ℝ} (hz : 0 ≤ z) : totalVariationDistance (pairConsistencyIndicator.map (PrimeCoordinates.centeredCoord z 0)) (uniformExpIntervalMeasure z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := PrimeCoordinates.centeredCoord_nearly_uniform (J := 0) le_rfl hz 0
  have hm := measurable_of_local (loc_sample z)
  refine tvDist_le_of_real_le_add fun A => ?_
  have e := h A
  have c : (↑(PiMeasureBox.box z) ∩ A : Set ℤ) = ↑((PiMeasureBox.box z).filter (· ∈ A)) :=
    by ext; simp
  rw [inv_zero, zero_pow (by norm_num), abs_nonpos_iff, sub_eq_zero,
    ← PrimeCoordinates.prob_eq_local (I := I) (A := fun ω => PrimeCoordinates.centeredCoord z 0 ω ∈ A)
      fun x y hxy => by beta_reduce; rw [PrimeCoordinates.dependsOn_iff_kerOn.2 hI hxy]] at e
  rw [map_measureReal_apply hm (.of_discrete), add_zero, PiMeasureBox.box_measure_eq_uniform,
    uniformOn_real_eq_ncard_div (Finset.finite_toSet _), c, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine e.le.trans_eq ?_
  congr 1
  have := Int.floor_nonneg.2 (Real.exp_pos z).le
  rw [PiMeasureBox.box, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; ring
theorem exists_nondegenerate_approx (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → SampleDomain → ZMod q,
    (Uniform2 fun ω α => E α ω) ∧
    (0 ≤ z → (prob fun ω => ∃ α, E α ω ≠ (PrimeCoordinates.centeredCoord z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  obtain ⟨E, hE, hpr⟩ := ModularEquidistribution.exists_uniform_coupling (σ := Unit) (q := q) fun _ => loc_sample z
  refine ⟨E, hE, fun hz => hpr.trans ?_⟩
  have hq : 1 ≤ q := NeZero.one_le
  have := isProbabilityMeasure_uniformMod (u := q) (by exact_mod_cast hq)
  have hm := measurable_of_local (loc_sample z)
  have e : (pairConsistencyIndicator.map fun ω (_ : Unit) => PrimeCoordinates.centeredCoord z 0 ω) =
      (pairConsistencyIndicator.map (PrimeCoordinates.centeredCoord z 0)).map fun x (_ : Unit) => x :=
    (Measure.map_map (Measurable.of_eval fun _ => measurable_id) hm).symm
  have law : totalVariationDistance (pairConsistencyIndicator.map fun ω (_ : Unit) => PrimeCoordinates.centeredCoord z 0 ω)
      (Measure.pi fun _ => uniformExpIntervalMeasure z) ≤ 0 := by
    rw [e, ← PiMeasureBox.map_const_unit_pi]
    exact (total_variation_map_le _ _ _).trans (dependence_sample_nonpos hz)
  have := tvDist_pi_box_mod_le_sum (fun _ : Unit => z) (fun _ => q) fun _ => hq
  simp only [Fintype.sum_unique] at this
  linarith [ModularEquidistribution.tv_mod_le (σ := Unit) (fun _ => loc_sample z) (fun _ => (q : ℤ))
    (fun _ => by exact_mod_cast hq)
    (Measure.pi fun _ => uniformExpIntervalMeasure z), tvDist_box_mod_le z hq]

abbrev etaOfScale (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem eta_of_scale_bounds {J : ℝ} (h : 3 ≤ Real.log J) : 0 < etaOfScale J ∧ etaOfScale J < 1 / 4 := by
  have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h
  have h0 := inv_pos.2 (by linarith : (0 : ℝ) < Real.log J)
  exact ⟨pow_pos h0 2, by nlinarith⟩
abbrev primeDivisors (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev PrimeSchemeFamily (A : ArithmeticModel) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → PrimeCoordinates.CombinationSystem (p := p) (A.res p) n
    (etaOfScale J) Λ

variable {A : ArithmeticModel} (d : DegreeTheory A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeSchemeFamily A n J Λ)

open Classical in
def GoodApprox (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ) (y : A.M.F) (badLocus : Finset ℕ) : Prop :=
  A.isFiniteBasic y ∧ y.mean2 = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * PrimeCoordinates.lo (etaOfScale J) l * PrimeCoordinates.dyadicScale (etaOfScale J) * z +
      Real.log J ^ C ∧
    (badLocus.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * primeDivisors J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ badLocus → ∀ (E : SampleDomain → ZMod ((p : ℕ) ^ n)) (I : Finset CoordSlot), Uniform2 E →
      ConfigPartition.DependsOnlyOn (Setoid.ker E) I → ConfigPartition.DependsOnlyOn (Setoid.ker L) I → PrimeCoordinates.finiteProb I (fun ω => E ω ≠ L ω) ≤
        J⁻¹ ^ 4 →
      dist (A.restrictValue p y) ((𝒥 p h h').comb (fun _ : Unit => E)
          fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev ackermannBound2 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeCoordinates.lo (etaOfScale J) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale J)
abbrev linearBudget (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeCoordinates.lo (etaOfScale J) l * PrimeCoordinates.dyadicScale (etaOfScale J)

structure ScaleHypotheses (b C : ℕ) (J : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n) : Prop where
  hLogLarge : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ PrimeCoordinates.upperWindow (etaOfScale J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  spanningFamily : ∃ 𝒥 : PrimeSchemeFamily A n J Λ, (∀ P h h', (𝒥 P h h').SatisfiesFiberIdentity ∧ @ζ P = @schemeTensor _ _ _ _ _ _ _
    (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ),
      C * Real.log J ≤ z → z ≤ 2 * J → PrimeCoordinates.BoxLaw J z L →
      ∃ y badLocus, GoodApprox d 𝒥 C l j z L y badLocus

structure ApproxCertificate (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : SampleDomain → ℤ) (y : A.M.F) (badLocus : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.mean2| ≤ 4 * Real.log J ^ 2
  low_digit_sum_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  hBadLocusCard : (badLocus.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * primeDivisors J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ badLocus →
    ∀ E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun ω α => E α ω) →
    (prob fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.restrictValue P y)
      (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) +
        √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : SampleDomain → ℤ} {y : A.M.F} {badLocus : Finset ℕ}

theorem GoodApprox.bounded2 (h : GoodApprox d 𝒥 C l j z L y badLocus) : y.SupportedIn (Real.log J + 2) := by
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← h.2.2.2.1]; exact y.anti ha
  · rw [← h.2.2.1]; exact y.anti ha.le
open Classical in
theorem GoodApprox.reduce2 (h : GoodApprox d 𝒥 C l j z L y badLocus) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ badLocus)
    {E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun ω α => E α ω)
    (hat : (prob fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.restrictValue P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
      2 * (Real.log J)⁻¹ ^ 5 := by
  have hEUnitProp : Uniform2 (E ()) := PrimeCoordinates.Locality.nondegenerate_comp_equiv hE (Equiv.funUnique Unit _)
  obtain ⟨I, hI, hI'⟩ := PrimeCoordinates.Locality.exists_common_dependence hEUnitProp.1 hL
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hEUnitProp (PrimeCoordinates.dependsOn_iff_kerOn.1 hI)
    (PrimeCoordinates.dependsOn_iff_kerOn.1 hI') ?_
  rw [← PrimeCoordinates.prob_eq_local (A := fun ω => E () ω ≠ (L ω : ZMod _))
    (I := I) fun x y hxy => by beta_reduce; rw [hI hxy, hI' hxy]]
  exact (ModularEquidistribution.prob_mono fun ω hω => ⟨(), hω⟩).trans hat
open Classical in
theorem single_patch_eq_sum (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) *
      (PrimeCoordinates.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (PrimeCoordinates.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then
        (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, i⟩
  simp [Pi.single_apply, Finset.sum_apply, ite_and]
theorem mul_ceil_le_floor_pow {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have htNonneg : (0 : ℝ) ≤ t := by linarith
  have hb : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have h3 : 2 * t + 8 ≤ t ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht)) htNonneg]
  apply Nat.le_floor
  push_cast
  rw [pow_add]
  nlinarith [mul_le_mul hN (add_le_add_right (Nat.ceil_lt_add_one
      (mul_nonneg (pow_nonneg htNonneg b) (by linarith : (0 : ℝ) ≤ t + 2))).le 1) (by positivity)
        (by positivity),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg t) (zero_le_one.trans hb)),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 hb)]
theorem ScaleHypotheses.exists_certificate {c : ℝ} (hA : d.DegreeEstimates c) {b : ℕ} {ζ} (h : ScaleHypotheses d b C J Λ ζ)
    (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : PrimeCoordinates.BoxLaw J z L) : ∃ y badLocus err,
      (A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y ⌊Real.log J ^ (b + 5)⌋₊) ∧ ApproxCertificate d c b C J (ackermannBound2 J Λ) ζ j z L y
        badLocus err := by
  obtain ⟨𝒥, hJSpec, lifts⟩ := h.spanningFamily
  choose y badLocus hy using fun l : Λ => lifts l j z L hz hz' size
  have t0 : (0 : ℝ) < Real.log J := by linarith [h.hLogLarge]
  have hη := eta_of_scale_bounds h.hLogLarge
  have c0 := mul_nonneg zero_le_two hA.nonneg
  have hInvLogNonneg : 0 ≤ 2 * (Real.log J)⁻¹ ^ 5 := mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.2 t0.le) 5)
  have lam : ∀ l : Λ, 0 ≤ PrimeCoordinates.lo (etaOfScale J) l ∧ PrimeCoordinates.lo (etaOfScale J) l ≤ Real.log J ^ b :=
    fun l =>
    ⟨mul_nonneg (h.mem l l.2).1.le (by linarith [hη.2]),
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hη.1]) (h.mem l l.2).1.le) (h.mem l l.2).2⟩
  set t : Λ → ℝ≥0 := fun l => (PrimeCoordinates.lo (etaOfScale J) l).toNNReal
  have ht : ∀ l, (t l : ℝ) = PrimeCoordinates.lo (etaOfScale J) l := fun l => Real.coe_toNNReal _ (lam l).1
  choose y' hEqvMono hLastLe liftedPoint3 hDistLe14 using fun l => exists_scaled_step_approx d (hy l).1 (hy l).bounded2 (t l)
  have hcard : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * Real.log J ^ 2 := by simpa using h.card
  have hs := mul_ceil_le_floor_pow h.hLogLarge b hcard
  have hρ := Nat.floor_le (pow_nonneg t0.le (b + 5))
  obtain ⟨Y, err, hErrBound, hY⟩ := exists_sum_certificate d y' hA
    (Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith [h.hLogLarge]))) hEqvMono
      (fun l => (hLastLe l).mono
      (Nat.add_le_add_right (Nat.ceil_mono (by
        rw [ht]; exact mul_le_mul_of_nonneg_right (lam l).2 (by linarith))) 1)) Finset.univ hs
  refine ⟨Y, Finset.univ.biUnion badLocus, err, ⟨hY.fin, hErrBound.mono hs⟩, ?_, hY.low_digit_sum_nonneg, fun T => ?_,
    ?_, ?_⟩
  ·
    have e : ∀ l, |(y' l).mean2| ≤ 2 := fun l => by
      simpa [Filtration2.degree_smul, (hy l).2.1] using
        (Filtration2.abs_degree_sub_le_dist (FiltrationApproximation.mass_eq_one A) (y' l) (t l • y l)).trans (hDistLe14 l)
    have := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => e l)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    rw [hY.mean]; linarith
  ·
    have hD : ∀ l : Λ, d.D (y' l) ≤ (1 + 3 / √(Real.log J)) * (j + 1) *
        (PrimeCoordinates.lo (etaOfScale J) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale J)) * z + Real.log J ^ b * Real.log J ^ C :=
      fun l => by
        have := (liftedPoint3 l).trans (mul_le_mul_of_nonneg_left (hy l).2.2.2.2.1 (t l).2)
        rw [ht] at this
        linarith [mul_le_mul_of_nonneg_right (lam l).2 (pow_nonneg t0.le C)]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hD l
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => PrimeCoordinates.lo (etaOfScale J) l ^ 2 * PrimeCoordinates.dyadicScale (etaOfScale J)] at s
    rw [ackermannBound2]
    linarith [hY.height T, mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg t0.le b) (pow_nonneg t0.le C)),
      mul_le_mul hcard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hρ 2) c0)
        (mul_nonneg c0 (sq_nonneg _)) (by positivity)]
  ·
    have e : Real.log J ^ 2 * ((Real.log J)⁻¹ ^ 5 * primeDivisors J) = (Real.log J)⁻¹ ^ 3 * primeDivisors J := by
      rw [← mul_assoc, show 5 = 2 + 3 from rfl, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ t0.ne',
        one_pow, one_mul]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (hy l).2.2.2.2.2.1
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le (s := Finset.univ) (t := badLocus))
    push_cast at this
    linarith [mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg (inv_nonneg.2 t0.le) 5) (Nat.cast_nonneg (primeDivisors J)))]
  ·
    intro P h₁ h₂ hP E hE hat
    have hl : ∀ l : Λ, dist (A.restrictValue P (y' l)) ((𝒥 P h₁ h₂).comb E (t l • fun q : Unit × Λ × Fin n =>
        if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤ 2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) :=
          fun l => by
      have e := mul_le_mul_of_nonneg_left ((hy l).reduce2 size.compare_of_coordinate_dependence h₁ h₂
        (fun h => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h⟩)) hE hat) (t l).coe_nonneg
      rw [← MetricCone.dist_smul_smul] at e
      have e' : dist (A.restrictValue P (y' l)) (t l • A.restrictValue P (y l)) ≤ 2 := by
        rw [← ArithmeticModel.reduce_smul]
        exact ((ArithmeticModel.lipschitz_reduce (P := P)).dist_le_mul _ _).trans (by simpa using hDistLe14 l)
      rw [(𝒥 P h₁ h₂).weighted_sum_smul E _ _ hE]
      have := (dist_triangle _ _ _).trans (add_le_add e' e)
      rw [ht] at this
      linarith [mul_le_mul_of_nonneg_right (lam l).2 hInvLogNonneg]
    rw [(hJSpec P h₁ h₂).2]; unfold schemeTensor; rw [single_patch_eq_sum]
    refine (hY.red P ((𝒥 P h₁ h₂).comb E) _ (by simpa using (𝒥 P h₁ h₂).weighted_sum_smul E 0 0 hE)
      fun u v => (𝒥 P h₁ h₂).weightedGeneratorSum_add E u v hE).trans ((add_le_add
        (Finset.sum_le_sum fun l _ => hl l)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 8)) (hY.low_digit_sum_nonneg P)))
            (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg (add_nonneg zero_le_two
      (mul_nonneg (pow_nonneg t0.le b) hInvLogNonneg)) (Real.sqrt_nonneg _))
end AuxiliaryTheory.GrowthScaleModels.ScaleAssembly
