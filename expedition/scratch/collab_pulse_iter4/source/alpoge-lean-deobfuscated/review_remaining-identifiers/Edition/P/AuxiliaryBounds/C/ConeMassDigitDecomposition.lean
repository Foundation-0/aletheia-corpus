/- Reading edition
Splits a nondegenerate residue variable mod q into a low digit mod m and a quotient. It
then relates cone mass, total weight and Gram pairings of partition elements under
independence.
-/

module
public import P.AuxiliaryBounds.M.ModularDigitSplittingAndOrthogonality
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.PrimeCoordinates.FiniteProbability

variable (w : Setup2)

theorem cone_mass_eq_totalWeight (hW : StandardWindowConventions) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    ZeroEstimates.Cone.mass2 P n a = totalWeight5 n a := by
  unfold ZeroEstimates.Cone.mass2 totalWeight5
  refine Finset.sum_congr rfl fun i _ => ?_
  have hCutOutWeightEq : ZeroEstimates.cut2 P (a i) = a i := by
    funext μ
    unfold ZeroEstimates.cut2
    rw [hW.1 P]
    by_cases h : a i μ = 0
    · simp [h]
    · have hμ := hsupp i μ h
      exact Set.indicator_of_mem (show μ ∈ Set.Ioo 1 (P : ℝ) from ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩) _
  rw [hCutOutWeightEq]
  show ∫ μ, (a i μ : ℝ) ∂((volume.restrict (Set.Ico (1 : ℝ) P)).withDensity
      fun μ => (((μ⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (measurable_inv.real_toNNReal)]
  have hSupportBetweenOneAndP : ∀ μ, (a i μ : ℝ) ≠ 0 → 1 < μ ∧ μ < P := fun μ h => by
    have hμ := hsupp i μ (by exact_mod_cast h)
    exact ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    by_cases h : (a i μ : ℝ) = 0
    · simp [h]
    · have hμ := hSupportBetweenOneAndP μ h
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
      rw [div_eq_inv_mul]
  · intro μ hμ
    by_contra h
    exact hμ (lt_trans zero_lt_one (hSupportBetweenOneAndP μ (by intro h0; simp [h0] at h)).1)
  · intro μ hμ
    by_contra h
    have := hSupportBetweenOneAndP μ (by intro h0; simp [h0] at h)
    exact hμ ⟨this.1.le, this.2⟩

theorem exists_mod_digit_split {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X) {m : ℕ} [NeZero m] (hm : m ≤ q) :
    ∃ (E : SampleDomain → ZMod m) (Q : SampleDomain → Fin (q / m)), Uniform2 (pair2 E Q) ∧ IsApproximateReduction ((m : ℝ) / q) E (lift2 X) ∧
      prob (fun ω => X ω ≠ (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) ≤ m / q := by
  obtain ⟨E, Q, hHeight19, -, hpr⟩ := exists_splitting_of_ker_le_range hm hX (indep_const_unit hX.1)
  refine ⟨E, Q, hHeight19, ⟨nondegenerate_fst_of_pair hHeight19, le_trans (prob_mono ?_) hpr⟩, le_trans (prob_mono ?_) hpr⟩
  · intro ω hNonzero
    contrapose! hNonzero
    show E ω = ((lift2 X ω : ℤ) : ZMod m)
    rw [hNonzero]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    show E ω = ((((E ω).val : ℕ) : ℤ) : ZMod m)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro ω hNonzero
    contrapose! hNonzero
    have hWitness : ((X ω).val : ℤ) = ((E ω).val : ℤ) + m * ((Q ω : ℕ) : ℤ) := hNonzero
    rw [← ZMod.natCast_zmod_val (X ω)]
    congr 1
    exact_mod_cast hWitness

theorem partitionElement_digit_recombine {K : Type} [Field K] (W : EquivariantModel K) {q m : ℕ} [NeZero q] [NeZero m] (E : SampleDomain → ZMod m)
    (Q : SampleDomain → Fin (q / m)) :
    partitionValue W (fun ω => (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) = partitionValue W (pair2 E Q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ ω, (E ω).val + m * (Q ω : ℕ) < q := fun ω => by
    have h1 : (E ω).val < m := ZMod.val_lt _
    have h2 : (Q ω : ℕ) + 1 ≤ q / m := (Q ω).isLt
    have h3 : m * (q / m) ≤ q := Nat.mul_div_le q m
    nlinarith
  refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · simp only [pair2, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · have hWitness := congrArg ZMod.val h
    simp only [ZMod.val_cast_of_lt (hlt ω), ZMod.val_cast_of_lt (hlt ω')] at hWitness
    have hE : (E ω).val = (E ω').val := by
      have := congrArg (· % m) hWitness
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have hQ : (Q ω : ℕ) = Q ω' := by
      have := congrArg (· / m) hWitness
      simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
      exact this
    simp only [pair2, Prod.mk.injEq]
    exact ⟨ZMod.val_injective _ hE, Fin.ext hQ⟩

theorem Setup2.gram_partition_cone_eq_mass (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) {Δ : Type} {Z : SampleDomain → Δ}
    (hIndepPairZ : Indep E Z) : pairing2 (partitionValue (w.A.res P) (pair2 E Z)) (w.cone2 P n a E) = ZeroEstimates.Cone.mass2 P n a := by
  unfold Setup2.cone2
  rw [dif_pos hP]
  have hL : Loc (pair2 E Z) := Loc.pair2 hIndepPairZ.1 hIndepPairZ.2.1
  rw [← (w.core P).pushforward_partition_element hL, ((w.core P).pushforward_gram_and_norm_from_zero _ _).1]
  exact ZeroEstimates.Cone.gram_indep_pair_layered_sum_eq_mass (w.sys P hP) ha hE hIndepPairZ

theorem errorBound_le_two_e_div_T {τ₀ T e : ℝ} (hT : 100 ≤ T) (he : 0 < e) (he1 : e ≤ 1 / T) (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ (e / T) ^ 4) : entropyScale τ₀ T ≤ 2 * e / T := by
  have hTPos4 : 0 < T := by linarith
  have hETLeOne2 : e * T ≤ 1 := by rwa [le_div_iff₀ hTPos4] at he1
  have hr0 : 0 ≤ e / T := by positivity
  have hr1 : e / T ≤ 1 / 100 := by
    rw [div_le_iff₀ hTPos4]
    nlinarith
  have hτ2 : τ₀ ≤ 1 / 2 := by
    have : (e / T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hr0 hr1 4
    linarith
  have hsq : √τ₀ ≤ (e / T) ^ 2 := by
    rw [show (e / T) ^ 2 = √(((e / T) ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hτ)
  have hb := bin_entropy_le_three_mul_sqrt_of_le_half h0 hτ2
  have hTauMulTLeRatioSq : τ₀ * T ≤ (e / T) ^ 2 := by
    have h1 : τ₀ * T ≤ (e / T) ^ 4 * T := mul_le_mul_of_nonneg_right hτ hTPos4.le
    have h2 : (e / T) ^ 4 * T = (e / T) ^ 2 * (e * (e / T)) := by field_simp
    have h3 : e * (e / T) ≤ 1 := by
      have : e / T ≤ 1 := by linarith
      nlinarith
    have h4 : (e / T) ^ 2 * (e * (e / T)) ≤ (e / T) ^ 2 := by
      have : 0 ≤ (e / T) ^ 2 := by positivity
      nlinarith
    linarith
  unfold entropyScale
  rw [show 2 * e / T = √((2 * e / T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have : (2 * e / T) ^ 2 = 4 * (e / T) ^ 2 := by ring
  rw [this]
  linarith

theorem Setup2.VanishingWeights.exists_digit_gram_close {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 X) →
      dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E) ≤ sc.e) :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E) ≤ sc.e ∧
      |pairing2 (partitionValue (w.A.res P) X) (w.cone2 P sc.n a E) - totalWeight5 sc.n a| ≤
        (norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos4 : 0 < sc.T := by linarith
  have hτ := sc.eps_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hLoLeP : sc.lo ≤ P := (sc.bounded2 P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPLeY _
  have hHat := J.hat
  have hScaleProp := sc.tLe
  have hETLeOne2 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTPos4] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one hTPos4]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have hPPowLeQ : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨E, liftIndex, hHeight19, hApprox, hXDisagreementBound⟩ := exists_mod_digit_split hX hPPowLeQ
  have hPPowDivQLeTau : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (hApprox.mono hPPowDivQLeTau), ?_⟩
  have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  have hIndepE : Indep E liftIndex := (nondegenerate_pair_iff.mp hHeight19).2.2
  have hProjProp := w.gram_partition_cone_eq_mass P hSevenLeP J.toBoundedStep (nondegenerate_fst_of_pair hHeight19) hIndepE
  rw [cone_mass_eq_totalWeight w.uniform_zilber_pink_of_reduction P J.toBoundedStep.1 J.supp hLoLeP, ← partitionElement_digit_recombine (w.A.res P) E liftIndex] at hProjProp
  have hLiftLoc : Loc (fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (liftIndex ω : ℕ) : ℕ) : ZMod q)) :=
    hHeight19.1.comp fun p : ZMod ((P : ℕ) ^ sc.n) × Fin (q / (P : ℕ) ^ sc.n) =>
      (((p.1.val + (P : ℕ) ^ sc.n * (p.2 : ℕ) : ℕ)) : ZMod q)
  have hcard : Real.log (Fintype.card (ZMod q)) ≤ sc.T := by rw [ZMod.card]; exact J.q_le
  have hEDivTLe : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ hTPos4]; nlinarith
  have hEOverTFourthLe : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) hEDivTLe 4
  have hPPowDivQLeHalf : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have hResBound := partition_dist_le_of_disagreement (w.A.res P) hX.1 hLiftLoc hXDisagreementBound hPPowDivQLeHalf hcard
  have hErrBound := errorBound_le_two_e_div_T hT he he1 (by positivity) (le_trans hPPowDivQLeTau hScaleProp)
  have hnc : norm2 (w.cone2 P sc.n a E) ≤ norm2 (J.Y X) + sc.e := by
    have hConeDistTri := dist_triangle (w.cone2 P sc.n a E) (w.A.restrictValue P (J.Y X)) 0
    have hReductionDistLe : dist (w.cone2 P sc.n a E) (w.A.restrictValue P (J.Y X)) ≤ sc.e := by
      rw [dist_comm]; exact hQ E (hApprox.mono hPPowDivQLeTau)
    have hr : norm2 (w.A.restrictValue P (J.Y X)) = norm2 (J.Y X) := ArithmeticModel.norm_reduce P _
    have hc0 : norm2 (w.cone2 P sc.n a E) = dist (w.cone2 P sc.n a E) 0 := rfl
    have hr0 : norm2 (w.A.restrictValue P (J.Y X)) = dist (w.A.restrictValue P (J.Y X)) 0 := rfl
    linarith
  have habs := AuxiliaryTheory.MetricCone.abs_inner_sub_le_norm_mul_dist (w.cone2 P sc.n a E) (partitionValue (w.A.res P) X)
    (partitionValue (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (liftIndex ω : ℕ) : ℕ) : ZMod q))
  rw [inner_comm (w.cone2 P sc.n a E), inner_comm (w.cone2 P sc.n a E), hProjProp] at habs
  have hd : dist (partitionValue (w.A.res P) X)
      (partitionValue (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (liftIndex ω : ℕ) : ℕ) : ZMod q)) ≤ 4 * sc.e / sc.T := by
    have : 2 * entropyScale ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := hResBound
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have hNormAddENonneg : 0 ≤ norm2 (J.Y X) + sc.e := by have := normOf_nonneg (J.Y X); linarith
  calc _ ≤ norm2 (w.cone2 P sc.n a E) * dist (partitionValue (w.A.res P) X)
        (partitionValue (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (liftIndex ω : ℕ) : ℕ) : ZMod q)) := habs
    _ ≤ (norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hd dist_nonneg hNormAddENonneg

end ZeroEstimates
