/- Reading edition
Derives levelwise lift bounds using a recursive exponent, makes them uniform across tower
levels and constructs prime combination lifts under explicit scale assumptions.
-/

module

public import P.CoordinateModels.I.IntervalUnionFrameApproximation
public import P.PrimeCoordinates.S.ScaleFilterRationalApproximationGoalsPart2
public import P.PrimeCoordinates.S.ScaleRegimeBoxLiftConditionsPart2
public import P.PrimeCoordinates.S.ScaleInitialSumProductStatePart2
public import P.PrimeCoordinates.S.ScaleSymmetricSumProductIterationPart2
public import P.PrimeCoordinates.S.ScaleFourPointLiftInductionPart2
public import P.PrimeCoordinates.S.ScaleRegimeGradedBoxLiftInductionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.Scales
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

section OrderedLevels
variable [K : logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

theorem eventually_errorBound_mono {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in scaleFilter,
    (ArithmeticCore.Scales.invLogPow s) a ≤ (ArithmeticCore.Scales.invLogPow s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_invPowers_pos_antitone, eventually_scale_pos] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem HasBoundedInputLifts.mono {j a a' c c' : ℕ} (h : HasBoundedInputLifts d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    HasBoundedInputLifts d n C₀ j a' c' := by
  filter_upwards [h, eventually_errorBound_mono ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem HasLinearBoxLiftBound.mono {C₁ : ℝ} {j a c c' : ℕ} (h : HasLinearBoxLiftBound d n C₀ C₁ j a c) (hc : c ≤ c') :
    HasLinearBoxLiftBound d n C₀ C₁ j a c' := by
  filter_upwards [h, eventually_errorBound_mono (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

def affineDoublingSeq : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * affineDoublingSeq j + 1729
omit K in
theorem affineDoublingSeq_add (j : ℕ) : affineDoublingSeq j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [affineDoublingSeq, pow_succ]; omega

variable [Control (n : ℝ)] [Control (C₀ : ℝ)] [Control C]

theorem hasBoundedInputLifts_of_bounds (hA : d.DegreeEstimates C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → affineDoublingSeq j ≤ K.be → HasBoundedInputLifts d n C₀ j a (affineDoublingSeq j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => hasBoundedInputLifts_zero hA a
  | succ j ih =>
    intro hj a₅ hAlLower2 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ hAlLower2)
    rw [affineDoublingSeq] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := is_unit_of_componentwise_is_unit hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := exists_transfer_parameters hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := residue_zero_iff_exists_nsmul hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := eq_zero_of_zsmul_eq_zero hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ hAlLower2)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (affineDoublingSeq j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨nextConstant, f₅, hFinalStep⟩ := h₅ c₄ (by omega)
    exact (hFinalStep (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)

theorem hasLinearBoxLiftBound_of_bounds (hA : d.DegreeEstimates C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Control C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → affineDoublingSeq j + 225 ≤ K.be → HasLinearBoxLiftBound d n C₀ C₁ j a (affineDoublingSeq j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (graded_approximation_zero hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' hAlLower2 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ hAlLower2)
    have hS : affineDoublingSeq (j + 1) = 2 * affineDoublingSeq j + 1729 := rfl
    obtain ⟨a, hASpec, h⟩ := graded_approximation_succ hA h₀ C₁ hj a' (by omega)
    have h₁ := hasBoundedInputLifts_of_bounds hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans hAlLower2) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ hAlLower2)) (by omega)
    obtain ⟨c, hCEq, hc⟩ := h (affineDoublingSeq (j + 1)) (by omega)
    exact hCEq ▸ hc h₁ (h₂.mono (by omega))

theorem eventually_level_bound (hA : d.DegreeEstimates C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Control C₁] (hAlLower2 : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in scaleFilter, ∀ j : Fin n,
    ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (z : ℝ), 10 * s.logSizeBound n C₀ ≤ z → z ≤ C₁ * s.J →
      ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z ((ArithmeticCore.Scales.invLogPow s) 5) ((ArithmeticCore.Scales.residueRatio s) * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := affineDoublingSeq_add ((j : ℕ) + 1)
  exact (hasLinearBoxLiftBound_of_bounds hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end OrderedLevels

open Classical in
def hasPrimeCombinationLifts {A : ArithmeticModel} (d : DegreeTheory A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), CombinationSystem (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        CombinationSystem (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SatisfiesFiberIdentity ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ), C * t ≤ z → z ≤ C₁ * J → BoxLaw J z L →
        ∃ (y : A.M.F) (badLocus : Finset ℕ), A.isFiniteBasic y ∧ y.mean2 = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * dyadicScale (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (badLocus.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ badLocus → ∀ (E : SampleDomain → ZMod ((p : ℕ) ^ n)) (I : Finset CoordSlot), Uniform2 E →
            ConfigPartition.DependsOnlyOn (Setoid.ker E) I → ConfigPartition.DependsOnlyOn (Setoid.ker L) I →
            finiteProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.restrictValue p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

theorem prime_combination_lifts_of_params {A : ArithmeticModel} (d : DegreeTheory A) {C : ℝ} (h : d.DegreeEstimates C) {n C₀ m b c : ℕ} {C₁ J t : ℝ} (h₀ : 10 ≤ C₀)
    (combinedGeneratorSystem : n ≤ m) (hCZeroLeM : C₀ ≤ m) (hC1LeM : C₁ ≤ m) (hInCone : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (hLogPowLe4 : t ^ (b * c) ≤ J) (hLogBound28 : Real.log J ≤ t) :
    hasPrimeCombinationLifts d (fun p _ _ _ 𝒥 => HasFrameApproximation (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J t := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : logT := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : Control (n : ℝ) := ⟨Nat.cast_le.2 combinedGeneratorSystem⟩
  have : Control (C₀ : ℝ) := ⟨Nat.cast_le.2 hCZeroLeM⟩
  have : Control C₁ := ⟨hC1LeM⟩
  have : Control C := ⟨hInCone⟩
  have all := eventually_scale_iff.1 ((eventually_level_bound (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((eventually_size_and_log_bounds n (C₀ := C₀) (by omega)).and (eventually_scale_pos.and (eventually_mul_lambda_pow_le_J 2 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))))))
  have hSevenLeT : (7 : ℝ) ≤ t := (le_T_of_le_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hSevenLeJ : (7 : ℝ) ≤ J :=
    hSevenLeT.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hLogPowLe4)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → logT.withinBounds ⟨J, l⟩ := fun l hl hl' => by
    have hTPowPredLeL : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, hTPowPredLeL, ?_, hLogBound28⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) hTPowPredLeL) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT hLogPowLe4 hSevenLeT
  have e_t : ∀ s : Sc, constT s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have hInvSqLt : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    exists_combination_with_frame_approx (p := p) (A.res p) n _ Λ hη hInvSqLt (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hSevenLeJ.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSizeBound ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, badLocus, hBadCard, hGood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, badLocus, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hBadCard, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [ArithmeticCore.Scales.residueRatio, ArithmeticCore.Scales.etaOfScale, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOn : DependsOn (fun ω => E ω ≠ project2 _ L ω) (I : Set CoordSlot) := fun ω ω' hω => by
      simp only [project2, dependsOn_iff_kerOn.2 hI hω, dependsOn_iff_kerOn.2 hI' hω]
    have := hGood ⟨p, h₁, h₂⟩ hp E ⟨hE, (prob_eq_local hDependsOn).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [ArithmeticCore.Scales.invLogPow, e_t]; linarith)

end ArithmeticCore.Scales
