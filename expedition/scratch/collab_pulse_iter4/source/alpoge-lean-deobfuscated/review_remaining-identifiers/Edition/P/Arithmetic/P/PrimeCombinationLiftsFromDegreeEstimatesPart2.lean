/- Reading edition
Combines degree estimates with explicit size conditions on n, a, c, m, t and J to show
that box-law lifts eventually exist and that prime combination lifts with frame
approximation hold, including a specialization with constant 2000.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFrameworkPart3
import P.Arithmetic.O.OrderedLevelFrameConstructionPart2
import P.PrimeCoordinates.C.ConditionalGradedBoxLiftInductionPart2
import P.Arithmetic.P.PrimeCombinationLiftExponentsPart2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels
open ArithmeticCore.Scales (logT constT etaOfScale invLogPow residueRatio eventually_scale_iff eventually_errorBound_mono le_T_of_le_million)

variable (num : PrimeParameterBounds) (zero : InitialColumn) (succ : SuccessorColumn) (small : DiagonalApproximation)
include num zero succ small

section OrderedLevels
variable [K : logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n : ℕ} [Scales.Control (n : ℝ)] [Scales.Control ((10 : ℕ) : ℝ)] [Scales.Control C]
theorem eventual_level_lift_of_degree_bounds (hA : d.DegreeEstimates C) (hn : 1 ≤ n) (hAlLower2 : (108 * n + 72) * (n + 1) + 9 ≤ K.al) {j a c : ℕ} (hj : j ≤ n)
    (ha : a ≤ 9 * n + 5) (hc : 256 ≤ c) : HasBoundedInputLifts2 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, hasLevelRealization (𝒮 p)) j a c := by
  have hAlBound : (12 * (9 * n + 5) + 12) * (n + 1) + 9 ≤ K.al := by rwa [show 12 * (9 * n + 5) + 12 = 108 * n + 72 by ring]
  filter_upwards [eventually_scale_iff.2 fun _ h => h, eventually_errorBound_mono ha hc, ArithmeticCore.Scales.eventually_scale_pos] with s hs m pos 𝒮 hCollection V hV sz
  have e : ((s.lambdaNNReal : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have adm : ScaleAssumptions n (9 * n + 5) s := ⟨hn, by omega, hAlBound, hs⟩
  have low : ∀ p, ∃ (D : WeightedSupportSystem (𝒮 p).W) (L : OrderedLevels D (etaOfScale s) s.lambdaNNReal), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by
    rw [e]; exact hCollection p
  choose D L link using low
  let T : PairedLevelSystems (9 * n + 5) 𝒮 := ⟨D, L, fun p => (exists_lp_isometry_of_opposite_pairs (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → levelApproxInvariant d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  obtain ⟨y, hy, hl⟩ := small T hA adm j hj (all j j le_rfl hj) V hV sz
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem eventually_box_law_lifts (hA : d.DegreeEstimates C) (hn : 1 ≤ n) (C₁ : ℝ) [Scales.Control C₁] (hAlLower2 : (108 * n + 72) * (n + 1) + 9 ≤ K.al)
    {c : ℕ} (hc : 530 + 224 * n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ j : Fin n,
    ∀ 𝒮 : ArithmeticCore.Scales.StructuralData A n 10 s, (∀ p, hasLevelRealization (𝒮 p)) → ∀ z : ℝ, 10 * s.logSizeBound n 10 ≤ z → z ≤ C₁ * s.J →
      ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (invLogPow s 5) (residueRatio s * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  have hAlBound2 : 108 * n + 72 ≤ K.al := by nlinarith
  have all : ∀ j ≤ n, ∀ a, a + 9 * j ≤ 9 * n + 5 →
      HasLinearBoxLiftBound2 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, hasLevelRealization (𝒮 p)) C₁ j a (256 + 224 * j) := fun j => by
    induction j with
    | zero =>
      exact fun _ a _ => Filter.Eventually.mono
        ((ArithmeticCore.Scales.graded_approximation_zero hA le_rfl C₁ a).mono (Nat.zero_le _)) fun s h 𝒮 _ => h 𝒮
    | succ j ih =>
      intro hj a' ha
      obtain ⟨a, haSpec, h⟩ := graded_approximation_succ2 (𝒢 := fun _ 𝒮 => ∀ p, hasLevelRealization (𝒮 p)) hA le_rfl C₁ hj a' (by omega)
      obtain ⟨c, hcLe, hc⟩ := h (256 + 224 * j) (by omega)
      rw [show 256 + 224 * (j + 1) = c by omega]
      exact hc (eventual_level_lift_of_degree_bounds num zero succ small hA hn hAlLower2 hj (by omega) (by omega)) (ih (by omega) a (by omega))
  refine eventually_all.2 fun j => ?_
  filter_upwards [all (j + 1) j.2 5 (by omega), eventually_errorBound_mono (le_refl 5) (show 256 + 224 * ((j : ℕ) + 1) ≤ c by omega)]
    with s H m 𝒮 hCollection z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 hCollection z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
end OrderedLevels

theorem prime_combination_lifts_of_params {A : ArithmeticModel} (d : DegreeTheory A) {C : ℝ} (h : d.DegreeEstimates C) {n m b c : ℕ} {C₁ J t : ℝ} (hn : 1 ≤ n)
    (combinedGeneratorSystem : n ≤ m) (hTenLe5 : 10 ≤ m) (hC1LeM : C₁ ≤ m) (hInCone : C ≤ m) (hb : (108 * n + 72) * (n + 1) + m + 10 ≤ b) (hc : 530 + 224 * n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (hLogPowLe4 : t ^ (b * c) ≤ J) (hLogBound28 : Real.log J ≤ t) :
    ArithmeticCore.Scales.hasPrimeCombinationLifts d (fun p _ _ _ 𝒥 => CoordinateModels.HasFrameApproximation (p := p) 𝒥) n 10 C₁ b
      (max (b * c) (10 * ((n + 4) * 10 + 21))) J t := by
  let K : logT := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : Scales.Control (n : ℝ) := ⟨Nat.cast_le.2 combinedGeneratorSystem⟩
  have : Scales.Control ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 hTenLe5⟩
  have : Scales.Control C₁ := ⟨hC1LeM⟩
  have : Scales.Control C := ⟨hInCone⟩
  have all := eventually_scale_iff.1 ((eventually_box_law_lifts num zero succ small h hn C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := 10) (by omega)).and (ArithmeticCore.Scales.eventually_scale_pos.and (ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 2 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))))))
  have hSevenLeT : (7 : ℝ) ≤ t := (le_T_of_le_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hIndexJ : (7 : ℝ) ≤ J :=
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
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    exists_combination_with_level_sites (p := p) (A.res p) n _ Λ hη hInvSqLt (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hIndexJ.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hLz => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSizeBound ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * 10 + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  obtain ⟨y, hy, hyFirst, hySecond, hyThird⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) (fun p => hL p.1 p.2.1 p.2.2 l) z hz₀ hz' L hLz
  refine ⟨y, hyFirst, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hySecond, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * 10 + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [ArithmeticCore.Scales.residueRatio, ArithmeticCore.Scales.etaOfScale, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOn : DependsOn (fun ω => E ω ≠ project2 _ L ω) (I : Set CoordSlot) := fun ω ω' hω => by
      simp only [project2, dependsOn_iff_kerOn.2 hI hω, dependsOn_iff_kerOn.2 hI' hω]
    have := hyThird ⟨p, h₁, h₂⟩ hp E ⟨hE, (prob_eq_local hDependsOn).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [ArithmeticCore.Scales.invLogPow, e_t]; linarith)

theorem prime_combination_lifts_explicit : primeCombinationLiftStatement := by
  intro A d h n J t hn hT hIndexJ hLogBound28
  have m₁ : n ≤ hWMeasurable 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ hWMeasurable 2000 n := le_max_right _ _
  have H := prime_combination_lifts_of_params num zero succ small d h (C₁ := 2) (b := liftScaleExponent n) (c := liftExponentMultiplier n) hn m₁ (by omega)
    (by exact_mod_cast (show 2 ≤ hWMeasurable 2000 n by omega)) (by exact_mod_cast m₂) le_rfl le_rfl hT hIndexJ hLogBound28
  have e : 10 * ((n + 4) * 10 + 21) ≤ liftScaleExponent n * liftExponentMultiplier n :=
    le_trans (by unfold liftExponentMultiplier; omega) (Nat.mul_le_mul_right _ (show 2 ≤ liftScaleExponent n by unfold liftScaleExponent; omega))
  rwa [max_eq_left e] at H

end ArithmeticCore.E.PreliminaryApproximation
