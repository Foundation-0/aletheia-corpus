/- Reading edition
Combines the preliminary numerical, base, successor, and diagonal estimates to obtain
rational approximations for every level throughout the initial radius range.
-/

import P.Arithmetic.A.AllLevelsApproximationAssembly

open Filter
open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone
open ArithmeticCore.Scales (logT tOfScale invLogPow)
open ArithmeticCore.E.PreliminaryApproximation (hasLevelRealization ScaleAssumptions PairedLevelSystems levelApproxInvariant)

namespace initialApproxOfPreliminaries

variable [K : logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n : ℕ} {s : Sc} [Scales.Control (n : ℝ)]
  [Scales.Control ((10 : ℕ) : ℝ)] [Scales.Control C]

theorem good_approx_of_preliminary_induction (num : PreliminaryApproximation.PrimeParameterBounds) (zero :
    PreliminaryApproximation.InitialColumn) (succ : PreliminaryApproximation.SuccessorColumn)
    (small : PreliminaryApproximation.DiagonalApproximation) (𝒮 : ArithmeticCore.Scales.StructuralData A n 10 s)
        (hA : d.DegreeEstimates C) (adm : ScaleAssumptions n 6 s)
    (hLevelRealization : ∀ p, hasLevelRealization (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : SampleDomain → ℤ) (hV : HasUniformPrimePowerApproximations s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.budget n 10 (ex n j)) :
    ∃ y, IsRat d y (tOfScale s + 1) (s.lam ^ 256) ∧ ArithmeticCore.Scales.GoodApprox 𝒮 (invLogPow s 6)
        (invLogPow s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_scale_pos s adm.ok
  have e : ((s.lambdaNNReal : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : WeightedSupportSystem (𝒮 p).W) (L : OrderedLevels D (ArithmeticCore.Scales.etaOfScale
      s) s.lambdaNNReal), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
    fun p => by rw [e]; exact hLevelRealization p
  choose D L link using low
  let T : PairedLevelSystems 6 𝒮 := ⟨D, L, fun p => (nonempty_orderedLevels (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → levelApproxInvariant d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end initialApproxOfPreliminaries

theorem small_size_lifts : initialApproxOfPreliminaries := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm hLevelRealization j hj z hz hz'
  have facts := ArithmeticCore.Scales.eventually_scale_iff.1 ((ArithmeticCore.Scales.approximable_of_good_approx (n :=
      n) hA (le_refl 10)).and
    ((ArithmeticCore.Scales.eventually_box_law_size_params n (C₀ :=
        10) (by omega)).and ((ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := 10) (by omega)).and
    ((ArithmeticCore.Scales.eventually_invLambda_le_invLogPow 1 6 (ArithmeticCore.Scales.le_T_of_le_million
        (by norm_num)) (by have := adm.exponent; omega)).and
    (ArithmeticCore.Scales.eventually_invPowers_pos_antitone.and (ArithmeticCore.Scales.eventually_le_J 1
        (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)))))))) s adm.ok
  obtain ⟨hFirst, hSecond, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, hBound⟩ := facts
  have hL := centeredCoord_nearly_uniform (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.baseSizeBound n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) hBound])) (one_le_pow₀ hBound)) hbase
  have size : Real.exp z ≤ s.budget n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSizeBound n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.baseSizeBound n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSizeBound, Real.exp_log (by linarith)]
      _ ≤ (s.baseSizeBound n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := initialApproxOfPreliminaries.good_approx_of_preliminary_induction num zero succ small
      𝒮 hA adm hLevelRealization hj _ (hSecond z _ hz hL)
    fun ω => (abs_centeredCoord_le_exp (by linarith) 0 ω).trans size
  exact hFirst 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.G_equivariant j hj).eqv, (𝒮 p).T.G_le_partition j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end ArithmeticCore.E.PrimeLifting
