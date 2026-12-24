/- Reading edition
Bounds tower and reduction constants by an Ackermann function value and weakens reduced
weight constants, combining them to prove the reduction statement with an Ackermann sized
constant.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.SpecialPoints.S.SiegelReductionToLocalApproximation
import P.Siegel.S.SiegelReducedCoordinateBounds
import P.SpecialSubvarieties.A.AckermannComparisonLemmas
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.SpecialPoints.I.IteratedGrowthBoundInstances

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open Matrix

theorem ack_five_le_ack_six {R : ℕ} (h : 1 ≤ R) : ack 5 (R + 10) ≤ A 1 R := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
  show ack 5 (m + 1 + 10) ≤ ack 6 (m + 1)
  rw [show ack 6 (m + 1) = ack 5 (ack 6 m) from ack_succ_succ 5 m]
  refine ack_mono_right 5 ?_
  have h1 : 2 ^ (m + 5) = 2 ^ m * 32 := by rw [pow_add]; norm_num
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 := Nat.lt_two_pow_self (n := 2 ^ (m + 5))
  have h4 := PureShimuraBounds2.N.hundred_le_lam m
  omega
theorem tower_le_ackermann {k R : ℕ} (h : 1 ≤ R) (l : k ≤ 5) : GrowthBounds.E k R ≤ A 1 R :=
  (GrowthBounds.G.iterate_le_ack_five2 (lt_ack_right 5 R).le k).trans ((ack_mono_right 5 (by omega)).trans (ack_five_le_ack_six h))
theorem reductionConstant_le_ackermann {n R : ℕ} (hR : ScaleAtLeast65536 R) (hn : n ≤ R) : Siegel2.N.reduce2 n ≤ A 1 R := by
  have := GrowthBounds.G.eight_mul_le_E_one (R := R) (g := n) hR hn
  have := tower_le_ackermann (k := 1) (R := R) (by unfold ScaleAtLeast65536 at hR; omega) (by norm_num)
  omega
theorem reducedWeights_mono {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : Siegel2.LaurentPoly c Q χ) (h0 : 0 ≤ c') (l : c' ≤ c) :
    Siegel2.LaurentPoly c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))
theorem ackermann_reduction : HasAckermannReduction := fun n R hR hn Q hQ => by
  obtain ⟨-, H⟩ := PureShimuraBounds2.W.finite_order_congruent_four_eq_id Siegel2.N.siegel_reduction_bounds Siegel2.gram_bounds n
  obtain ⟨P, χ, w⟩ := H Q hQ
  have hNPos : (0 : ℝ) < Siegel2.N.reduce2 n := by exact_mod_cast Siegel2.N.siegelConstant_pos n
  have r1 : (Siegel2.N.reduce2 n : ℝ) ≤ A 1 R := by exact_mod_cast reductionConstant_le_ackermann hR hn
  exact ⟨P, χ, reducedWeights_mono w (by positivity) (one_div_le_one_div_of_le hNPos r1)⟩

end PureShimuraBounds2.ValuationMatrixBounds
