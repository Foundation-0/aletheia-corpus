/- Reading edition
For invertible 2×2 matrices, k ≥ 2 and positive ξ ≥ k−2, adapted kernel evaluations
give lower bounds on local pairings and unit-mass integer-step truncations.
Frobenius lifts and powers scale evaluations at nonzero points by q or P^i.
-/

module

public import P.Auxiliary.S.SupportFiltrationTransformations
import P.Auxiliary.H.HasseDerivativeJetBounds
import P.Auxiliary.P.PolynomialActionJetMoments
import P.Auxiliary.F.FrobeniusTwistProductSections

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem genericInner_div_le_localPairing (D : Data2 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.IsAdapted (firstRowKernelVector g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : SaturatedFiltration M) :
    D.supportFiltration.genericInner c / ξ ≤ c.localPairing g (ξ⁻¹ • D.supportFiltration.eval2 (firstRowKernelVector g)) :=
        PolynomialAction.genericInner_div_le_localPairing hg D hk hoff hξ h0 c
theorem truncatedLocalPairing_lower_bound (hM : M.mass2 = 1) (D : Data2 M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.IsAdapted (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : IsIntegerStep z' R') : let x := (D.eval2 (-g 0 1, g 0 0)).centerByFirstMoment
    norm2 x ^ 2 / ξ - dist z'.centerByFirstMoment (ξ⁻¹ • x) * norm2 x ≤
      (D.h hM).truncatedLocalPairing g z' R' - z'.firstMoment * ∑ v, (D.z v).firstMoment := by
  have := PolynomialAction.localPairing_lower_bound hg D hk hoff hξ h0 hM z'
  rw [D.supportFiltration.localPairing_eq_truncated hg hz, firstRowKernelVector, D.supportFiltration_degree_eq_sum hoff.1,
      D.supportFiltration_eval_of_adapted hoff] at this
  exact le_sub_iff_add_le.2 this
theorem eval_frobeniusLift (Λ : FrobeniusData K) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.supportFiltration.eval2 p = (Λ.q : ℝ≥0) • D.supportFiltration.eval2 (Λ.φ p.1, Λ.φ p.2) := by
  rw [Λ.map_eq_pow, Λ.map_eq_pow]
  exact PolynomialAction.genericFiber_frobenius_noRadius (PolynomialAction.isFrobeniusPower_of_data Λ) D D' (fun v a =>
      (hg v a).trans (Λ.map_eq_pow _)) hz hp
theorem eval_frobeniusPow (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : Data2 M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.supportFiltration.eval2 p = ((P : ℝ≥0) ^ i) • D.supportFiltration.eval2 (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  simpa only [Nat.cast_pow] using PolynomialAction.genericFiber_frobenius_noRadius
      (PolynomialAction.isFrobeniusPower_prime_pow P i) D D' hg (by simpa only [Nat.cast_pow] using hz) hp
end LocalModels
end AuxiliaryTheory
