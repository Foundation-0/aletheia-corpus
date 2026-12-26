/- Reading edition
Derives the bounded symplectic diagonalization statement from the good reduction bound,
choosing the exponent 2k+3 where k is the projector exponent supplied by that bound.
-/

import P.PureShimura.T.TorusConjugationProjectorBounds
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
open L (harm)
section gen
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K}
end gen
section Reduction7
variable {l : ℕ} [Fact l.Prime]
end Reduction7
section exists_iterated_contraction
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end exists_iterated_contraction
section Lifting2
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Lifting2
section Galois2
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Galois2
section Torus
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Torus
theorem symplectic_diagonalization_of_bounds [PureShimuraBounds2.T.Sc] (hG : PureShimura2.PadicLevelBounds.T.GoodReductionBound2) : PureShimura2.PadicLevelBounds.T.BoundedSymplecticDiagonalization := by
  intro c
  obtain ⟨constC, hGSpec⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * constC + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : BoundedWeightProjectors L l β constC c := hGSpec n L ℚ_[l] (padicVal l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow2 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * constC + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * constC + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * constC + 3) * β) = ((l : ℝ) ^ β) ^ (2 * constC + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := conjugate_bounds_combined d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact matBound_mono h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', vecBound_mono2 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact vecBound_mono2 (torus_inv_vecBound_of_kt d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))
end PureShimura2.PadicLevelBounds
