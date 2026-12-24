/- Reading edition
Establishes the main reduction statement by choosing explicit constants depending on the
dimensions and unpacking the admissibility data of the two Lie lattice pairs.
-/

import P.PureShimura.K.KillingFormRepresentationBounds
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
section Arithmetic2
variable {K : Type} [Field K] (v : Val K)
end Arithmetic2
section Geometry2
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] (v : Val K)
variable {c : ℕ} {b : ℝ}
end Geometry2
section Analysis2
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) (v : Val K)
end Analysis2
section Finiteness3
variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {K : Type} [Field K] [CharZero K]
end Finiteness3
section LieSection
variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (Vec2 n K)}
  (R : RootDecomposition L T) (v : Val K)
end LieSection
theorem main_reduction_holds3 [PureShimuraBounds2.T.Sc] : PureShimura2.PadicLevelBounds.T.MainReduction3 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, hFirst⟩, ⟨hps, hsAux, -⟩, ⟨hbe, hBNe, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := hsAux
  obtain ⟨hT, -, -⟩ := hsl'
  have hPs := hps
  obtain ⟨hHead, -, -, -, -⟩ := hPs
  have hFirstPart := hHead
  obtain ⟨he, -, hThird, -, -⟩ := hFirstPart
  obtain ⟨hb, -⟩ := withinBounds_props v ok
  have hbNonneg : (0 : ℝ) ≤ b := by linarith
  refine ⟨bounded_representation_of_data R v hFirst (by omega) hps hsAux hBNe hgd,
    bounded_representation_of_data R v ok (by omega) ⟨hHead, hHead, he, rfl, fun a => ?_⟩ hsAux hbe ?_, ?_⟩
  · exact (hThird _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show logT v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← projector_commute_idempotent R he hT j y]
    exact RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion (hπ j) hy hbNonneg hs
  · intro a ha hz
    exact vecBound_mono4 v (vecBound_of_integral_weights R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])
end PureShimura2.PadicLevelBounds
