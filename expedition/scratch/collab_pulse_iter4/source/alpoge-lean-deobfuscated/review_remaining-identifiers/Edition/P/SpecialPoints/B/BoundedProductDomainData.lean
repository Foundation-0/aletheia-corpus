/- Reading edition
Uses monotonicity of polynomial witness bounds and an explicit dimension estimate to bound
the product of two bounded domain data.
-/

import Mathlib
import P.SpecialPoints.I.IntegralDescentBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2
open PureShimura2 PureShimura2.TranscendenceData Matrix

theorem polynomial_witness_bound_mono {K : Type} [CommRing K] {R R' : ℕ} {x : K} (h : flagWeightsSatisfy R x) (l : R ≤ R') : flagWeightsSatisfy R' x := by
  obtain ⟨P, p0, p1, p2, hPSpec⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), hPSpec⟩

theorem two_mul_add_three_le_ack (R : ℕ) : 2 * R + 3 ≤ A 1 R := by
  show 2 * R + 3 ≤ ack 6 R
  rw [← ack_two]
  exact ack_le_ack (by norm_num) le_rfl

theorem bounded_product_datum2 : boundedProductDatum := by
  intro D D' R ⟨b, ⟨n1, c1⟩, a1⟩ ⟨_, ⟨hNTwo, c2⟩, a2⟩
  have l := two_mul_add_three_le_ack R
  unfold ScaleAtLeast65536 at b
  have hR : ((R : ℤ)) ≤ ((A 1 R : ℕ) : ℤ) := by exact_mod_cast (by omega : R ≤ A 1 R)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · show 65536 ≤ A 1 R
    omega
  · show D.n + D'.n ≤ A 1 R
    omega
  · intro i j k
    show |(hPlaceLPos D.L D'.L).c i j k| ≤ ((A 1 R : ℕ) : ℤ)
    obtain ⟨i, rfl⟩ := (hIdem4 D.n D'.n).surjective i
    obtain ⟨j, rfl⟩ := (hIdem4 D.n D'.n).surjective j
    obtain ⟨k, rfl⟩ := (hIdem4 D.n D'.n).surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [hPlaceLPos, concat_apply_equiv, Sum.elim_inl, Sum.elim_inr, block_diag_apply_equiv, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero] <;>
      first | exact (c1 _ _ _).trans hR | exact (c2 _ _ _).trans hR | positivity
  · rintro ⟨p, u⟩
    obtain ⟨i, rfl⟩ := (hIdem4 D.n D'.n).surjective (p : Fin (D.n + D'.n))
    rcases i with i | i
    · have e : FiniteCoords.e (K := ℝ) (prodDatum D D').y₀ (hIdem4 D.n D'.n (.inl i), u) = FiniteCoords.e (K := ℝ) D.y₀ (i, u) := by
        show hJT D.y₀ D'.y₀ (hIdem4 D.n D'.n (.inl i)) = D.y₀ i
        rw [concat_apply_equiv]; rfl
      rw [e]
      exact polynomial_witness_bound_mono (a1 (i, u)) (by omega)
    · have e : FiniteCoords.e (K := ℝ) (prodDatum D D').y₀ (hIdem4 D.n D'.n (.inr i), u) = FiniteCoords.e (K := ℝ) D'.y₀ (i, u) := by
        show hJT D.y₀ D'.y₀ (hIdem4 D.n D'.n (.inr i)) = D'.y₀ i
        rw [concat_apply_equiv]; rfl
      rw [e]
      exact polynomial_witness_bound_mono (a2 (i, u)) (by omega)

end PureShimuraBounds2.Ackermann2
