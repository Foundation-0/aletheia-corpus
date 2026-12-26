/- Reading edition
Assembles pair data, cut conditions and eigenvector decompositions to verify the
complex-structure statement for representations with involution data.
-/

import P.PureShimura.C.ComplexifiedEigenstructure

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ComplexStructure
open Matrix Polynomial SubmoduleModel SubdataAndModularForms.A
open W (reindexRat realSquareMatrix FrameworkConditions Pair)
theorem bounded_equiv_of_indep_specialization : ClassificationStatement := fun _ m => ⟨0, fun D ρ ψ a z y t e X q _ R hRAux => by
  obtain ⟨p, a0, hPairSpec⟩ := R.pair
  have hy := R.cut.2.1
  let φ := (hcLe2.restrictScalars ℚ).comp (ratMatrixToRealHom (m := m))
  obtain ⟨s, P, sc, ⟨l₁, h₁⟩, s1, hs⟩ := exists_spectral_decomposition (α := hcLe2 (realSquareMatrix a)) p.cm.2.2.2.1 (minpoly.monic (Algebra.IsIntegral.isIntegral a))
    ((aeval_algHom_apply φ a _).trans (by rw [minpoly.aeval, map_zero]))
  have α0 : hcLe2 (realSquareMatrix a) ≠ 0 := fun h => a0 (ratMatrixToRealHom_injective (ofReal_map_injective (h.trans (map_zero φ).symm)))
  have hs' : ∀ l ∈ s, IsSpectralProjection (hcLe2 (realSquareMatrix a)) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0 := fun l h => ⟨(hs l h).1, (hs l h).2.1, fun i0 => α0 (by
    have c0 : l.re ≠ 0 := fun hReZero => α0 ((hs l h).2.2.1 (Complex.ext hReZero i0))
    have : P l = 0 := Matrix.ext fun i j => Complex.ext
      (congrFun (eigenvector_eq_zero p hPairSpec c0 (v := fun i => (P l i j).re) (funext fun i => by
        simpa [hcLe2, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.re (congrFun₂ (hs l h).1.1 i j))) i)
      (congrFun (eigenvector_eq_zero p hPairSpec c0 (v := fun i => (P l i j).im) (funext fun i => by
        simpa [hcLe2, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.im (congrFun₂ (hs l h).1.1 i j))) i)
    rw [← mul_one (hcLe2 _), ← s1, Finset.sum_eq_zero fun l' h' => ?_, mul_zero]
    obtain ⟨σ, rfl⟩ := (hs l h).2.2.2 l' h'
    rw [← ((hs l h).1.map σ (complexified_rat_fixed_by_ring_hom σ a)).eq (hs _ h').1, this, Matrix.map_zero _ (map_zero σ)])⟩
  by_cases d : ∀ l ∈ s, (hcLe2 (doubledPeriodMatrix ρ z y) * (P l * hcLe2 (realSquareMatrix (e 0)))).trace = (hcLe2 (doubledPeriodMatrix ρ z y) * (P l * hcLe2 (realSquareMatrix (e 1)))).trace
  · obtain ⟨u, hu, -⟩ := mk s1 hs' (ε := fun _ => Complex.I) fun _ _ => Complex.I_mul_I
    refine ⟨fun _ => u, fun _ => hu, fun h e' x H _ => .inl ⟨rfl, fun b k => ?_⟩⟩
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ a).le k
    have c : ∀ i, ((realSquareMatrix (aeval a Q) * realSquareMatrix (e' i) * doubledPeriodMatrix ρ z x).trace : ℂ) =
        ∑ l ∈ s, (Q.map (algebraMap ℚ ℂ)).eval l * (hcLe2 (doubledPeriodMatrix ρ z y) * (P l * hcLe2 (realSquareMatrix (e i)))).trace := fun i => by
      obtain ⟨-, rfl, A, l, w⟩ := H i
      have n : Commute A (realSquareMatrix (aeval a Q)) := by
        rw [realSquareMatrix_eq_cast, ← aeval_algHom_apply]
        exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ _) l.2.1
      have : realSquareMatrix (aeval a Q) * realSquareMatrix (e' i) * doubledPeriodMatrix ρ z (h i *ᵥ y) = A * (realSquareMatrix (aeval a Q) * realSquareMatrix (e i) * doubledPeriodMatrix ρ z y) * A⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, n.eq, mul_assoc _ A, ← w, ← mul_assoc, mul_assoc _ A, lift_mul_doubledPeriodMatrix p l, ← mul_assoc, mul_assoc _ A,
          (inv_mul_and_det p l).2.1, mul_one]
      rw [this, trace_mul_cycle, (inv_mul_and_det p l).1, one_mul, trace_mul_comm]
      rw [show ∀ M : SquareMatrix m ℝ, (M.trace : ℂ) = (hcLe2 M).trace from AddMonoidHom.map_trace (algebraMap ℝ ℂ), map_mul, map_mul, show hcLe2 (realSquareMatrix (aeval a Q)) = _ from (aeval_algHom_apply φ a Q).symm, ← aeval_map_algebraMap ℂ,
        ← mul_one (aeval _ _), ← s1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, trace_sum]
      exact Finset.sum_congr rfl fun l k => by
        rw [show φ a = hcLe2 (realSquareMatrix a) from rfl, ev (hs l k).1.1, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    change (ratMatrixToRealHom (aeval a Q * _) * _).trace = 0
    rw [map_mul, map_sub, mul_sub, sub_mul, trace_sub, sub_eq_zero]
    exact Complex.ofReal_injective ((c 0).trans ((Finset.sum_congr rfl fun l k => by rw [d l k]).trans (c 1).symm))
  push Not at d
  obtain ⟨l₀, h₀, d⟩ := d
  choose! ε e1 e2 using fun i l => change_support_weight_bound p hy R.cut.2.2.2 hRAux s1 (fun l h => ⟨(hs l h).1, (hs l h).2.2.2⟩) (l := l) h₀
    (Fin.forall_fin_two.2 ⟨d, d.symm⟩) i
  choose u hu hWitness using fun i => mk s1 hs' (e1 i)
  refine ⟨fun i => u (i + 1), fun i => hu _, fun h e' x H k => .inr ?_⟩
  choose g hx A l w using H
  have W : ∀ i, ∀ l ∈ s, 0 < l.im → ∃ w, w ≠ 0 ∧ hcLe2 (realSquareMatrix a) *ᵥ w = l • w ∧ hcLe2 (realSquareMatrix (e' i)) *ᵥ w = w ∧ hcLe2 (realSquareMatrix (e' (i + 1))) *ᵥ w = 0 ∧
      hcLe2 (doubledPeriodMatrix ρ z x - u i) *ᵥ w = 0 := fun i c cs ci => by
    have n := (isAut_of_mem_component (g (i + 1))).1.1
    obtain ⟨B, b, b'⟩ := diagonal_equalizer_stable p hy (mul_mem_component (inv_mem_component (g (i + 1))) (g i)) (by
      rw [← mulVec_mulVec, hx, ← hx (i + 1), mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec])
    obtain ⟨v, v0, v1, v2, v3, hVConclusion⟩ := e2 i c cs _ b' (Commute.map b.2.1 hcLe2)
    have l' := mul24 (l (i + 1)) b
    rw [mul_nonsing_inv_cancel_left _ _ n] at l'
    have mv : ∀ X Y, X * (A (i + 1) * B) = A (i + 1) * B * Y → hcLe2 X *ᵥ hcLe2 (A (i + 1) * B) *ᵥ v = hcLe2 (A (i + 1) * B) *ᵥ hcLe2 Y *ᵥ v :=
      fun X Y h => by rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, h, map_mul]
    obtain ⟨hAtIndex, hIndexAux, -⟩ := inv_mul_and_det p (l i)
    have hIntertwining : ∀ X Y, A i * X = Y * A i → A (i + 1) * B * X = Y * (A (i + 1) * B) →
        (A i)⁻¹ * (A (i + 1) * B) * X = X * ((A i)⁻¹ * (A (i + 1) * B)) := fun X Y f f' => (modular_uniform_below_budget p (l i)).mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, hIndexAux, one_mul, ← mul_assoc (A i), f, mul_assoc Y, ← mul_assoc (A i), hIndexAux, one_mul, f'])
    have ce := commute_of_mem_adjoin (commute_cast p i) (mem_adjoin_a_of_commute_all R.hCommutant2 (hIntertwining _ _ (l i).2.1 l'.2.1) fun x => hIntertwining _ _ ((l i).2.2 x) (l'.2.2 x))
    have a1 : hcLe2 (realSquareMatrix a) *ᵥ hcLe2 (A (i + 1) * B) *ᵥ v = c • hcLe2 (A (i + 1) * B) *ᵥ v := by rw [mv _ _ l'.2.1.symm, v1, mulVec_smul]
    refine ⟨_, fun z => v0 (mulVec_injective_iff_isUnit.2 ((modular_uniform_below_budget p l').map hcLe2) (z.trans (mulVec_zero _).symm)), a1, ?_, ?_, ?_⟩
    · rw [mv _ (realSquareMatrix (e i)), v2]
      rw [← one_mul (A (i + 1) * B), ← hIndexAux, mul_assoc (A i), ← mul_assoc, w, mul_assoc, ce, mul_assoc (A i)]
    · rw [mulVec_mulVec, ← map_mul, ← mul_assoc, w, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hVConclusion, mulVec_zero]
    · rw [map_sub, sub_mulVec, hWitness i c cs ci _ a1, mv _ _ (hx i ▸ (lift_mul_doubledPeriodMatrix p l' y).symm), v3, mulVec_smul, sub_self]
  have C := fun i => rank_mul_add_card_le_and_ker_of_eigenvectors (s := s) fun c cs => (hs' c cs).2.2.lt_or_gt.elim (fun ci => by
    obtain ⟨w, hWSpec, hWidthBound, hWAux, hWWeights, hScaleLe⟩ := W i _ (hs' c cs).2.1 (by simpa using ci)
    exact ⟨star w, star_ne_zero.2 hWSpec, by rw [complexify_mulVec_star, hWidthBound]; simp, by rw [complexify_mulVec_star, hWAux], by rw [complexify_mulVec_star, hWWeights, star_zero],
      by rw [complexify_mulVec_star, hScaleLe, star_zero]⟩) (W i c cs)
  simp only [← map_mul, realSquareMatrix_eq_cast, sc] at C
  simp only [← realSquareMatrix_eq_cast, (rank_cast_eq _).1] at C
  have r1 : ∀ i, (e' i).rank = (e i).rank := fun i => by rw [← (rank_cast_eq _).2, growthRate (modular_uniform_below_budget p (l i)) (w i), (rank_cast_eq _).2]
  have r2 : (e' 0 * e' 1).rank = (e' 1 * e' 0).rank := by
    rw [← (rank_cast_eq _).2, ← (rank_cast_eq (e' 1 * _)).2, ← rank_transpose, realSquareMatrix_eq_cast, realSquareMatrix_eq_cast, map_mul, map_mul]
    exact growthRate (isUnit_form p) (by rw [transpose_mul, mul_assoc, ← realSquareMatrix_eq_cast, ← realSquareMatrix_eq_cast, adjoin_eq_ev p (l 0) (w 0), ← mul_assoc, adjoin_eq_ev p (l 1) (w 1), mul_assoc])
  refine ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (sc ▸ Finset.card_pos.2 ⟨_, h₁⟩)) (C 0).1, fun i v v1 v2 => ?_⟩
  have k' : (e' 1).rank ≤ (e' 0 * e' 1).rank + (minpoly ℚ a).natDegree := by rwa [r1, ← p.cross.1, ← r1, r2]
  have := (C i).2 (by fin_cases i; exacts [k, k']) (fun i => v i) (by rw [complexify_mulVec_ofReal, v1]) (by rw [complexify_mulVec_ofReal, v2]; rfl)
  rw [complexify_mulVec_ofReal, sub_mulVec] at this
  show _ = u (i + 1 + 1) *ᵥ v
  rw [show i + 1 + 1 = i by fin_cases i <;> rfl]
  exact sub_eq_zero.1 (funext fun j => Complex.ofReal_injective (congrFun this j))⟩
end PureShimura2.ModularFunctionBounds.ComplexStructure
