/- Reading edition
Shows points of small height admit a bounded level function, and proves growth and
reduction counting properties from lattice and reduction inputs for an admissible growth
function.
-/

import P.SpecialSubvarieties.R.RecordCountingImplicationSchemes
import P.SpecialSubvarieties.S.SiegelSetReductionBounds
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.C
open Matrix PureShimura2 MixedShimura3 MixedShimura3.D ShimuraComponentBounds.extendedDegree
open PureShimura2.LinearGroup.ResidueSubspaceFamily (exists_basis_of_siegelModel)
open Siegel2 (SymplecticIndex)
open PureShimuraBounds2 (CellAssignment isBoundedDatum LevelFunction MonotoneWithAckermannLowerBound hxPolar)
open GrowthBounds (E Le)
open ZilberPink3.S (segmentProfile pow_le_of_le_max)
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree
variable {F : ℕ → ℕ} {D : Datum2} {R R' : ℕ}

theorem isBoundedDatum_mono6 (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' := ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩,
  fun j => let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
variable (a : OptimalSubvarietyInputs)
include a
theorem level_of_small_height {P c y} (s : CellAssignment R P) (h : D.IntegralChangeOfBasis P c y) (p : 0 < c) (l : c⁻¹ ≤ R) : LevelFunction D R y :=
  have q := (inv_pos.2 p).trans_le l
  ⟨P, s, integralChange_mono_const a (one_div_pos.2 q) ((one_div _).le.trans (inv_le_of_inv_le₀ p l)) h⟩
theorem growth_property_of_reduction (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (G : MonotoneWithAckermannLowerBound F) : firstBlockLevelBound F := by
  have up : ∀ {R k y}, GrowthBounds.ScaleAtLeast65536 R → Le k (E 2 R) y → k ≤ 99 → y ≤ F R := fun b l o =>
    (GrowthBounds.le_E_succ_of_Le b (l.mono o)).trans (iterate_bound_step G (m := 0) b le_rfl)
  have A : ∀ {R y}, y ≤ R → Le 0 (E 2 R) y := fun l => .pairSub (GrowthBounds.le_E_of_le 2 l)
  have n1 : ∀ {R}, Le 0 R 1 := .discriminant_estimates_le_bound
  have hLeTwo : ∀ {R}, Le 0 R 2 := .discriminant_estimates_le_bound
  refine ⟨fun D D' E' e R y y' p s s' ⟨P, u, v⟩ ⟨P', u', v'⟩ => ?_, fun g D _ π R τ s hg s2 hIterAux5 t => ?_⟩
  · have hRPos6 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s.1)
    have ce : Le 1 (E 2 R) (Fintype.card (Fin D.n ⊕ Fin D'.n)) := (ZilberPink3.S.ad (A s.2.1.1) (A s'.2.1.1)).of_le2 (by simp)
    have nu := up s.1 (segmentProfile (ZilberPink3.S.ad (pow_le_of_le_max ce hLeTwo) n1) (A le_rfl)) (by norm_num)
    refine level_of_small_height a (P := ⟨LinearGroup.shiftedVertexProduct e P.1 P'.1, LinearGroup.shiftedVertexProduct e P⁻¹.1 P'⁻¹.1, by rw [LinearGroup.SubmoduleModel.block_diag_mul, P.mul_inv, P'.mul_inv, LinearGroup.SubmoduleModel.block_diag_one],
      by rw [LinearGroup.SubmoduleModel.block_diag_mul, P.inv_mul, P'.inv_mul, LinearGroup.SubmoduleModel.block_diag_one]⟩) (cellAssignment_mono2 (fun i j => ⟨blockSum_entry_bound e (fun i j => (u i j).1) (fun i j => (u' i j).1) i j,
        blockSum_entry_bound e (fun i j => (u i j).2) (fun i j => (u' i j).2) i j⟩) (lt_growth_self G R).le)
      (siegel_bound_blockSum a.G.f.hSubstitutionInput p (one_div_pos.2 hRPos6) P P' _ y y' rfl v v') (by positivity) ?_
    rw [inv_div, one_mul, div_div_eq_mul_div, div_one]
    exact_mod_cast nu
  · obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
    have hRPos6 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s2.1)
    obtain ⟨c₁, c1, c0, k₁⟩ := Siegel2.explicit_reduced_metric_bounds g (1 / R) (one_div_pos.2 hRPos6) R s2.1 hg (by rw [one_div, inv_inv])
    obtain ⟨P, hPCond, hPSpec⟩ := exists_reduction_matrix a h c0
    have cg : Le 2 (E 2 R) (Fintype.card (SymplecticIndex g × SymplecticIndex g)) := (segmentProfile (ZilberPink3.S.ad (A hg) (A hg)) (ZilberPink3.S.ad (A hg) (A hg))).of_le2 (by simp)
    have nu := up s2.1 (segmentProfile (segmentProfile (ZilberPink3.S.ad (segmentProfile hLeTwo (A hg)) hLeTwo) (ZilberPink3.S.ad (pow_le_of_le_max cg hLeTwo) n1)) (pow_le_of_le_max (Le.pairSub (j := 0) le_rfl) hLeTwo)) (by norm_num)
    refine level_of_small_height a (cellAssignment_mono2 (cell_assignment_of_inv_bound (x := R) P fun k i => ?_) (up s2.1 (ZilberPink3.S.ad (segmentProfile (A s2.2.1.1).factorial3
      (pow_le_of_le_max (ZilberPink3.S.ad (A le_rfl) n1) (A s2.2.1.1))) (ZilberPink3.S.ad (A le_rfl) n1)) (by norm_num))) (hPSpec _ t.1 (k₁ _ t).1) (by positivity) ?_
    · obtain ⟨p, q, o⟩ := hPCond k i
      obtain ⟨Q, hFrameCond, hFrameAux, hFrameBound, hFrameSpec⟩ := hIterAux5 i p q
      rw [LinearGroup.ResidueSubspaceFamily.basisCombination_single] at hFrameSpec
      have := (algebraic_height_properties R (algebraMap ℚ ℂ (b i p q)) ⟨Q, hFrameCond, hFrameAux, hFrameBound, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
        ((congrArg _ hFrameSpec).trans (map_zero _))⟩).1
      rw [map_intCast, Complex.norm_intCast] at this
      rw [o]; exact_mod_cast this
    · rw [inv_div, div_eq_mul_inv, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.2 c0).le c1 2) (by positivity)).trans (by exact_mod_cast nu)
theorem reduction_counting_holds : VectorBoundImplication F := by
  rintro ms hReductionInput G red ⟨r1, r2⟩ g r B R hg ⟨s1, s2, hFrameData, hIterAux5⟩ N l p n1 h1 ⟨P, u, v⟩ h3 ⟨h4, N', h5, hNPrimeCond⟩
  have hRPos6 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s1.1)
  have f1 := (lt_growth_self G R).le
  obtain ⟨e, he, ms⟩ := ms g r (1 / R) (one_div_pos.2 hRPos6) R s1.1 (by omega) (by omega) (by rw [one_div, inv_inv])
  obtain ⟨H, L, hHLCond, hHLAux, hHLSpec⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨w, hw⟩ := ((hReductionInput _ _ _ (PureShimura2.L.compatible_of_admissible h3.2)).2.1 N').1 hNPrimeCond
  have hReduction := (red B.E _ (isBoundedDatum_mono6 hFrameData (f1.trans (lt_growth_self G _).le))).2.1 _ _ N' w (r1 _ _ _ _ _ _ _ B.levelPowerOperator_prod (isBoundedDatum_mono6 s2 f1) (isBoundedDatum_mono6 s1 f1)
    (r2 g _ _ _ R _ B.sum_single_mul_eq (by omega) s2 hIterAux5 h1.2.1) (level_of_small_height a (cellAssignment_mono2 u f1) v (one_div_pos.2 hRPos6) (by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 f1))) (PureShimura2.L.compatible_of_admissible h3.2) hw
  have e1 : 3 ^ e ≤ hxPolar F R := (GrowthBounds.le_E_succ_of_Le s1.1 ((pow_le_of_le_max (Le.discriminant_estimates_le_bound (j := 0)) (Le.pairSub (j := 0) he)).mono (by norm_num))).trans
    ((iterate_bound_step G (m := 0) s1.1 le_rfl).trans (iterate_mono_count G (by norm_num) R))
  have e2 : F (F (F R)) ≤ hxPolar F R := iterate_mono_count G (m := 3) (by norm_num) R
  have hTwoLeBound : 2 ≤ hxPolar F R := le_trans (le_trans (by norm_num) s1.1) (iterate_mono_count G (m := 0) (by norm_num) R)
  have hLeBound := (Nat.lt_pow_self (by norm_num)).le.trans e1
  generalize hxPolar F R = C at *
  have k : ∀ (z : ℤ) (c d : ℕ), |z| ≤ (c * N ^ d : ℕ) → c ≤ C → d ≤ C → |(z : ℝ)| ≤ C * N ^ C := fun z c d h s t => by
    exact_mod_cast h.trans (Int.ofNat_le.2 (Nat.mul_le_mul s (Nat.pow_le_pow_right n1 t)))
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ C * N ^ C := fun z h => k z _ e (h.trans (by
    exact_mod_cast (Nat.pow_le_pow_left (show N + 2 ≤ 3 * N by omega) e).trans_eq (mul_pow _ _ _))) e1 hLeBound
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => w x.1 x.2, Sum.rec (fun x => y _ (hHLCond _ _ _).1) fun x => k _ _ 2 ((hReduction _ _).trans (by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2))) e2 hTwoLeBound,
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans hHLAux.symm,
    ⟨L, fun k i j => y _ (hHLCond k i j).2, hHLSpec⟩, N', hw⟩
end ShimuraComponentBounds.C
