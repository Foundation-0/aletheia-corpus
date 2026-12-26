/- Reading edition
Shows that the complexified span projection fixes domain points, commutes with complex
adjoint maps and annihilates a local eigenspace cut out by adjoint relations, then
assembles the projection property package.
-/

import P.PureShimura.V.VectorFieldJetsAndConjugationAxioms
import P.PureShimura.S.SpanProjectionOfDomain
import P.PureShimura.C.ComplexStructureProjectors
import P.PureShimura.M.MatrixExponentialProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.SpanProjection
open Matrix Complex Filter Topology PureShimura2.L
open NormedSpace (exp)
variable {D : Datum2} {e : SquareMatrix D.n ℝ} {y : Vec2 D.n ℝ}

theorem special_closure_of_analytic_curve (a w : Vec2 D.n ℂ) : (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w).trace = 0 := by
  have u := (killing_det_ne_zero (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (killingMatrix2 D.L ℂ)⁻¹).trace) (show (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w)ᵀ * killingMatrix2 D.L ℂ =
      killingMatrix2 D.L ℂ * -(ad D.L ℂ w * (ad D.L ℂ a * ad D.L ℂ a)) by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad D.L ℂ w)ᵀ * (ad D.L ℂ a)ᵀ * ad_transpose_killing (L := D.L) a -
      (ad D.L ℂ w)ᵀ * ad_transpose_killing (L := D.L) a * ad D.L ℂ a + ad_transpose_killing (L := D.L) w * ad D.L ℂ a * ad D.L ℂ a)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose] at this
  rw [trace_mul_cycle (killingMatrix2 D.L ℂ), nonsing_inv_mul _ u, one_mul, trace_neg, trace_mul_comm (ad D.L ℂ w)] at this
  linear_combination this / 2
theorem single_eq_complexify_single {n : ℕ} (i : Fin n) : (Pi.single i 1 : Vec2 n ℂ) = permutationTags (Pi.single i 1) := funext fun j => by
  simp [permutationTags, Pi.single_apply, apply_ite ofReal]
theorem hasDerivAt_ad_mulVec {u v : ℝ → Vec2 D.n ℂ} {u' v' : Vec2 D.n ℂ} (a : HasDerivAt u u' 0) (b : HasDerivAt v v' 0) :
    HasDerivAt (fun t => ad D.L ℂ (u t) *ᵥ v t) (ad D.L ℂ u' *ᵥ v 0 + ad D.L ℂ (u 0) *ᵥ v') 0 := hasDerivAt_pi.2 fun i => by
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 a k).mul_const _).fun_mul (hasDerivAt_pi.1 b j)
theorem compare_of_coordinate_dependence {P : Vec2 D.n ℂ → Prop} (k : ∀ᶠ x in 𝓝[D.X] y, P (permutationTags x)) (Z : Vec2 D.n ℝ) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧
    ∃ u : ℝ → Vec2 D.n ℂ, u 0 = permutationTags x ∧ HasDerivAt u (ad D.L ℂ (permutationTags Z) *ᵥ permutationTags x) 0 ∧ ∀ᶠ t in 𝓝 0, P (u t) :=
  (Eventually.and self_mem_nhdsWithin (eventually_eventually_nhdsWithin.2 k)).mono fun x m =>
    ⟨m.1, fun t => permutationTags (exp (t • ad D.L ℝ Z) *ᵥ x), by simp, (hxBound3 _ x (complexifyLinear _)).congr_deriv (complexAdjoint_complexify Z x).symm,
      (tendsto_nhdsWithin_iff.2 ⟨((continuous_exp_smul_const _).matrix_mulVec continuous_const).tendsto' 0 x (by simp),
        .of_forall fun t => by rw [← ad_smul]; exact exp_ad_mem_hermitianDomain _ m.1⟩).eventually m.2⟩
variable (y) in
def liftedPartialOne : Set (Vec2 D.n ℂ) := {w | ∀ᶠ x in 𝓝[D.X] y, -I • ad D.L ℂ (permutationTags x) *ᵥ w + ad D.L ℂ (permutationTags x) *ᵥ ad D.L ℂ (permutationTags x) *ᵥ w = 0}
theorem ad_mulVec_mem_localEigenSpace (Z : Vec2 D.n ℝ) : ∀ w ∈ liftedPartialOne y, ad D.L ℂ (permutationTags Z) *ᵥ w ∈ liftedPartialOne y := fun w m =>
  (compare_of_coordinate_dependence (P := fun u => -I • ad D.L ℂ u *ᵥ w + ad D.L ℂ u *ᵥ ad D.L ℂ u *ᵥ w = 0) m Z).mono fun x ⟨_, u, u0, d, k⟩ => by
    have d1 := hasDerivAt_ad_mulVec d (hasDerivAt_const 0 w)
    have := ((d1.fun_const_smul (-I)).fun_add (hasDerivAt_ad_mulVec d d1)).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq k)
    have z := congrArg (ad D.L ℂ (permutationTags Z) *ᵥ ·) k.self_of_nhds
    simp only [u0, ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, mulVec_zero, add_zero, mulVec_sub, mulVec_add, mulVec_smul] at this z
    linear_combination (norm := module) z - this
theorem automorphism_sub_mem_localEigenSpace {g : SquareMatrix D.n ℂ} (a : N.isAutomorphismMatrix D g) (k : ∀ᶠ x in 𝓝[D.X] y, N.movesTo D g x x) (Z : Vec2 D.n ℝ) :
    g *ᵥ permutationTags Z - permutationTags Z ∈ liftedPartialOne y := by
  refine (compare_of_coordinate_dependence (P := fun u => I • ad D.L ℂ u *ᵥ (u - g *ᵥ u) = -(u - g *ᵥ u)) (k.mono fun x m => ?_) Z).mono
    fun x ⟨m, u, u0, d, k⟩ => ?_
  · rw [← smul_mulVec]
    exact Upper.wt (tripotent_of_mem_period (mem_periods_of_mem_domain m.1)) (by rw [Upper, ← upperProj_eq]; exact m.2)
  have d1 : HasDerivAt (fun t => u t - g *ᵥ u t) (_ - g *ᵥ ad D.L ℂ (permutationTags Z) *ᵥ permutationTags x) 0 :=
    d.fun_sub (hasDerivAt_pi.2 fun i => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.1 d j).const_mul (g i j))
  have t := ((hasDerivAt_ad_mulVec d d1).fun_const_smul I).unique (d1.fun_neg.congr_of_eventuallyEq k)
  have z := k.self_of_nhds
  rw [u0] at z t
  have l := congrArg (· *ᵥ (g *ᵥ permutationTags Z - permutationTags Z)) (weight_relations (tripotent_of_mem_period (mem_periods_of_mem_domain m)) (W := ad D.L ℂ (permutationTags x - g *ᵥ permutationTags x)) (by
    rw [← ad_iad_mulVec_commutator, iSmulAd, smul_mulVec, z, ad_neg])).2.1
  have r : I • ad D.L ℂ (permutationTags x) *ᵥ ad D.L ℂ (g *ᵥ permutationTags Z - permutationTags Z) *ᵥ g *ᵥ permutationTags x = -(ad D.L ℂ (g *ᵥ permutationTags Z - permutationTags Z) *ᵥ g *ᵥ permutationTags x) := by
    have z := congrArg (ad D.L ℂ (permutationTags Z) *ᵥ ·) z
    simp only [ad_bracket_eq_commutator, ad_sub, harm.monoElt a.2, sub_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_neg] at t z ⊢
    linear_combination (norm := module) z - t
  generalize g *ᵥ permutationTags Z - permutationTags Z = w at l r ⊢
  rw [show ad D.L ℂ w *ᵥ g *ᵥ permutationTags x = ad D.L ℂ (permutationTags x - g *ᵥ permutationTags x) *ᵥ w - ad D.L ℂ (permutationTags x) *ᵥ w by
    rw [ad_sub, sub_mulVec, ad_mul_vec_antisymm w]; abel] at r
  have r := congrArg (ad D.L ℂ (permutationTags x) *ᵥ ·) r
  have c := congrArg (· *ᵥ w) (ad_complex_cube (mem_periods_of_mem_domain m))
  simp only [posProj, iSmulAd, smul_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, zero_mulVec, mulVec_sub, mulVec_neg, pow_three,
    neg_mulVec] at l r c
  generalize ad D.L ℂ (permutationTags x - g *ᵥ permutationTags x) *ᵥ w = q at l r
  have l' := (smul_eq_zero.1 (show (2⁻¹ * I) • (ad D.L ℂ (permutationTags x) *ᵥ q + I • ad D.L ℂ (permutationTags x) *ᵥ ad D.L ℂ (permutationTags x) *ᵥ q) = 0 by
    linear_combination (norm := module) l)).resolve_left (by simp)
  linear_combination (norm := module) l' - r - I • c

variable (h : IsCompactFactorProjection D e)
include h
theorem squareSlot_map_ofReal : IsAdCompatible D (e.map ofReal) := (slotOf h).map ofRealHom
theorem defectIdeal (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) {W : Set (Vec2 D.n ℂ)} (c : ∀ Z, ∀ w ∈ W, ad D.L ℂ (permutationTags Z) *ᵥ w ∈ W)
    (k : ∀ w ∈ W, s • ad D.L ℂ (permutationTags y) *ᵥ w + ad D.L ℂ (permutationTags y) *ᵥ ad D.L ℂ (permutationTags y) *ᵥ w = 0) : ∀ w ∈ W, e.map ofReal *ᵥ w = 0 := by
  let S : Submodule ℝ (Vec2 D.n ℝ) :=
    { carrier := {v | ∀ w ∈ W, complexifyLinear _ v ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ w = 0}
      add_mem' := fun a b w p => by rw [map_add, add_dotProduct, a w p, b w p, add_zero]
      zero_mem' := fun w _ => by rw [map_zero, zero_dotProduct]
      smul_mem' := fun r a b w p => by rw [map_smul, smul_dotProduct, b w p, smul_zero] }
  have m : y ∈ S := fun w p => by
    have := congrArg trace (ext_of_mulVec_single (M := s • (ad D.L ℂ (permutationTags y) * ad D.L ℂ w) +
      ad D.L ℂ (permutationTags y) * ad D.L ℂ (permutationTags y) * ad D.L ℂ w) (N := 0) fun i => by
        simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec, ad_mul_vec_antisymm w, single_eq_complexify_single, mulVec_neg, smul_neg, ← neg_add, neg_eq_zero]
        exact k _ (c _ w p))
    rw [trace_add, special_closure_of_analytic_curve, add_zero, trace_smul, trace_zero, ← killing_eq_trace_ad_mul] at this
    exact (smul_eq_zero.1 this).resolve_left s0
  have le : fourPermutations D ≤ S := Submodule.span_le.2 fun x p => by
    obtain ⟨b, q, rfl⟩ := (hermitianDomain_complexModel_eq_image (mem_periods_of_mem_domain hy)).1.le ((component_eq_domain hy).ge p)
    obtain ⟨Y, -, r, -⟩ := cayley_eq_exp_ad (mem_periods_of_mem_domain hy) q
    exact r ▸ (N.MatrixExponential.exp_properties.1 _ _).2.1 S (fun v a w p => by
      rw [← complexify_eq_linear, ← complexAdjoint_complexify, Datum2.complexAdjoint, killing_ad_mulVec_left, neg_eq_zero]; exact a _ (c Y w p)) y m
  refine fun w p => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (funext fun i => ?_)
  have := le (h.2 (Pi.single i 1)).1 w p
  rw [mulVec_single_one] at this
  rwa [mulVec_mulVec, ← (squareSlot_map_ofReal h).killingMatrix2, ← mulVec_mulVec]
theorem projection_complex_fixes_point (hy : y ∈ D.X) : e.map ofReal *ᵥ permutationTags y = permutationTags y := by rw [← complexify_mulVec2, h.1 y hy]
theorem projection_mul_pointMatrix_eq (hy : y ∈ D.X) : e.map ofReal * D.bracket2 y = D.bracket2 y := by
  rw [Datum2.bracket2, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, Datum2.complexAdjoint, ← (squareSlot_map_ofReal h).ad, projection_complex_fixes_point h hy]
theorem powAct (c : HasBoundedDuplicationModel D) (s : ∀ i j, c.σ (e i j) = e i j) : c.h * e.map ofReal = e.map ofReal * c.h := by
  obtain ⟨m, m', a, -, o⟩ := c.ok
  have i := mul_nonsing_inv _ a.1
  have i' := mul_eq_one_comm.1 i
  have p := projection_mul_pointMatrix_eq h m'
  have squareSlot_map_ofReal := squareSlot_map_ofReal h
  have hMapFix : c.σ.mapMatrix (e.map ofReal) = e.map ofReal := Matrix.ext s
  have q : e.map ofReal * e.map ofReal = e.map ofReal := (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [exists_lattice_matrix_factorization h]; rfl)
  have id := fun W => defectIdeal h m I_ne_zero (W := W)
  generalize c.h⁻¹ = g at i i'
  generalize e.map ofReal = E at *
  have c1 : IsAdCompatible D (1 - g * E * c.h) := fun x => by
    linear_combination (norm := noncomm_ring) i' * ad D.L ℂ x * g * E * c.h - g * a.2 x * g * E * c.h -
      g * ad D.L ℂ (c.h *ᵥ x) * i * E * c.h - g * squareSlot_map_ofReal (c.h *ᵥ x) * c.h + g * E * a.2 x
  have c2 : IsAdCompatible D (c.σ.mapMatrix.symm (1 - g * E * c.h)) := c1.map c.σ.symm.toRingHom
  have z : c.σ.mapMatrix.symm (1 - g * E * c.h) * D.bracket2 c.y = 0 := c.σ.mapMatrix.injective (by
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero, RingEquiv.mapMatrix_apply]
    linear_combination (norm := noncomm_ring) g * E * o - g * p * c.h * (D.bracket2 c.y).map c.σ - g * o - i' * (D.bracket2 c.y).map c.σ)
  have z' := congrArg c.σ.mapMatrix (show E * c.σ.mapMatrix.symm (1 - g * E * c.h) = 0 from mulVec_injective (funext fun v => (mulVec_mulVec v E _).symm.trans
    ((id (Set.range (c.σ.mapMatrix.symm (1 - g * E * c.h)).mulVec) (by
      rintro Z _ ⟨v, rfl⟩; exact ⟨ad D.L ℂ (permutationTags Z) *ᵥ v, by rw [mulVec_mulVec, mulVec_mulVec, c2]⟩) (by
      rintro _ ⟨v, rfl⟩
      rw [Datum2.bracket2, mul_neg, neg_eq_zero, mul_smul_comm, smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℂ)), mul_add, mul_smul_comm, pow_two, ← mul_assoc,
        Datum2.complexAdjoint, ← c2, mul_assoc (ad _ _ _), ← c2] at z
      simpa only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec] using congrArg (· *ᵥ v) z) _ ⟨v, rfl⟩).trans
        (zero_mulVec v).symm)))
  rw [map_mul, RingEquiv.apply_symm_apply, map_zero, hMapFix] at z'
  have d := toLin'.map_eq_zero_iff.1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := toLin' (g * E * c.h - E)) (by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul]
    congr 1
    linear_combination (norm := noncomm_ring) g * E * i * E * c.h + g * q * c.h + q + z' + z' - squareSlot_map_ofReal.mul_eq_smul_one_of_reverse c1)).1 (by
    rw [trace_toLin'_eq, trace_sub, trace_mul_cycle, i, one_mul, sub_self]))
  linear_combination (norm := noncomm_ring) i * E * c.h - c.h * d
omit h
theorem flip_conjugate_holds : CompactProjectionLaws := fun D e h => ⟨exists_lattice_matrix_factorization h, fun x => ⟨((squareSlot_map_ofReal h).ad x).symm, (squareSlot_map_ofReal h x).trans ((squareSlot_map_ofReal h).ad x).symm⟩, powAct h,
  fun y hy => ⟨fun g g' q => ⟨congrArg Classical.epsilon (funext fun x => by
    rw [N.movesTo, N.movesTo, ← projection_complex_fixes_point h hy, mulVec_mulVec, mulVec_mulVec, q]), by
    have c : D.e2 (D.co D.y₀ y) * e.map ofReal = e.map ofReal * D.e2 (D.co D.y₀ y) :=
      ((Commute.one_left _).add_left (squareSlot_map_ofReal h _)).add_left ((Commute.pow_left (squareSlot_map_ofReal h _) 2).smul_left _)
    have k : ∀ g, D.bracket2 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.bracket2 D.y₀ =
        D.bracket2 D.y₀ * (g * e.map ofReal) * D.e2 (D.co D.y₀ y) * D.bracket2 D.y₀ := fun g => by
      linear_combination (norm := noncomm_ring) D.bracket2 D.y₀ * g * c * D.bracket2 D.y₀ - D.bracket2 D.y₀ * g * D.e2 (D.co D.y₀ y) * projection_mul_pointMatrix_eq h basePoint_mem
    rw [Datum2.idx5, Datum2.idx5, k g, k g', q]⟩, fun g a k => by
    have z : e.map ofReal * g = e.map ofReal := ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, single_eq_complexify_single]
      exact defectIdeal h hy (neg_ne_zero.2 I_ne_zero) ad_mulVec_mem_localEigenSpace (fun w m => m.self_of_nhdsWithin hy) _ (automorphism_sub_mem_localEigenSpace a k _)
    refine ((isUnit_iff_isUnit_det (gᵀ * killingMatrix2 D.L ℂ)).2 (by
      rw [det_mul, det_transpose]; exact a.1.mul (killing_det_ne_zero D.mem).isUnit)).mul_left_cancel ?_
    rw [← mul_assoc, harm.killingMatrix2 a.2 (mul_nonsing_inv g a.1), mul_assoc, ← (squareSlot_map_ofReal h).killingMatrix2, ← mul_assoc, ← transpose_mul, z]⟩⟩

end PureShimura2.scaleFactor5.SpanProjection
