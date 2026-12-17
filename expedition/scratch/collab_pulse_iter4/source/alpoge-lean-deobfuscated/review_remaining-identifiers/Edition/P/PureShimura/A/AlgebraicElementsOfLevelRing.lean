/- Reading edition
Shows that an element annihilated by a nonzero polynomial over the level ring already lies
in it, giving a closure property of that subring.
-/

import P.PureShimura.L.LevelSubringsOfLocalCoordinateRing

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : IsRegularCoweight e) {d j : ℕ} {y : r.O}

open Polynomial in
theorem curve_valuation_ratio_cases (wt : boundedFiberWitnesses) (n : ℕ) (P : (LevelVector r)[X]) (d : P.natDegree < n) (P0 : P ≠ 0) (h : aeval y P = 0) : y ∈ LevelVector r := by
  have := hermitianDomain2 r
  have := charZero_of_field r
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    have d0 : P.natDegree ≠ 0 := fun z => P0 (by
      rw [eq_C_of_natDegree_eq_zero z] at h ⊢
      rw [show P.coeff 0 = 0 from Subtype.ext ((aeval_C y _).symm.trans h), C_0])
    by_cases z : aeval y (derivative P) = 0
    · exact ih _ ((natDegree_derivative_lt d0).trans_le (Nat.le_of_lt_succ d)) (mt natDegree_eq_zero_of_derivative_eq_zero d0) z
    obtain ⟨a, v, q, hZDecomp⟩ := branchSelector r z
    obtain ⟨y₀, m, w, rfl⟩ := exists_levelVector_add_pow_mul r (a + 1) y
    have ev : ∀ Q : (LevelVector r)[X], aeval y₀ Q ∈ LevelVector r := fun Q => (aeval_algebraMap_apply r.O (⟨y₀, m⟩ : LevelVector r) Q).symm ▸ Subtype.prop _
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub (y₀ + p ^ (a + 1) * w) y₀ ((derivative P).map (algebraMap _ r.O))
    rw [eval_map_algebraMap, eval_map_algebraMap, q] at hc
    have c1 : aeval y₀ (derivative P) = p ^ a * (v - p * (w * c)) := by linear_combination -hc
    obtain ⟨i, hiMem, hi⟩ := levelRing_inv_mem r wt (mem_levelRing_of_p_pow_mul r a (c1 ▸ ev _)) (isUnit_of_dvd_sub_unit r.of_boundedStrip.1.2 (baseSubmodule2 r hZDecomp) ⟨-(w * c), by ring⟩)
    have le : LevelVector r ≤ LevelVector r ⊔ Subring.closure {w} := le_sup_left
    have hWMem : w ∈ LevelVector r ⊔ Subring.closure {w} := le_sup_right (α := Subring r.O) (Subring.subset_closure rfl)
    obtain ⟨k, hk⟩ := (P.map (Subring.inclusion le)).binomExpansion ⟨y₀, le m⟩ ⟨p ^ (a + 1) * w, mul_mem (pow_mem (natCast_mem _ p) _) hWMem⟩
    have t : ∀ (Q : (LevelVector r)[X]) x, ((Q.map (Subring.inclusion le)).eval x).1 = aeval x.1 Q := fun Q x => by
      rw [eval_map]; exact hom_eval₂ Q _ (Subring.subtype _) x
    have hk' := congrArg Subtype.val hk
    rw [derivative_map, t, Subring.coe_add, Subring.coe_add, Subring.coe_add, Subring.coe_mul, Subring.coe_mul, t, t,
      SubmonoidClass.coe_pow] at hk'
    dsimp only at hk'
    rw [h, c1] at hk'
    have m1 : aeval y₀ P = p ^ (2 * a + 1) * -((v - p * (w * c)) * w + p * (k.1 * w ^ 2)) := by linear_combination -hk'
    have m0 := mem_levelRing_of_p_pow_mul r (2 * a + 1) (m1 ▸ ev P)
    exact add_mem m (mul_mem (pow_mem (natCast_mem _ p) _) (mem_levelVector_of_eq_add_mul r (neg_mem (mul_mem hiMem m0))
      (neg_mem (mul_mem (le hiMem) (mul_mem k.2 (pow_mem hWMem 2)))) (by linear_combination -w * hi)))
theorem norm_conj_eq (wt : boundedFiberWitnesses) : StripAlgebraicBoundedness := fun _ => ⟨1, one_pos, fun p e _ _ r => ⟨fun y ⟨P, P0, h⟩ => by
  have le : r.ι.range ≤ LevelVector r := fun _ ⟨s, q⟩ => ⟨0, 0, by rw [pow_zero, one_mul, ← q]; exact iota_mem r 0 s⟩
  exact curve_valuation_ratio_cases r wt _ (P.map (Subring.inclusion le)) (Nat.lt_succ_self _) ((Polynomial.map_ne_zero_iff (Subring.inclusion_injective le)).2 P0)
    ((Polynomial.eval₂_map _ _ y).trans h), fun s j y n ⟨s₀, q⟩ d l => by
  obtain ⟨i, l', v, s', u, rfl⟩ := product_theta_system (wt2 wt) j s n
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨w, k⟩ := modular_uniform_below_budget r u (mul_mem (tau_pow_mem r (i + a + b) (a + b)) (iota_mem r _ s'))
  have t : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  rw [map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.scale2.2.2, ← up r (i + a + b)] at q
  exact (show r.τ.1 ^ a * w⁻¹.1.1 * r.ι s₀ = r.τ.1 ^ (i + a) * y by
    linear_combination r.τ.1 ^ a * w⁻¹.1.1 * q + r.τ.1 ^ (i + a) * y * t - r.τ.1 ^ (i + a) * y * w⁻¹.1.1 * k) ▸
      mul_mem (mul_mem (tau_pow_mem r _ a) w⁻¹.1.2) (iota_mem r _ _)⟩⟩

end PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts
