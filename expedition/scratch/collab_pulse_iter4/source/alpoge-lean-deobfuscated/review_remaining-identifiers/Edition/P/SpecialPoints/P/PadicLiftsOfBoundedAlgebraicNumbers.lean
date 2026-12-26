/- Reading edition
Shows that an algebraic number of bounded height lies in a p-adic image and local integer
ring for all primes beyond an explicit Ackermann bound that fix it.
-/

import P.SpecialPoints.A.AlgebraicNumberBoundStatements
import P.PureShimura.P.PAdicTorusApproximationByIsogenies
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.A.AckermannIterateAndEquivalence

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction.CoordPolynomial
open PureShimuraBounds2 PureShimuraBounds2.AlgebraicHeight PureShimura2 PureShimura2.LatticeModel PureShimura2.LatticeModel.B Polynomial IsLocalRing

theorem padic_point_of_large_prime (R : ℕ) (a : ℂ) (b : ScaleAtLeast65536 R) (h : flagWeightsSatisfy R a) : ∃ c ≤ A 9 R, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p)
    (ι : ℚ_[p] →+* ℂ), c < p → (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have r' : ∀ j, 2 ≤ scale2^[j] R := fun j => t.trans (ground_le_iterated_scale j R)
  have it : ∀ m k, scale2^[m] (scale2^[k] R) = scale2^[m + k] R := fun m k => (Function.iterate_add_apply _ _ _ _).symm
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = R.factorial := ⟨_, rfl⟩
  have d0 : d ≠ 0 := by rw [hd]; exact_mod_cast (Nat.factorial_pos R).ne'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  have hThetaEq : θ = (R.factorial : ℂ) * a := by rw [hθ, zsmul_eq_mul, hd, Int.cast_natCast]
  have i : IsIntegral ℤ θ := hThetaEq ▸ (PureShimuraBounds2.K.EqualityExpansion.algebraic_height_properties R a h).2.2.2.2.1
  have h1 : flagWeightsSatisfy (scale2^[5] R) θ := by
    have := bounded_mul6 (of_int_cast_abs_le (K := ℂ) (c := (R.factorial : ℤ)) (R := scale2^[1] R) (by simpa using factorial_le_tensorPow R)
      (one_le_two.trans (r' 1))) (PureShimuraBounds2.AlgebraicHeight.alg_bound_mono h (ground_le_iterated_scale 1 R)) (r' 1)
    rw [it, Int.cast_natCast, ← hThetaEq] at this
    exact this
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : ∀ (V : ValuationSubring ℂ) (p : ℕ), p.Prime → scale2^[13] R < p → V.valuation (p : ℂ) < 1 →
      (aeval θ (derivative (minpoly ℤ θ)))⁻¹ ∈ V := by
    intro V p hp c hC
    classical
    have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ θ))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t', v', rfl⟩ := Multiset.mem_map.1 u
    have h2 : flagWeightsSatisfy (scale2^[5] R) t' := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v')))⟩
    have h3 := bounded_add4 (PureShimuraBounds2.AlgebraicHeight.alg_bound_mono h1 (ground_le_iterated_scale 4 _)) (bounded_mul6 (of_int_cast_abs_le (K := ℂ) (c := -1) (by simpa using one_le_two.trans (r' 5))
      (one_le_two.trans (r' 5))) h2 (r' 5)) ((r' 5).trans (ground_le_iterated_scale 4 _))
    rw [it, it, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (PureShimuraBounds2.K.EqualityExpansion.algebraic_height_properties _ _ (PureShimuraBounds2.K.EqualityExpansion.bounded_inv h3)).2.2.2.2.2.1 p hp c V hC
  refine ⟨scale2^[13] R, (iterate_le_A_one_of_large b).trans (monotone_A (by norm_num) R), fun p _ e ι l n s => ?_⟩
  have hp : p.Prime := Fact.out
  have fl : R.factorial < p := ((factorial_le_tensorPow R).trans (ground_le_iterated_scale 12 (scale2 R))).trans_lt l
  have dl : d.natAbs < p := by rw [hd, Int.natAbs_natCast]; exact fl
  have hValPLt : e.w.V.valuation (p : ℂ) < 1 := (valuation_lt_one_iff7 e (p : ℂ)).1 (by rw [← map_natCast ι p, n]; exact Padic.norm_p_lt_one)
  have bV := bi e.w.V p hp l hValPLt
  clear bi
  have hMinpoly := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at hMinpoly f1 bV
  have hIntegralMem : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := hIntegralMem θ i
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.hMemIff14 _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← valuation_lt_one_iff7]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have hAevalZero : aeval θ f = 0 := Subtype.ext ((ev f).trans hMinpoly)
  have g1 : IsUnit (aeval θ (derivative f)) :=
    IsUnit.of_mul_eq_one ⟨_, bV⟩ (Subtype.ext (by rw [MulMemClass.coe_mul, ev, OneMemClass.coe_one]; exact mul_inv_cancel₀ f1))
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := residue_frobenius_pow e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, hZRoot, hZClose, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, hAevalZero, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans hAevalZero)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [hZRoot, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (hZClose.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.hMemIff14 _).2 (by rw [← x, n, norm_div, padicNorm_int_eq_one_of_lt d0 dl, div_one]; exact z.2)⟩

theorem local_integrality_holds : UniformBoundedAlgebraicWitness := fun R a b h => padic_point_of_large_prime R a b h

end PureShimuraBounds2.QuantitativeReduction.CoordPolynomial
