/- Reading edition
Shows that a diagonalizable rational matrix commuting with the adjoint torus has a monic
separable integer annihilating polynomial whose complex roots are bounded by the clearing
denominator.
-/

import P.PureShimura.S.SeparablePolynomialDenominatorBounds

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
open Matrix PureShimura2.L PureShimura2.LT PureShimura2.LT.A.K PureShimura2.GeometricPointStabilizers.R PureShimura2.PadicLevelBounds Polynomial
open Algebra (adjoin)
open SubdataAndModularForms (hMem8)
open GeometricPointStabilizers.SpecialPointTorsion (PolynomiallyBounded)
variable {D : Datum2} {x : Vec2 D.n ℝ} {η : SquareMatrix D.n ℚ} {V : RationalSubspace D.n}

theorem complexMatrix_natSmul {n : ℕ} (N : ℕ) (A : SquareMatrix n ℚ) : hMem8 ((N : ℚ) • A) = (N : ℂ) • hMem8 A := Matrix.ext fun _ _ => by simp [hMem8]
theorem shiftOverlap (hx : x ∈ D.X) (h : harm D.L η) (c : Commute (realMatrix η) (ad D.L ℝ x)) (u : η.det ≠ 0) : extendedDegree (hMem8 η) ∧ ∀ N : ℕ,
    IsIntegral ℤ ((N : ℚ) • η) → ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D.n ∧ aeval ((N : ℚ) • η) f = 0 ∧
      (f.map (algebraMap ℤ ℂ)).Separable ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ N := by
  obtain ⟨d, s⟩ : extendedDegree (hMem8 η) ∧ ∀ μ ∈ spectrum ℂ (hMem8 η), ‖μ‖ = 1 := GeometricPointStabilizers.SpecialPointTorsion.complex_map_eq_real_map_ofReal η ▸ first_joint_of_inputs (hodgeMetric_posDef2 (mem_periods_of_mem_domain hx)) (by
    have := congrArg realMatrix (h.killingMatrix2 (mul_nonsing_inv η u.isUnit))
    rw [ratMatrixToReal_mul, ratMatrixToReal_mul, show realMatrix (killingMatrix2 D.L ℚ) = killingMatrix2 D.L ℝ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
    rw [extendModuli, mul_neg, neg_mul, mul_assoc, mul_assoc, twistMatrix, ← ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq,
      ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * _)) this)
  refine ⟨d, fun N i => ((separable_minpoly_of_diag (complexMatrix_natSmul N η ▸ d.of_dist_le2 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _))).2 i).imp
    fun f a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun z t => ?_⟩⟩
  obtain ⟨w, hW, p, χ, q⟩ := exists_common_eigenvector ((Commute.refl (hMem8 η)).smul_left (N : ℂ)) (complexMatrix_natSmul N η ▸ a.2.2.2.2 z t)
  rw [smul_mulVec, q, smul_smul] at p
  rw [← smul_left_injective ℂ hW p, norm_mul, s χ (mem_spectrum_iff_exists_eigenvector2.2 ⟨w, hW, q⟩), mul_one, Complex.norm_natCast]

theorem main_of_bounds (hScaledBound : CentralIdempotentDecomposition) : CentralizerSeparabilityBound := by
  classical
  intro D
  obtain ⟨-, E, e1, e2, hE, hEFin⟩ := hScaledBound D
  choose y hyPos hy using fun p : E × Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 ((hEFin _ p.1.2).1 p.2.1 p.2.2)).exists_integral_multiple
  obtain ⟨c, hc⟩ := PolynomiallyBounded.le (f := fun T => (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n))
    (by repeat' first | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow)
  replace hc : ∀ T, (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ c := fun T => by
    exact_mod_cast hc T T (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)
  refine ⟨c, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := shiftOverlap hx h k u
  obtain ⟨f, f1, f2, hScale, hConstraint, hSpec⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := evalRight f1 f2 hConstraint hSpec
  refine ⟨(separable_minpoly_of_diag dg).1, (∏ p, y p).natAbs * (N ^ D.n * d), mul_pos (Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => hyPos p))
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine nu_sum_le _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, hMem8 η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [mulVec_comm_of_commute (show Commute (hMem8 η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (hMem8 η))
            (LinearMap.mulRight ℂ (hMem8 η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg hMem8 (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (hE.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((hEFin _ r').2 ε r k).symm ▸ zero_mem _) (hE.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := exists_mem_adjoin_eigen_action ((N' : ℂ) • hMem8 η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine mul16 (fun i j => ?_) (integral_projector_bound (dg.of_dist_le2 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 hConstraint (by
    rw [← complexMatrix_natSmul]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ hScale).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · obtain ⟨t, s⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem y (Finset.mem_univ (⟨ε, r⟩, i, j)))
    rw [Matrix.smul_apply, ← Int.cast_natCast, s, Int.cast_smul_eq_zsmul, mul_comm, mul_smul]
    exact hStepLe3 ((hy (⟨ε, r⟩, i, j)).zsmul t)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • hMem8 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [Transfer4.queryKey, map_apply, Matrix.smul_apply, smul_eq_mul, hMem8] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := intCast_le_one4 (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this

end PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
