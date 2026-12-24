/- Reading edition
Combines the left base supplement with a second uniform bounds hypothesis to derive the
stated conclusion in the uniform bounds framework.
-/

import P.AdditionalResults.V.ValuationControlAssignments
import P.AdditionalResults.L.LocalJacobianPowerFactorization
import P.AdditionalResults.L.LogJacobianApproximationProof
import P.AdditionalResults.L.LogJacobianTriangularFormula
set_option autoImplicit false
open DerivationHeights.Val

theorem UniformBounds2.assignInput.uniform_bound_of_left_supplement (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) : UniformBounds2.LocalMonomialFactorization := by
  intro F K _ _ _ _ _ κ _ _ z D f m m0 s s0 kl O o
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  refine UniformBounds2.assignInput.UniformLift.exists_jacobian_power_factorization (m := m) hDualDerivations hAdaptedBasisProps (fun k L _ _ _ _ _ n m D y g tb du m0 h U o ne => ?_) f s0 (fun O d π u => ?_) O o
  · obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g m0
    have v : ∀ O : ValuationSubring L, BoundContext.maxValuation2 O (fun _ : Fin 1 => 1) = 1 := fun O => (Finset.sup_const Finset.univ_nonempty _).trans (map_one _)
    obtain ⟨ζ, hz, l⟩ := DerivationHeights.LogJacobianApprox.logJacobian_approx_holds k L n D y ⟨tb, du⟩ γ m 1 (fun _ => 1) m0 (fun O u a => ((map_pow _ _ _).symm.trans_lt (h O u a.2.1 a.2.2.1 a.2.2.2)).trans_eq
      ((mul_one _).symm.trans (congrArg₂ (fun a b => O.valuation a ^ m * b) (logJacobian_eq_transpose D u).symm (v O).symm))) U o ne
    have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
    refine ⟨ζ, (logJacobian_eq_inv_prod_of_triangular ⟨tb, du⟩ hz).trans_ne (inv_ne_zero p), ?_⟩
    rw [v, map_mul, mul_pow] at l
    rwa [logJacobian_eq_inv_prod_of_triangular ⟨tb, du⟩ hz, map_pow, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (valuation_pos p) m)]
  · have : UniformBounds2.HasLogJacobianValuationBound D O (m + 1) (s * π ^ (m + 1 - (m + 1) ⌈/⌉ (m + 1))) 1 := kl O d π u
    rwa [UniformBounds2.assignInput.UniformLift.roundedProfile] at this
