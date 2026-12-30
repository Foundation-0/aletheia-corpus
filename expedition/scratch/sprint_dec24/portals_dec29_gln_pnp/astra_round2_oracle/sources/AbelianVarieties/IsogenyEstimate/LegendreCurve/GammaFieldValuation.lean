import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionValues
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.C.PairConditionAndIsogenyProducts

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.V.VeluTranslates

noncomputable section

variable {Om : Type} [Field Om] [DecidableEq Om]

theorem gam_eq (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    V.gam l C = l * ∏ T ∈ (cstar_finite l C).toFinset, (l / xc T ^ 2) := by
  rw [V.gam, finprod_mem_eq_finite_toFinset_prod _ (cstar_finite l C)]

theorem dn_eq (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    KernelXPolynomial l C = ∏ T ∈ (cstar_finite l C).toFinset, (X - Polynomial.C (xc T)) := by
  rw [KernelXPolynomial, finprod_mem_eq_finite_toFinset_prod _ (cstar_finite l C)]

theorem dn_coeff0 (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (KernelXPolynomial l C).coeff 0 = ∏ T ∈ (cstar_finite l C).toFinset, (-xc T) := by
  rw [coeff_zero_eq_eval_zero, dn_eq, eval_prod]
  simp

theorem gam_closed (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    V.gam l C = l * (l ^ (cstar_finite l C).toFinset.card / ((KernelXPolynomial l C).coeff 0) ^ 2) := by
  rw [gam_eq, dn_coeff0, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [neg_sq]

omit [DecidableEq Om] in
theorem addValuation_map_prod {ι : Type} (w : AddValuation Om (WithTop ℤ)) (s : Finset ι) (g : ι → Om) :
    w (∏ i ∈ s, g i) = ∑ i ∈ s, w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

end

end IsogenyEstimate.C.PairConditionAndIsogenyProducts

namespace IsogenyEstimate.C

open Polynomial IsogenyEstimate.V.VeluTranslates IsogenyEstimate.C.PairConditionAndIsogenyProducts

theorem C6b_holds : C6b := by
  intro Om _ _ _ l _ _ C _ _ K0 hl hco
  rw [gam_closed]
  exact K0.mul_mem hl (K0.div_mem (K0.pow_mem hl _) (K0.pow_mem (hco 0) _))

theorem C6c_holds : C6c := by
  intro Om _ _ _ w l _ _ C _ hx
  rw [gam_eq, ord_eq, AddValuation.map_mul, addValuation_map_prod]
  have key : ∀ T ∈ (cstar_finite l C).toFinset, w (l / xc T ^ 2) = w l := by
    intro T hT
    have h0 : w (xc T) = 0 := hx T (by simpa using hT)
    rw [AddValuation.map_div, AddValuation.map_pow, h0, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, add_smul, one_smul, add_comm]

end IsogenyEstimate.C
