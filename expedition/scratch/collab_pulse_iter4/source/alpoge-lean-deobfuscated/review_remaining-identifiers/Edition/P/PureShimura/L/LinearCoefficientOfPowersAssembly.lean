/- Reading edition
Computes the linear coefficient of a power of a power series as n+1 times the constant
term to the n times the linear coefficient, and uses it with lifted expansions to assemble
a result.
-/

import P.PureShimura.P.PowerSeriesExpansionAtGoodPoints
set_option autoImplicit false
set_option pp.maxSteps 9
noncomputable section
namespace PureShimura2.Lattice3.PowerSeriesExpansions
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : LayeredIndex m} {τ : ExponentVector T}

theorem coeff_single_pow_succ {σ : Type} (b : σ) (F : MvPowerSeries σ ℂ) (n : ℕ) : coeff (.single b 1) (F ^ (n + 1)) =
    (n + 1 : ℕ) * constantCoeff F ^ n * coeff (.single b 1) F := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coeff_single_one_mul2, ih, map_pow]; push_cast; ring
theorem statement_of_lifted_pi_expansion (intervalGrading : GoodReductionBound2) (jet_algebraic_and_equivariant_holds : expansion_coeff_algebraic_and_equivariant) (ptr : exists_lifted_point_with_pi_expansion) : SymplecticValuationCriterion := by
  intro T m V p G s g Φ x I τ A π s' θ Θ σ monoElt mp x1 dt o le isSetImage pi pb fx ofIntPair rationalMatrixQuotient hStab hσ b
  obtain ⟨c, hcSpec⟩ := monoElt.center2
  obtain ⟨lt, hPiProp, hPiCond⟩ := valuation_lt_one4 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have hEvalSpec := (jet_algebraic_and_equivariant_holds T m V p G x I τ c).1 hcSpec
  have hzMemClosed : ∀ i, m.z i ∈ T.fixedPoints m.Γ := fun i => (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = σ π / π := ⟨_, rfl⟩
  have hOmegaMem : ω ∈ V := (mem_and_algebraic_of_pow_eq_self V G.1.one_lt (by
    rw [← mul_pow_sub_one G.1.ne_zero, hω, div_pow, ← map_pow, pi, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), mul_one])).1
  have hPiMemClosure : π ∈ AlgNumbers := mem_algebraicClosure_iff.2 (.of_pow (Nat.sub_pos_of_lt G.1.one_lt) (pi ▸ (isAlgebraic_nat p).neg))
  rw [← hω]
  refine coeff_valuation_lt_one_of_frobenius_solutions V G.1 lt _ (fun b d => ⟨?_, mul_mem (inv_mem (natCast_mem _ p)) (sub_mem (hEvalSpec _ _) (mul_mem (hcSpec _) (hEvalSpec _ _)))⟩) dt _
    (fun d => sub_mem (sub_mem (ofIntPair _ _) (mul_mem (c.1.1 _) (ofIntPair _ _))) (ite_mem.2 ⟨fun _ => hOmegaMem, fun _ => zero_mem _⟩)) fun S hS => ?_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.1.ne_zero
    have m0 := mp (I b.succ) (I 0) 0
    have m1 := mp (I b.succ) (I 0) (.single d.succ 1)
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_pow, coeff_single_one_mul2, coeff_single_pow_succ, c.2.2.1, monoElt.pb.1 x, monoElt.pb.2, x1,
      coeff_linear_of_goodPoint_coordinate c _ 0, if_neg (Fin.succ_ne_zero d)] at m0 m1
    refine Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem m1 (mul_mem (pow_mem (c.1.1 (I b.succ)) n) (isSetImage _ (mem_B_of_mem_A_top (le.trans inf_le_left)
      (intCastMatrixHom m V (I b.succ)).2) (.single d.succ 1)))) (mul_mem m0 ((monoElt.fr (I 0)).1 (.single d.succ 1))))
    simp only [Matrix.smul_apply, smul_eq_mul, complexDimension2, of_apply, intCastMatrixHom]
    field_simp
    ring
  obtain ⟨y, ⟨a, ha, t, e⟩, ry, hySpec⟩ := ptr T m V p G s g Φ x I τ A π S monoElt mp x1 dt o (le.trans inf_le_left) isSetImage pi hS
  obtain ⟨t', ht⟩ := hσ a ha
  rw [← e, T.stabilizer_proj_eq_of_cond_indep, inv_smul_smul, T.stabilizer_proj_eq_of_cond_indep] at ht
  obtain ⟨u, hu⟩ : ∃ u : T.R → ℂ, ∀ f, u f = (T.ev y f - T.ev x f) / π := ⟨_, fun _ => rfl⟩
  simp only [← hu] at hySpec
  have huMem : ∀ f ∈ T.fixedPoints A, rescaleRange V (τ f) → u f ∈ V := fun f h i => sub_add_cancel (u f) _ ▸ add_mem (mem_of_valuation_lt_one2 (hySpec f h i))
    (sum_mem fun d _ => mul_mem (i _) (hS d).1)
  have hOneLeZ2 : ∀ i, m.z i ∈ T.fixedPoints A := fun i a k => hzMemClosed i a (le k).1
  have hzCond : ∀ i, rescaleRange V (τ (m.z i)) := fun i => isSetImage _ (mem_B_of_mem_A_top (le.trans inf_le_left) (intCastMatrixHom m V i).2)
  have hThetaMem : ∀ i, Θ (m.z i) ∈ T.fixedPoints A := fun i a k => automorph_fixed_of_conjugate_fixed intervalGrading pb (hzMemClosed i _ (le k).2)
  have hValLtOne : ∀ i, V.valuation (σ (u (m.z i)) - u (m.z i)) < 1 := fun i => by
    simpa only [pow_one] using rationalMatrixQuotient _ (huMem _ (hOneLeZ2 i) (hzCond i)) (mem_algebraicClosure_iff.1 (hu _ ▸ div_mem (sub_mem (ry i) (hcSpec i)) hPiMemClosure))
  have sV : ∀ i, σ (u (m.z i)) ∈ V := fun i => sub_add_cancel (σ (u (m.z i))) _ ▸ add_mem (mem_of_valuation_lt_one2 (hValLtOne i)) (huMem _ (hOneLeZ2 i) (hzCond i))
  have hRelations := fun i => huMem _ (hThetaMem i) (ofIntPair i)
  have hTwistedEq : ∀ i, σ t.1 * (T.ev x (m.z i) + ω * π * σ (u (m.z i))) * s'.1 = t' * t.1 * (T.ev x (m.z i) + π * u (Θ (m.z i))) := fun i => by
    have a1 : T.ev (t • y) (m.z i) = _ := m.hOneLeZ2 i t y
    have a2 : T.ev (t • θ • y) (m.z i) = _ := m.hOneLeZ2 i t _
    have a3 : T.ev (s' • θ • y) (m.z i) = _ := m.hOneLeZ2 i s' _
    have := ht i
    rw [a1, a2, map_mul, pow_one] at this
    rw [hω, div_mul_cancel₀ _ hPiProp, ← map_mul, hu, hu, mul_div_cancel₀ _ hPiProp, mul_div_cancel₀ _ hPiProp, map_sub, hStab, pb x, fx,
      add_sub_cancel, add_sub_cancel, this, pb, a3]
    ring
  have hEqFirst := hTwistedEq (I 0)
  have hEqSucc := hTwistedEq (I b.succ)
  have e0 := hySpec _ (hOneLeZ2 (I 0)) (hzCond _)
  have hBoundSucc := hySpec _ (hOneLeZ2 (I b.succ)) (hzCond _)
  simp only [coeff_linear_of_goodPoint_coordinate c, Fin.succ_ne_zero, Fin.succ_inj, if_false, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, sub_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e0 hBoundSucc
  have hcSucc := c.1.1 (I b.succ)
  refine Eq.trans_lt (congrArg _ ?_) (V.valuation.map_add_lt (V.valuation.map_sub_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt
    (valuation_mul_lt_one_of_lt_of_mem (hySpec _ (hThetaMem (I 0)) (ofIntPair _)) hcSucc) (hySpec _ (hThetaMem (I b.succ)) (ofIntPair _))) (valuation_mul_lt_one_of_lt_of_mem (V.valuation.map_add_lt (hValLtOne (I b.succ)) hBoundSucc) hOmegaMem))
    (valuation_mul_lt_one_of_lt_of_mem (V.valuation.map_add_lt (hValLtOne (I 0)) e0) (mul_mem hcSucc hOmegaMem))) (valuation_mul_lt_one_of_lt_of_mem hPiCond (mul_mem hOmegaMem (sub_mem
      (mul_mem (sV (I b.succ)) (hRelations (I 0))) (mul_mem (sV (I 0)) (hRelations (I b.succ)))))))
  simp only [dotProduct, complexDimension2, of_apply, sub_mul _ _ (S _), Finset.sum_sub_distrib, mul_assoc (T.ev x _), ← Finset.mul_sum, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ((map_ne_zero σ).2 t.ne_zero) s'.ne_zero) hPiProp) ?_
  rw [x1] at hEqFirst
  linear_combination (T.ev x (m.z (I b.succ)) + π * u (Θ (m.z (I b.succ)))) * hEqFirst - (1 + π * u (Θ (m.z (I 0)))) * hEqSucc

end PureShimura2.Lattice3.PowerSeriesExpansions
