/- Reading edition
Shows lattice sections and theta coordinates are sections of the right weight, and that
finite families factor through the period map as a cone up to nonzero scalars.
-/

import P.Periods.B.BoundedHeightTorsionSequence
import P.Periods.E.EvenThetaLevelProjectiveImmersion
import P.Periods.A.ArithmeticThetaSystemsAndHeightGrowth

namespace PeriodLatticeRealization.ConcreteEstimates.HeightComparison3

open Transcendence.K Matrix

open private exists_compact_theta_representatives from P.Periods.B.BoundedHeightTorsionSequence
open private differentiable_theta_level from P.Periods.E.EvenThetaLevelProjectiveImmersion

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem isSection_of_lattice_section (X : ArithmeticThetaSystem g k Γ) {q : ℕ} {F : V (Fin g) → ℂ}
    (h : IsLatticeSection X.Ω X.lattice q F) : PeriodLatticeRealization.IsWeightedAutomorphic k X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  have mem : ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) ∈ Torsion5.intLattice (Fin g) := by
    simp only [Torsion5.intLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun i => ⟨l.1 i, by simp⟩, fun i => ⟨l.2 i, by simp⟩⟩
  convert h.2 _ (X.exponent _ mem) using 2
  ext i <;> simp [Torsion5.withTensor, localShiftPoint]

private theorem isSection_theta_coordinate {Ω : Matrix (Fin g) (Fin g) ℂ} {N M : ℕ} (hPos22 : CellAssignment Ω) (hN : Even N)
    (b : LayeredIndex (Fin g) N) : PeriodLatticeRealization.IsWeightedAutomorphic M Ω (N ^ 2) fun a => scaledTranslatedThetaChar N Ω a b := by
  refine ⟨⟨fun z => thetaLevel N Ω z b, differentiable_pi.1 (differentiable_theta_level hPos22 N) b, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · beta_reduce
    rw [congrFun (hPos22.shifted_eq_exp_smul N a) b, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  · have e1 : (M : ℝ) • localShiftPoint l = localShiftPoint ((M : ℤ) • l) := by
      ext i <;> simp [localShiftPoint]
    rw [translateWitt, e1, congrFun (hPos22.thetaTorsion_add_lattice hN a _) b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← PiIExponential.ex_add,
      sym_swap]
    push_cast
    rw [show ((N : ℂ) ^ 2 * -(sym a (localShiftPoint ((M : ℤ) • l)) : ℂ) + (N : ℂ) ^ 2 * (sym a (localShiftPoint ((M : ℤ) • l)) : ℂ)) = 0 by
      ring, PiIExponential.ex_zero, one_mul]

theorem exists_cone_of_sections {Ω : Matrix (Fin g) (Fin g) ℂ} {ι : Type} [Fintype ι] {N M : ℕ} (hPos22 : CellAssignment Ω) (hN : Even N)
    (N₀ : N ≠ 0) (M₀ : M ≠ 0) {P : ι → V (Fin g) → ℂ} (hP : ∀ l, PeriodLatticeRealization.IsWeightedAutomorphic M Ω (N ^ 2) (P l)) :
    ∃ φ : (Fin g → ℂ) → ι ⊕ LayeredIndex (Fin g) N → ℂ, Cone Set.univ φ ∧
      ∀ a, ∃ e : ℂ, e ≠ 0 ∧ ∀ l, P l a = e * φ (remaining_condition Ω a) (.inl l) := by
  obtain ⟨R, hR⟩ := hPos22.exists_differential_equiv_rat
  have E := theta_level_projective_immersion hPos22 hN N₀
  choose f hf e using fun l => (hP l).holomorphic
  let φ : (Fin g → ℂ) → ι ⊕ LayeredIndex (Fin g) N → ℂ := fun z => Sum.elim (f · z) (thetaLevel N Ω z)
  have fac (l a) : P l a = ex ((N : ℂ) ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) * φ (remaining_condition Ω a) (.inl l) := by
    rw [e]
    push_cast
    rfl
  let ψ : ι ⊕ LayeredIndex (Fin g) N → V (Fin g) → ℂ := fun j a => Sum.elim (P · a) (scaledTranslatedThetaChar N Ω a) j
  have value (a) : (ψ · a) = ex ((N : ℂ) ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) • φ (R a) := funext fun j => by
    rw [hR]
    cases j with
    | inl l => exact fac l a
    | inr b => exact congrFun (hPos22.shifted_eq_exp_smul N a) b
  have hPhiDiff : Differentiable ℂ φ := differentiable_pi.2 fun j => by
    cases j with
    | inl l => exact hf l
    | inr b => exact differentiable_pi.1 E.differentiable b
  let W : (ι ⊕ LayeredIndex (Fin g) N → ℂ) →L[ℂ] (LayeredIndex (Fin g) N → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : thetaLevel N Ω = W ∘ φ := rfl
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, φ z = c • φ w := by
    have hψ (j) : PeriodLatticeRealization.IsWeightedAutomorphic M Ω (N ^ 2) (ψ j) := by
      cases j with
      | inl l => exact hP l
      | inr b => exact isSection_theta_coordinate hPos22 hN b
    obtain ⟨C, hC, cover⟩ := exists_compact_theta_representatives hPos22 E M₀ hψ
    refine ⟨_, hC.image R.continuous, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective z
    obtain ⟨a, ha, c, hc⟩ := cover x
    rw [value, value, ← eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _), smul_smul, smul_smul] at hc
    exact ⟨_, ⟨a, ha, rfl⟩, _, hc⟩
  refine ⟨φ, ⟨isOpen_univ, isPreconnected_univ, analyticOnNhd_of_differentiableOn2 isOpen_univ hPhiDiff.differentiableOn,
    fun z _ o => E.ne_zero z (by rw [comp, Function.comp_apply, o, map_zero]), compact,
    fun z _ t c ht => E.hNondegenerate16 z t c (by
      rw [comp, (W.hasFDerivAt.comp z (hPhiDiff z).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ht, map_smul,
        Function.comp_apply])⟩, fun a => ⟨_, PiIExponential.ex_ne_zero _, fun l => fac l a⟩⟩

end PeriodLatticeRealization.ConcreteEstimates.HeightComparison3
