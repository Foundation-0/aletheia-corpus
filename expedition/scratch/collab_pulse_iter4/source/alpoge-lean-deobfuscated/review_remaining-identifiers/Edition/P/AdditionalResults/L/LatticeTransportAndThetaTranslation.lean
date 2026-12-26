/- Reading edition
Shows that real linear equivalences transport the standard lattice to full lattices,
establishes continuous theta translation factors, and transports quadratic addition laws
under complex automorphisms.
-/

import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}

theorem exists_shift_of_mem_lattice {a : V (Fin g)} (h : a ∈ standardLattice2 g) : ∃ l, localShiftPoint l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, PiIExponential.latticePoint_zero⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, PiIExponential.latticePoint_add l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [localShiftPoint]⟩

theorem is_lattice_map_linear_equiv (A : V (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    IsFullLattice2 ((standardLattice2 g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := exists_shift_of_mem_lattice ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i => k _ (((norm_le_pi_norm (localShiftPoint l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i => k _ (((norm_le_pi_norm (localShiftPoint l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, hfNeZero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := linearMap_eq_zero_of_lattice (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact hfNeZero (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem exists_continuous_theta_multiplier (h : CellAssignment Ω) {l : V (Fin g)} (hl : l ∈ standardLattice2 g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, thetaLevel 4 Ω (z + remaining_condition Ω l) = c z • thetaLevel 4 Ω z := by
  obtain ⟨l, rfl⟩ := exists_shift_of_mem_lattice hl
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  refine ⟨fun z => (ex (((4 : ℕ) : ℂ) ^ 2 * (hcLe2 (P.symm z + localShiftPoint l).1 ⬝ᵥ P (P.symm z + localShiftPoint l))))⁻¹ *
    (ex (((4 : ℕ) : ℂ) ^ 2 * sym (P.symm z) (localShiftPoint l)) *
      ex (((4 : ℕ) : ℂ) ^ 2 * (hcLe2 (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := differentiable_ex.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => ex_ne_zero2 _) ?_ <;>
      simp only [sym, hcLe2, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.thetaTorsion_add_lattice (m := 4) (by decide) a l
    rw [h.shifted_eq_exp_smul, h.shifted_eq_exp_smul, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (ex_ne_zero2 _)]

theorem addition_law_map_complex_aut {T J : Type} [AddCommGroup T] {x : T → J → ℂ} (h : HasBihomogeneousAdditionLaw 2 x) (σ : RingAut ℂ) :
    HasBihomogeneousAdditionLaw 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end ThetaArithmetic.T
