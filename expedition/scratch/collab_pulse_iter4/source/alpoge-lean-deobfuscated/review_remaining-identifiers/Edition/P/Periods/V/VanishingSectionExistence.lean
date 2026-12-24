/- Reading edition
Constructs a nonzero lattice section of even level vanishing on scaled translates of a
proper rational subspace span, modulo torsion.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.R.RationalSymplecticProjectionKernel
import P.Periods.L.LevelTwoThetaSections
import P.Periods.S.SymplecticProjectionSectionProduct

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem

theorem vanishing_section_exists : VanishingSectionExists := by
  intro g k Γ X U ν top hParam hU
  obtain ⟨e, he, hW⟩ := exists_symplectic_projection_onto X.siegelProof _ hU
  obtain ⟨⟨δ, δ₀, hδ⟩, u, hu, hVanish⟩ := VanishingSectionExists.exists_rat_linear_of_rat_on_lattice he top hW
  obtain ⟨F₁, F₂, h₁, h₂, z₁, n₁, n₂⟩ := VanishingSectionExists.exists_bounded_witnesses X.siegelProof (y := withTensor u) fun l hl =>
    hu (mem_intLattice_iff.2 ⟨l, withTensor_injective (by rw [hl, withTensor_ofIntPair])⟩)
  have int : ∀ m, ∃ m₁ m₂, (δ : ℝ) • (localShiftPoint m - e (localShiftPoint m)) = localShiftPoint m₁ ∧ (δ : ℝ) • e (localShiftPoint m) = localShiftPoint m₂ := fun m => by
    obtain ⟨m', hm'⟩ := hδ m
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hm'
    refine ⟨(δ : ℤ) • m + (-1 : ℤ) • m', m', ?_, hm'⟩
    rw [PiIExponential.latticePoint_add, PiIExponential.latticePoint_zsmul, PiIExponential.latticePoint_zsmul, ← hm', smul_sub]
    push_cast
    module
  have c₀ : ν * δ ≠ 0 := mul_ne_zero hParam δ₀
  have parts : ∀ l ∈ X.lattice, (∃ m, ((ν * δ : ℕ) : ℝ) • (withTensor l - e (withTensor l)) = localShiftPoint m) ∧
      ∃ m, ((ν * δ : ℕ) : ℝ) • e (withTensor l) = localShiftPoint m := by
    intro l hl
    obtain ⟨m, rfl⟩ := mem_intLattice_iff.1 (X.le hl)
    obtain ⟨m₁, m₂, hm₁, hm₂⟩ := int m
    rw [withTensor_ofIntPair]
    refine ⟨⟨(ν : ℤ) • m₁, ?_⟩, (ν : ℤ) • m₂, ?_⟩
    · rw [PiIExponential.latticePoint_zsmul, ← hm₁, Nat.cast_mul, mul_smul, Int.cast_natCast]
    · rw [PiIExponential.latticePoint_zsmul, ← hm₂, Nat.cast_mul, mul_smul, Int.cast_natCast]
  refine ⟨2 * (ν * δ), mul_ne_zero two_ne_zero c₀, even_two_mul _,
    fun x => F₁ (((ν * δ : ℕ) : ℝ) • (x - e x)) * F₂ (((ν * δ : ℕ) : ℝ) • e x), fun h0 => ?_,
    VanishingSectionExists.isLatticeSection_product X.siegelProof he _ h₁ h₂ parts, fun x v hvMem hx => ?_⟩
  · have hNuDeltaNe : ((ν * δ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c₀
    have := congrFun h0 (((ν * δ : ℕ) : ℝ)⁻¹ • withTensor u)
    simp only [map_smul, hVanish, smul_zero, sub_zero, smul_inv_smul₀ hNuDeltaNe, Pi.zero_apply] at this
    exact mul_ne_zero n₁ n₂ this
  · obtain ⟨l, hl, hl'⟩ := PeriodLatticeRealization.ArithmeticThetaSystem.mem_periodLattice_iff5.1 hx
    obtain ⟨m₀, rfl⟩ := mem_intLattice_iff.1 (X.le hl)
    obtain ⟨m₁, -, hm₁, -⟩ := int m₀
    have ev : e v = v := (hW v).2 hvMem
    have key : ((ν * δ : ℕ) : ℝ) • (x - e x) = localShiftPoint m₁ := by
      rw [← hm₁, ← withTensor_ofIntPair, hl', map_sub, map_nsmul, ev, ← Nat.cast_smul_eq_nsmul ℝ ν x,
        ← Nat.cast_smul_eq_nsmul ℝ ν (e x), Nat.cast_mul]
      module
    have z := congrFun (h₁.2 _ (ofIntPair_mem_intLattice m₁)) 0
    simp only [translateWitt, withTensor_ofIntPair, zero_add, z₁] at z
    show F₁ _ * F₂ _ = 0
    rw [key, (mul_eq_zero.1 z).resolve_left (PiIExponential.ex_ne_zero _), zero_mul]

end PeriodLatticeRealization.ConcreteEstimates
