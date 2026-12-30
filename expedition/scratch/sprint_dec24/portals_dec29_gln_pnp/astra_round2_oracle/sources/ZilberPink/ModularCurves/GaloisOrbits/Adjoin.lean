import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.LemmaStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G

open Polynomial

theorem SqrtAdjP_holds : ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators.SqrtAdjP := by
  intro F hF r hr
  have := hF
  set E : IntermediateField F ℂ := IntermediateField.adjoin F {r} with hE
  have hint : IsIntegral F r := by
    refine ⟨X ^ 2 - C (⟨r ^ 2, hr⟩ : F), monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hint
  have hdeg : Module.finrank F E ≤ 2 := by
    rw [hE, IntermediateField.adjoin.finrank hint]
    have h1 := minpoly.degree_le_of_ne_zero (A := F) (x := r) (p := X ^ 2 - C (⟨r ^ 2, hr⟩ : F))
      (X_pow_sub_C_ne_zero (by norm_num) _) (by simp)
    rw [degree_X_pow_sub_C (by norm_num)] at h1
    exact natDegree_le_iff_degree_le.mpr (by exact_mod_cast h1)
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  have htow : Module.finrank ℚ F * Module.finrank F E = Module.finrank ℚ E :=
    Module.finrank_mul_finrank ℚ F E
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (IntermediateField.mem_restrictScalars ℚ).mpr (E.algebraMap_mem ⟨x, hx⟩)
  · exact (IntermediateField.mem_restrictScalars ℚ).mpr (IntermediateField.mem_adjoin_simple_self F r)
  · exact (inferInstance : FiniteDimensional ℚ E)
  · show Module.finrank ℚ E ≤ 2 * Module.finrank ℚ F
    rw [← htow]
    nlinarith [Nat.zero_le (Module.finrank ℚ F)]

end ZilberPinkModularCurves.G
