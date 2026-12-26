/- Reading edition
Use the zero-free region and Frobenius prime estimates to bound the kernel level
for each scheme. The rank construction supplies a scheme realizing this bound.
-/

import P.SpecialSubvarieties.A.AnalyticInputObligationDischarge

theorem FinitenessBranchBridge.scheme_bound_of_zeta_and_frobenius (h : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds) (S : PureShimura2.Scheme2) : PureShimura2.uniformKernelLevelBound S := FinitenessBranchBridge.uniform_kernel_level_bound ⟨h.zeroFreeRegion, h.ch⟩ S
theorem FinitenessBranchBridge.exists_scheme_bound_of_zeta_and_frobenius (h : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds) : ∃ S, PureShimura2.uniformKernelLevelBound S :=
  Nonempty.elim (FinitenessBranchBridge.rank_structure ⟨h.zeroFreeRegion, h.ch⟩) fun S => ⟨S, FinitenessBranchBridge.scheme_bound_of_zeta_and_frobenius h S⟩
