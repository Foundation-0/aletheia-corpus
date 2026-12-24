/- Reading edition
Combines Kähler identities with a characterization of harmonic elements to prove that the
space of harmonic elements is finite dimensional.
-/

import P.Varieties.H.HodgePackageHarmonicTheory
import P.Varieties.C.CompletionWeakHarmonicApproximation
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace
namespace ProjectiveVarieties2.OperatorModel

theorem harmonic_finite_dim_of_kaehler : KaehlerIdentities → HarmonicCharacterization → HarmonicFiniteDim := by
  intro hSpec sl S _ _ P hP
  obtain ⟨k, e1, e2, -, -, -, -, -, -, -, -, -, -, -, -, -, nn⟩ := hSpec S P hP.1
  have st := (sl S P hP).1
  obtain ⟨J, hJSpec⟩ := hP.2
  have ad : ∀ u v, ⟪P.d u, v⟫_ℂ = ⟪u, P.d' v⟫_ℂ := fun u v => by
    rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, k.adj u v, k.adjoints u v]
  have hAdjointSymm : ∀ u v, ⟪P.d' u, v⟫_ℂ = ⟪u, P.d v⟫_ℂ := fun u v => by rw [← inner_conj_symm, ← ad v u, inner_conj_symm]
  obtain ⟨n, A, R, hA, hR, e⟩ := (hJSpec.homotopy (1 / 4) (by norm_num)).exists
  obtain ⟨m, F, hF⟩ := hJSpec.compact n (1 / 4) (by norm_num)
  refine harmonicBase.weak_kernel_basis_and_approximation (P.d + P.d') (fun u v => ?_) P.harmonicSubspace (fun u => (st u).2.2.2) (fun u hu => ?_) F fun s =>
    harmonicBase.norm_le_of_homotopy_estimate ad hA hR (e s) (hF s) (nn s).1 (norm_nonneg _) (norm_nonneg _)
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, ad, hAdjointSymm, add_comm]
  · obtain ⟨s, s1, s2⟩ := (st u).1.1 hu
    have := ((s2 P.delPart (by simp)).add (s2 P.halfDifferentialMinusCommutator (by simp))).add ((s2 P.dMinusAdjoint (by simp)).add (s2 P.dPlusAdjoint (by simp)))
    rw [add_zero, add_zero] at this
    refine ⟨s, s1, this.congr fun j => ?_⟩
    exact (congrArg₂ (· + ·) (LinearMap.congr_fun e1 (s j)) (LinearMap.congr_fun e2 (s j))).symm

end ProjectiveVarieties2.OperatorModel
