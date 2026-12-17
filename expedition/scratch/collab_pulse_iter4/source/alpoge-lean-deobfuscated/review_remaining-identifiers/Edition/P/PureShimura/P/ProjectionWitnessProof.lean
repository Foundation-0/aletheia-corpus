/- Reading edition
Proves the projection witness statement for definable data, choosing the constant 2n²+1
and unpacking admissibility, homogeneity, separability and regularity hypotheses.
-/

import P.PureShimura.R.RegularAutomorphismRootDecomp
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix PureShimura2.L LieModule LieAlgebra
section Relations2
variable {n : ℕ} (L : LieLattice2 n)
end Relations2
section Decomp
variable {n : ℕ} (L : LieLattice2 n)
variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Decomp
section Roots
open LieAlgebra.IsKilling
variable {n : ℕ} {L : LieLattice2 n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Roots
section MinpolyRoots
open Polynomial
variable {n : ℕ}
end MinpolyRoots
section Delta
open Polynomial
variable {n : ℕ} (δ : SquareMatrix n ℚ)
end Delta
section KernelTestBounds
variable {n : ℕ}
end KernelTestBounds
section Setup
open Polynomial
variable {n : ℕ} (L : LieLattice2 n) (δ : SquareMatrix n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))
variable {L δ 𝔱}
end Setup
section ResultantBounds
open Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end ResultantBounds
section isAdmissible
open Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end isAdmissible
section Pos
open Complex
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pos
section Pair
open PureShimura2
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pair
section FinitenessLemmas
open PureShimura2
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end FinitenessLemmas
section Maps
open PureShimura2 Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Maps
section FinitenessSection
open PureShimura2 Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end FinitenessSection
section HeightBounds4
open PureShimura2 Polynomial
variable {n : ℕ} {δ : SquareMatrix n ℚ} {N : ℕ} {A : SquareMatrix n ℤ}
end HeightBounds4
section Res
open PureShimura2 Polynomial
variable {n : ℕ} {δ : SquareMatrix n ℚ} {N : ℕ} {A : SquareMatrix n ℤ}
end Res
section AlgebraicEstimates
open PureShimura2 Polynomial
variable {n : ℕ} {δ : SquareMatrix n ℚ} {N : ℕ} {A : SquareMatrix n ℤ}
end AlgebraicEstimates
section LieLatticeRootSpaces
open PureShimura2
variable {n : ℕ} {L : LieLattice2 n} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end LieLatticeRootSpaces
section IsSpecialPoint
open PureShimura2 Polynomial
variable {n : ℕ} {L : LieLattice2 n} {δ : SquareMatrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end IsSpecialPoint
section Main
open PureShimura2 Polynomial
theorem projection_witness_holds [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] [hzPrimeBound] : PureShimura2.PadicLevelBounds.T.BoundedDenominatorStatement := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, hInvariant, hAdmissibleAux⟩, ⟨hhom, ⟨N, hNoCurve, hSumBound⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (killingMatrix2 D.L ℚ).det ≠ 0 := killing_det_ne_zero D.mem
  have hKillingDetNeZero : (killingMatrix2 D.L ℂ).det ≠ 0 := killing_det_ne_zero D.mem
  obtain ⟨hNBound, hDetAux, A, -, hA, -⟩ := hSumBound
  have hs : TaggedMatrixRank.HasLocalProductExpansion D.L δ 𝔱 := ⟨hk, hhom.1, hDetAux, hAdmissibleAux, hInvariant, hsep, hreg, hn⟩
  have hxp : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := TaggedMatrixRank.perm_apply_eq_of_fixes_torsion hAdmissibleAux hadm.2.2
  have hu : ∀ l ∈ TaggedMatrixRank.toFamily2 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, hVectorCondition, hV⟩ := TaggedMatrixRank.exists_eigenvector δ hl
    exact TaggedMatrixRank.norm_eigenvalue_eq_one_of_period hs x hxp hfix hVectorCondition hV
  have hy : TaggedMatrixRank.PointCountHypotheses D.L δ 𝔱 := ⟨hs, hKillingDetNeZero, hu⟩
  obtain ⟨r, hr0, hRBound, hRProperty⟩ := TaggedMatrixRank.upper_companion hA hNBound hsep hn hu
  have hMinpolyDegreeLe : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ TaggedMatrixRank.toFamily2 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => TaggedMatrixRank.mem_splittingSubfield_of_mem_roots μ h
  have hst : ∀ i, (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map star =
      TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i)) := by
    intro i
    rw [show (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map star =
      (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, TaggedMatrixRank.spectralProj_map_equiv hs _ (TaggedMatrixRank.lam_mem_roots i),
      TaggedMatrixRank.lam_conjIdx hy]
    rfl
  refine ⟨TaggedMatrixRank.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos hNBound hr0, TaggedMatrixRank.genericFiberMap hy D.mem⟩, fun i => ?_, ?_⟩, hMinpolyDegreeLe, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((TaggedMatrixRank.toFamily2 δ).card * (TaggedMatrixRank.toFamily2 δ).card) := by exact_mod_cast hRBound
    have hd : (TaggedMatrixRank.toFamily2 δ).card ≤ D.n := by rw [TaggedMatrixRank.card_roots_eq_natDegree2 δ hsep]; exact     hMinpolyDegreeLe
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((TaggedMatrixRank.toFamily2 δ).card * (TaggedMatrixRank.toFamily2 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨TaggedMatrixRank.spectralProj_mem_adjoin _, fun p j => ?_, fun p j => TaggedMatrixRank.spectralProj_entry_mem_subfield _ hK (TaggedMatrixRank.lam_mem_roots i) p j, fun j => TaggedMatrixRank.scaledRootVec_entry_mem_subfield _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have hCastNIntegral : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact hCastNIntegral.mul (hRProperty _ (TaggedMatrixRank.lam_mem_roots i) p j)
    · have hσ : σ (TaggedMatrixRank.lam δ i) ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ := by
        refine Finset.mem_erase.2 ⟨fun h => TaggedMatrixRank.lam_ne_one i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact TaggedMatrixRank.galois_mem_roots σ.toRingHom (TaggedMatrixRank.lam_mem_roots i)
      obtain ⟨j, hj⟩ := TaggedMatrixRank.exists_lam_eq hσ
      refine ⟨j, ?_⟩
      show (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map σ = TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ j)
      rw [TaggedMatrixRank.spectralProj_map_equiv hs σ (TaggedMatrixRank.lam_mem_roots i), ← hj]
  · intro c a ha hz
    exact TaggedMatrixRank.inducedMap (TaggedMatrixRank.R hy) D.mem (fun i => TaggedMatrixRank.conjIdx_conjIdx hy i) hst _ (fun i p j => TaggedMatrixRank.spectralProj_entry_mem_subfield _ hK (TaggedMatrixRank.lam_mem_roots i) p j) c a ha hz
  · intro χ hχ
    rw [TaggedMatrixRank.minpoly_rootSet_eq_coe_roots, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (TaggedMatrixRank.isIntegral_natCast_mul_root hA hχ)
end Main
end PureShimura2.PadicLevelBounds
