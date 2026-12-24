/- Reading edition
Expresses repeated diagonal blocks as a Kronecker product and uses reindexed submatrices
to transport the given Siegel data to finite powers.
-/

import P.AdditionalResults.I.IsogenousRepresentationModularity
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.PureShimura.K.KroneckerAmplificationOfSiegelData

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.SiegelDataPowers
open Matrix
open scoped Kronecker
open Siegel2.ThetaAndLieBounds (ComplexSubfield)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem block_diagonal_eq_kronecker_one {R : Type} [CommRing R] {m n : Type} (A : Matrix m n R) :
    blockDiagonal (fun _ : κ => A) = A ⊗ₖ (1 : Matrix κ κ R) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [blockDiagonal_apply, one_apply, mul_ite]

theorem reindex_eq_block_diagonal_submatrix {R : Type} [CommRing R] {μ m : Type} [Fintype μ] [DecidableEq μ] [Fintype m] [DecidableEq m]
    (e : μ ≃ m × κ) (A : Matrix m m R) : PureShimura2.HasPermutationExpansion.tensorEmbed e R A = (blockDiagonal fun _ : κ => A).submatrix e e := by
  rw [PureShimura2.HasPermutationExpansion.generatorPencil_eq_kronecker_submatrix, block_diagonal_eq_kronecker_one]

theorem mul_submatrix_cols {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (c : o → n) : X * Y.submatrix id c = (X * Y).submatrix id c := submatrix_mul_equiv X Y id (Equiv.refl m) c

theorem submatrix_rows_mul {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) : X.submatrix r id * Y = (X * Y).submatrix r id := submatrix_mul_equiv X Y r (Equiv.refl m) id

theorem submatrix_rows_mul_submatrix_cols {R : Type} [Semiring R] {l m n o p : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) (c : p → n) : X.submatrix r id * Y.submatrix id c = (X * Y).submatrix r c :=
  submatrix_mul_equiv X Y r (Equiv.refl m) c

theorem cast_block_diagonal_submatrix {R : Type} [Ring R] {n o : Type} (a : Matrix ι n ℤ) (c : o → n × κ) :
    intMatrixCast4 R ((blockDiagonal fun _ : κ => a).submatrix id c) = (blockDiagonal fun _ : κ => intMatrixCast4 R a).submatrix id c := by
  ext; simp only [intMatrixCast4, map_apply, submatrix_apply, blockDiagonal_apply, id]; split_ifs <;> simp

theorem pow (k : ComplexSubfield) (L : LatticeRepresentationData (FixingAutomorphisms k) ι) (hm : HasSiegelModel k L) : HasSiegelModel k (L.pow κ) := by
  obtain ⟨h, τ, E, φ, hh, hs, hE, hPhiProp, hj, hρ⟩ := hm
  let ε : Fin (4 * card (ι × κ)) ≃ Fin h × κ :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hh, mul_assoc])
  obtain ⟨hs', hcx⟩ := PureShimura2.HasPermutationExpansion.tensor_embed_mem_siegel ε hs
  refine ⟨_, PureShimura2.HasPermutationExpansion.tensorEmbed ε ℂ τ, blockDiagonal fun _ : κ => E,
    fun i => (blockDiagonal fun _ : κ => φ i).submatrix id (PureShimura2.HasPermutationExpansion.hIdem4 ε), rfl, hs', ?_, ?_, ?_, ?_⟩
  · rw [blockDiagonal_transpose]; simp only [hE]; exact blockDiagonal_neg _
  · rw [← PureShimura2.HasPermutationExpansion.tensor_embed_symplectic_form ε ℚ, ← hPhiProp, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reindex_eq_block_diagonal_submatrix, cast_block_diagonal_submatrix, transpose_submatrix, blockDiagonal_transpose, submatrix_rows_mul, submatrix_rows_mul_submatrix_cols]
    simp only [blockDiagonal_mul]
  · intro i
    have hp : (L.pow κ).j = blockDiagonal fun _ : κ => L.j := rfl
    dsimp only; rw [hp]
    rw [hcx, reindex_eq_block_diagonal_submatrix, cast_block_diagonal_submatrix, Matrix.mul_neg, submatrix_mul_equiv, mul_submatrix_cols]
    simp only [← blockDiagonal_mul]
    have hk : (fun _ : κ => L.j * intMatrixCast4 ℝ (φ i)) = -(fun _ : κ => intMatrixCast4 ℝ (φ i) * Siegel2.hcLe2 τ) :=
      funext fun _ => by rw [← hj i, Matrix.mul_neg]; rfl
    rw [hk, blockDiagonal_neg]; rfl
  · intro σ
    obtain ⟨u, ⟨u', hM, hr⟩, hu⟩ := hρ σ
    refine ⟨PureShimura2.HasPermutationExpansion.tensorEmbed (PureShimura2.HasPermutationExpansion.hIdem4 ε) ProfiniteIntegers u, ⟨fun N => PureShimura2.HasPermutationExpansion.tensorEmbed (PureShimura2.HasPermutationExpansion.hIdem4 ε) ℤ (u' N),
      PureShimura2.HasPermutationExpansion.galois_compatible_tensor_embed ε Siegel2.complex_structure_properties hM, fun N => ?_⟩, fun i => ?_⟩
    · show (PureShimura2.HasPermutationExpansion.tensorEmbed _ ProfiniteIntegers u).map (fun x : ProfiniteIntegers => x.1 N) = (PureShimura2.HasPermutationExpansion.tensorEmbed _ ℤ (u' N)).map (Int.cast : ℤ → ZMod (N : ℕ))
      rw [PureShimura2.HasPermutationExpansion.tensor_embed_map (PureShimura2.HasPermutationExpansion.hIdem4 ε) (fun x : ProfiniteIntegers => x.1 N) rfl u, PureShimura2.HasPermutationExpansion.tensor_embed_map (PureShimura2.HasPermutationExpansion.hIdem4 ε) _ Int.cast_zero (u' N)]
      exact congrArg (PureShimura2.HasPermutationExpansion.tensorEmbed (PureShimura2.HasPermutationExpansion.hIdem4 ε) (ZMod (N : ℕ))) (hr N)
    · have hp : (L.pow κ).ρ σ = blockDiagonal fun _ : κ => L.ρ σ := rfl
      dsimp only; rw [hp]
      rw [reindex_eq_block_diagonal_submatrix, cast_block_diagonal_submatrix, submatrix_mul_equiv, mul_submatrix_cols]
      simp only [← blockDiagonal_mul, hu i]

end TorsionPoints2.P.SiegelDataPowers

theorem TorsionPoints2.P.additional_base_consequence_of_base (base_input_of_profinite_integers : TorsionPoints2.ProfiniteIntegerLaws) : TorsionPoints2.CompatiblePowerAndIsogenyClosed := fun k _ _ _ _ _ _ L =>
  ⟨fun L' hi hm => TorsionPoints2.P.SiegelDataPowers.hasSiegelModel_of_isometric base_input_of_profinite_integers k L L' hi hm, TorsionPoints2.P.SiegelDataPowers.pow k L⟩
