/- Reading edition
Proves that period compatibility is preserved by identity and composition, establishes it
for block projections and injections, and computes projections of blockwise maps.
-/

import P.AdditionalResults.C.ComplexLinearityOnRationalPeriods
import P.AdditionalResults.B.BlockDecompositionOfPeriodSpaces
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

open Module Matrix Transcendence.K Torsion5 Jacobian2
open AbelianVarietyArithmetic
open scoped InnerProductSpace
noncomputable section
namespace diagonalEqualizer

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : ComplexSubfield} [NumberField M] {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers}

theorem period_compatible_id : IsPeriodLinear Ω Ω (LinearMap.id : RatCharSpace n →ₗ[ℚ] RatCharSpace n) := ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem period_compatible_comp {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ} {φ : RatCharSpace n →ₗ[ℚ] RatCharSpace n'}
    {ψ : RatCharSpace n' →ₗ[ℚ] RatCharSpace m} (k : IsPeriodLinear Ω Ω' φ) (k' : IsPeriodLinear Ω' W ψ) : IsPeriodLinear Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def inj (i : ι) : RatCharSpace (m i) →ₗ[ℚ] RatCharSpace (Σ i, m i) where
  toFun a := ratCharOfBlocks (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

set_option linter.unusedSectionVars false

theorem proj_inj_eq_single (i j : ι) (a : RatCharSpace (m j)) : blockProj i (inj j a) = Pi.single (M := fun i => RatCharSpace (m i)) j a i :=
  rfl

theorem period_compatible_proj (i : ι) : IsPeriodLinear (blockDiagonal' W) (W i) (blockProj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (periodMap_blockDiagonal_block (withTensor a) i).symm⟩

theorem period_compatible_inj (i : ι) : IsPeriodLinear (W i) (blockDiagonal' W) (inj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (periodMap_blockDiagonal_block (Ω := W) (withTensor (inj i a)) j) x).trans ?_
    exact congrFun (Pi.apply_single (fun j => rationalPeriodHom (W j)) (fun _ => map_zero _) i a j) x⟩

theorem proj_block_map (y : ∀ i, RatCharSpace (m i) →ₗ[ℚ] RatCharSpace (m i)) (i a) : blockProj i (blockEndomorphism y a) = y i (blockProj i a) := rfl

end

end diagonalEqualizer

end
