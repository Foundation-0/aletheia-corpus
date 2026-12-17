/- Reading edition
Shows that shearing preserves nondegeneracy and uses orthogonality of weighted supports to
compute Gram pairings and squared norms as integrals.
-/

module
public import P.ZeroEstimates.T.TransportedFamilyAndBranchBound
public import P.ZeroEstimates.C.ClampedWeightIntegralIdentity
public import P.PrimeCoordinates.L.LogarithmicMeasureCharacterization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.ShearedWeightedPairing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)

theorem gram_shear_right_eq_zero {e₁ e₂ : SampleDomain → ZMod p} (he : Uniform2 (pair2 e₁ e₂)) (c : ZMod p)
    {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    pairing2 (D.digitPartition γ fun ω => e₁ ω + c * e₂ ω) (D.digitPartition γ' e₂) = 0 := by
  obtain ⟨B, -, hl⟩ := WeightProfileAndTransport.exists_transport_weighted_support D he
  have h := ImportedGap.gram_point_point B hγ hγ' (c : OnePoint (ZMod p)) OnePoint.infty
  rw [(hl γ hγ).1, (hl γ' hγ').2] at h
  rw [h]
  simp

theorem nondegenerate_shear {e₁ e₂ : SampleDomain → ZMod p} (he : Uniform2 (pair2 e₁ e₂)) (c : ZMod p) :
    Uniform2 (pair2 (fun ω => e₁ ω + c * e₂ ω) e₂) :=
  he.pair_add_function_of_snd fun x => c * x

theorem gram_shear_box_eq_integral {e₁ e₂ : SampleDomain → ZMod p} (he : Uniform2 (pair2 e₁ e₂)) (c : ZMod p)
    {γ γ' sumProfile2 : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (hGammaSumAdm : isAdmissibleWeight p sumProfile2) :
    pairing2 (D.digitPartition γ fun ω => e₁ ω + c * e₂ ω)
             ((D.digitPartition γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.digitPartition sumProfile2 e₂) =
      ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  have hu := nondegenerate_shear he c
  obtain ⟨K, hK, hmem, -, -⟩ := D.flat hu.fin_two_of_pair
  have h1 := hmem γ 0 hγ
  have h2 := hmem γ' 0 hγ'
  have h3 := hmem sumProfile2 1 hGammaSumAdm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 h3
  rw [hK.add _ h2 _ h3 _ h1, D.inner_eq_integral_mul hγ hγ' hu.toPaired, gram_shear_right_eq_zero D he c hγ hGammaSumAdm, add_zero]

theorem norm_sq_shear_box_eq_integrals {e₁ e₂ : SampleDomain → ZMod p} (he : Uniform2 (pair2 e₁ e₂)) (c : ZMod p)
    {γ' sumProfile2 : ℝ → ℝ≥0} (hγ' : isAdmissibleWeight p γ') (hGammaSumAdm : isAdmissibleWeight p sumProfile2) :
    norm2 ((D.digitPartition γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.digitPartition sumProfile2 e₂) ^ 2 =
      ∫ μ, (γ' μ : ℝ) ^ 2 ∂D.m + ∫ μ, (sumProfile2 μ : ℝ) ^ 2 ∂D.m := by
  have hu := nondegenerate_shear he c
  rw [normOf_box_sq, ← inner_self, ← inner_self, D.inner_eq_integral_mul hγ' hγ' hu.toPaired, D.inner_eq_integral_mul hGammaSumAdm hGammaSumAdm hu.snd,
    gram_shear_right_eq_zero D he c hγ' hGammaSumAdm]
  simp only [sq, mul_zero, add_zero]

end ZeroEstimates.ShearedWeightedPairing
