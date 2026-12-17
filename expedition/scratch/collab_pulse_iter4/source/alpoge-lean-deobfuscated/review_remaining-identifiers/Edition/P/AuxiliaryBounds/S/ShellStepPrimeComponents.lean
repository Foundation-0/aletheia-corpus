/- Reading edition
Identifies a slot-weighted box sum of partition elements, built from quotient reductions
and cell codes, with the prime component of the variables. It also shows partition
elements are invariant under kernel-equivalent recodings.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusPrimeData
public import P.ZeroEstimates.M.MixedRadixQuotientKernels
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ShellStepIntegrals
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

theorem partition_element_eq_of_ker_eq_injective {K : Type} [Field K] (W : EquivariantModel K) {A Γ Γ' Δ : Type} (f : A → Γ) (g : A → Δ)
    (hfg : Setoid.ker f = Setoid.ker g) (φ : Γ → Γ') (hφ : Function.Injective φ) (Y : SampleDomain → A) :
    partitionValue W (fun o => φ (f (Y o))) = partitionValue W (fun o => g (Y o)) := by
  have hk : ∀ x y : A, f x = f y ↔ g x = g y := fun x y => Setoid.ext_iff.mp hfg x y
  apply partitionElement_eq_of_refines
  · intro o o' h
    exact congrArg φ ((hk (Y o) (Y o')).mpr h)
  · intro o o' h
    exact (hk (Y o) (Y o')).mp (hφ h)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

variable (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) {X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus}

open Classical in
theorem boxSum_slotWeight_eq_primeComponent (hX : Uniform2 fun o i => X i o) {p : Place2 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    coneSum Finset.univ (fun i : κ × Fin D.N => (D.hComm4 i.1 p).toNNReal • partitionValue w.W (fun o =>
      (Ideal.Quotient.mk (D.hCouplingError p) (w.galoisIntegerLift D.σ (X i) o), coordinateQuotient2 (D.Ω i.1) (X i o), ()))) = D.primeComponent X p := by
  classical
  have hm0 : w.m0 ≠ 0 := w.reduction8.hMZeroPos3.ne'
  haveI : NeZero w.m0 := ⟨hm0⟩
  have hWEq : ∀ α, targetModulus α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.hModulusProduct α]; simp only [CompositeModulusData.M, CompositeModulusData.N₀, mul_assoc]
  have hProdNeZero : ∀ α, w.m0 * D.M α * D.v₁ ≠ 0 := fun α => by rw [← hWEq α]; exact NeZero.ne _
  have hNeZeroAll : ∀ i : κ × Fin D.N, NeZero (D.M i.1) ∧ NeZero D.v₁ ∧ NeZero (D.v' i.1) := fun i => by
    have h := hProdNeZero i.1
    refine ⟨⟨fun h' => h (by rw [h', mul_zero, zero_mul])⟩, ⟨fun h' => h (by rw [h', mul_zero])⟩,
      ⟨fun h' => NeZero.ne commonModulus (by rw [D.hQFactorization i.1, h', mul_zero])⟩⟩
  have hσ' : ∀ j, w.galoisConjugateBasis D.σ j = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) D.σ).toRingEquiv (w.galoisConjugateBasis 1 j) := fun j => by
    simp only [Ext.galoisConjugateBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, MulSemiringAction.toAlgEquiv_apply,
      one_smul]
    rfl
  by_cases hPs : p ∈ D.Ps
  · have hPSpec := D.hPsSpec p hPs
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h
      rw [CharP.cast_eq_zero_iff (algClosureZMod p.1.P) (p.1.P : ℕ)] at h
      have hle : ((p.1.P : ℕ) : ℝ) ≤ (w.m0 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
      linarith [w.reduction8.initial_le, hPSpec.2.1]
    have e1 : ∀ i : κ × Fin D.N, partitionValue w.W (fun o =>
        (Ideal.Quotient.mk (D.hCouplingError p) (w.galoisIntegerLift D.σ (X i) o), coordinateQuotient2 (D.Ω i.1) (X i o), ())) =
          partitionValue w.W (D.residuePair2 X p i) := by
      intro i
      haveI := (hNeZeroAll i).1; haveI := (hNeZeroAll i).2.1; haveI := (hNeZeroAll i).2.2
      exact partition_element_eq_of_ker_eq_injective w.W (quotientCellCode (w.galoisConjugateBasis D.σ) (D.hCouplingError p) w.m0 (D.M i.1) (q := commonModulus))
        (fun x : ResidueVector w.D commonModulus => (p.1.ι (lift2 (w.galoisConjugateBasis 1) (midResidues w.m0 (D.M i.1) x)),
          outerResidues w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (ker_quotientCellCode_eq_ringHom_frob (targetModulus := targetModulus i.1) (hWEq i.1) (D.hQFactorization i.1) (w.galoisConjugateBasis 1) (w.galoisConjugateBasis D.σ) _ hσ' p.1.ι hι
          (fun a => hPSpec.1 a) (by simp only [CompositeModulusData.hCouplingError, if_pos hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    unfold CompositeModulusData.primeComponent
    rw [if_pos hPs]
    simp only [mixRows]
    congr 1
    funext i
    rw [e1 i]
    simp only [CompositeModulusData.hComm4, if_pos hPs]
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.mp hp).resolve_left hPs
    have e2 : ∀ i : κ × Fin D.N, partitionValue w.W (fun o =>
        (Ideal.Quotient.mk (D.hCouplingError p) (w.galoisIntegerLift D.σ (X i) o), coordinateQuotient2 (D.Ω i.1) (X i o), ())) =
          partitionValue w.W (D.modularPair X i) := by
      intro i
      haveI := (hNeZeroAll i).1; haveI := (hNeZeroAll i).2.1; haveI := (hNeZeroAll i).2.2
      exact partition_element_eq_of_ker_eq_injective w.W (quotientCellCode (w.galoisConjugateBasis D.σ) (D.hCouplingError p) w.m0 (D.M i.1) (q := commonModulus))
        (fun x : ResidueVector w.D commonModulus => (coordReduce (w.galoisConjugateBasis 1) D.N₀ (lift2 (w.galoisConjugateBasis 1) (midResidues w.m0 (D.M i.1) x)),
          outerResidues w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (ker_quotientCellCode_eq_coordReduce (targetModulus := targetModulus i.1) (hWEq i.1) (D.hQFactorization i.1) (w.galoisConjugateBasis 1) (w.galoisConjugateBasis D.σ) _ hσ'
          (N₀ := D.N₀) ⟨D.u i.1, rfl⟩ (by simp only [CompositeModulusData.hCouplingError, if_neg hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    have hU := nondegenerate_family_iff.mp hX
    have hIndep : mutuallyIndep (D.modularPair X) := mutuallyIndep_comp hU.2 (fun i (x : ResidueVector w.D commonModulus) =>
      (coordReduce (w.galoisConjugateBasis 1) D.N₀ (lift2 (w.galoisConjugateBasis 1) (midResidues w.m0 (D.M i.1) x)), outerResidues w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
    have hLoc : ∀ i, Loc (D.modularPair X i) := hIndep.1
    unfold CompositeModulusData.primeComponent
    rw [if_neg hPs, CompositeModulusData.jointPartitionElement, ← mix_rows_one_eq_partition_element w.W hIndep hLoc, ← mix_rows_smul]
    simp only [mixRows]
    congr 1
    funext i
    rw [e2 i]
    simp only [CompositeModulusData.hComm4, if_neg hPs, if_pos hP2, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

end ZeroEstimates.Field.Quantitative2.ShellStepIntegrals
