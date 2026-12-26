/- Reading edition
Establishes modulus factorizations and nonvanishing, then identifies a weighted sum of
residue partitions using invariance under maps with equal kernels.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusPrimeData
public import P.ZeroEstimates.M.MixedRadixQuotientKernels
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.CompositeResiduePartitions
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

theorem partition_eq_of_ker_eq {K : Type} [Field K] (W : EquivariantModel K) {Γ Δ Δ' : Type} (Y : SampleDomain → Γ) {f : Γ → Δ}
    {g : Γ → Δ'} (h : Setoid.ker f = Setoid.ker g) :
    partitionValue W (fun o => f (Y o)) = partitionValue W (fun o => g (Y o)) := by
  apply partitionElement_eq_of_refines
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mpr he
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mp he

variable (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) {X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus}

theorem modulus_eq_m0_mul_M_mul_v1 (α : κ) : targetModulus α = w.m0 * D.M α * D.v₁ := by
  rw [D.hModulusProduct α]
  simp only [CompositeModulusData.M, CompositeModulusData.N₀]
  ring

theorem modulus_factors_ne_zero (α : κ) : w.m0 ≠ 0 ∧ D.M α ≠ 0 ∧ D.v₁ ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : targetModulus α ≠ 0 := NeZero.ne _
  have h2 : commonModulus ≠ 0 := NeZero.ne _
  rw [modulus_eq_m0_mul_M_mul_v1 D α] at h1
  rw [D.hQFactorization α] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h2; simp [h]

open Classical in
theorem residue_partition_sum_eq_local_term (hX : Uniform2 fun o i => X i o) {p : Place2 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    coneSum Finset.univ (fun i : κ × Fin D.N => (D.hComm4 i.1 p).toNNReal • partitionValue w.W (fun o =>
      (Ideal.Quotient.mk (D.hCouplingError p) (w.galoisIntegerLift 1 (fun o => reduceCoords (targetModulus i.1) (X i o)) o),
        coordinateQuotient2 (D.Ω i.1) (reduceCoords (targetModulus i.1) (X i o)), highResidues (targetModulus i.1) (D.v' i.1) (X i o)))) = D.primeComponent X p := by
  haveI : NeZero w.m0 := ⟨w.reduction8.hMZeroPos3.ne'⟩
  have hXSpec := nondegenerate_family_iff.1 hX
  have hCoordinateRelation : ∀ i : κ × Fin D.N, determinedBy (D.modularPair X i) (X i) := by
    intro i ω ω' h
    simp only [CompositeModulusData.modularPair, CompositeModulusData.coarseLift, CompositeModulusData.fineDigits, Setup2.galoisIntegerLift, h]
  unfold CompositeModulusData.primeComponent
  by_cases hPs : p ∈ D.Ps
  · rw [if_pos hPs]
    unfold mixRows
    refine congrArg (coneSum Finset.univ) (funext fun i => ?_)
    beta_reduce
    haveI : NeZero (D.M i.1) := ⟨(modulus_factors_ne_zero D i.1).2.1⟩
    haveI : NeZero D.v₁ := ⟨(modulus_factors_ne_zero D i.1).2.2.1⟩
    haveI : NeZero (D.v' i.1) := ⟨(modulus_factors_ne_zero D i.1).2.2.2⟩
    have hCases14 : D.hComm4 i.1 p = D.s i.1 p := by simp only [CompositeModulusData.hComm4, if_pos hPs]
    rw [hCases14]
    congr 1
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h0
      rw [CharP.cast_eq_zero_iff (algClosureZMod p.1.P) (p.1.P : ℕ)] at h0
      have hlt : (w.m0 : ℝ) < ((p.1.P : ℕ) : ℝ) := lt_of_le_of_lt w.reduction8.initial_le (D.hPsSpec p hPs).2.1
      have hlt' : w.m0 < (p.1.P : ℕ) := by exact_mod_cast hlt
      exact absurd (Nat.le_of_dvd w.reduction8.hMZeroPos3 h0) (not_le.mpr hlt')
    have hn : D.hCouplingError p = RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      simp only [CompositeModulusData.hCouplingError, if_pos hPs]
    exact partition_eq_of_ker_eq w.W (X i)
      (ker_splitQuotientCode_eq_ringHom (modulus_eq_m0_mul_M_mul_v1 D i.1) (D.hQFactorization i.1) (w.galoisConjugateBasis 1) p.1.ι hι hn)
  · have hP2 : p ∈ D.P₂ := by
      rcases Finset.mem_union.1 hp with h | h
      · exact absurd h hPs
      · exact h
    rw [if_neg hPs]
    have hI : mutuallyIndep (D.modularPair X) := ZeroEstimates.mutuallyIndep.of_determinedBy hXSpec.2 hCoordinateRelation
    have hL : ∀ i, Loc (D.modularPair X i) := fun i => Loc.of_determined (hXSpec.1 i).1 (hCoordinateRelation i)
    calc _ = mixRows w.W (D.modularPair X) (D.a₂.toNNReal • 1) := by
          unfold mixRows
          refine congrArg (coneSum Finset.univ) (funext fun i => ?_)
          haveI : NeZero (D.M i.1) := ⟨(modulus_factors_ne_zero D i.1).2.1⟩
          haveI : NeZero D.v₁ := ⟨(modulus_factors_ne_zero D i.1).2.2.1⟩
          haveI : NeZero (D.v' i.1) := ⟨(modulus_factors_ne_zero D i.1).2.2.2⟩
          have hCases14 : D.hComm4 i.1 p = D.a₂ := by simp only [CompositeModulusData.hComm4, if_neg hPs, if_pos hP2]
          rw [hCases14, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          congr 1
          have hn : D.hCouplingError p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
            simp only [CompositeModulusData.hCouplingError, if_neg hPs]
          exact partition_eq_of_ker_eq w.W (X i)
            (ker_splitQuotientCode_eq_coordReduce (modulus_eq_m0_mul_M_mul_v1 D i.1) (D.hQFactorization i.1) (w.galoisConjugateBasis 1) ⟨D.u i.1, rfl⟩ hn)
      _ = D.a₂.toNNReal • mixRows w.W (D.modularPair X) 1 := mix_rows_smul w.W _ _
      _ = D.a₂.toNNReal • D.jointPartitionElement X := by
          rw [mix_rows_one_eq_partition_element w.W hI hL]
          rfl

end ZeroEstimates.Field.Quantitative2.CompositeResiduePartitions
