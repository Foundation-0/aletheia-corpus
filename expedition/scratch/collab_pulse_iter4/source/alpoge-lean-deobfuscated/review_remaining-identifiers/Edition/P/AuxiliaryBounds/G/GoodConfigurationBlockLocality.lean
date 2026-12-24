/- Reading edition
Derives witnesses from a good prime power configuration that satisfy block conditions on
selected coordinates and complementary locality conditions on the remaining variables.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_local_off_block_decomposition {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) :
    ∃ (k : RenamingGroup) (xRepresentative wRepresentative : SignedDigitExpansion), (∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) ∧ (∀ α, rename2 k (W α) = W α) ∧
      xRepresentative.Is (fun o α => X (pos α) o) ∧ wRepresentative.Is (fun o α => W α o) ∧ wRepresentative.isLocalOffBlock (fun o γ => X γ o) ∧
      xRepresentative.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) := by
  classical
  obtain ⟨hNondegX, hNondegW, hIndepXW⟩ := nondegenerate_pair_iff.mp hG.nondegeneratePair
  let e : (κ → ResidueVector w.D ω) → (∀ γ, ResidueVector w.D (AlgNumbers γ)) ≃ (∀ γ, ResidueVector w.D (AlgNumbers γ)) := fun z =>
    Equiv.piCongrRight fun γ =>
      if h : ∃ α, pos α = γ then Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) (AlgNumbers γ) (lift2 (w.galoisConjugateBasis 1) (z h.choose)))
      else Equiv.refl _
  obtain ⟨k, hRenameX, hRenameW⟩ := exists_renaming_conditional_perm hG.hNondegenerate hIndepXW e
  have hRenameXAt : ∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ := by
    intro γ
    funext o
    have h1 : rename2 k (X γ) o = e (fun α => W α o) (fun γ => X γ o) γ := congrFun (congrFun hRenameX o) γ
    rw [h1]
    by_cases h : ∃ α, pos α = γ
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_pos h]
      unfold transvectSelectedRows
      rw [dif_pos h]
      rfl
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_neg h]
      unfold transvectSelectedRows
      rw [dif_neg h]
      rfl
  have hRenameWAt : ∀ α, rename2 k (W α) = W α := fun α => funext fun o => congrFun (congrFun hRenameW o) α
  let sp : ((∀ γ, ResidueVector w.D (AlgNumbers γ)) × (κ → ResidueVector w.D ω)) ≃
      ((∀ α, ResidueVector w.D (AlgNumbers (pos α))) × ((∀ γ : {γ // γ ∉ Set.range pos}, ResidueVector w.D (AlgNumbers γ.1)) ×
        (κ → ResidueVector w.D ω))) :=
    ((Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range pos) (fun γ => ResidueVector w.D (AlgNumbers γ))).prodCongr
      (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.piCongrLeft' (fun γ : Set.range pos => ResidueVector w.D (AlgNumbers γ.1))
          (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  have hu : Uniform2 (pair2 (fun o α => X (pos α) o)
      (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) :=
    Locality.nondegenerate_comp_equiv hG.nondegeneratePair sp
  obtain ⟨hNondegFst, -, hIndep⟩ := nondegenerate_pair_iff.mp hu
  obtain ⟨xRepresentative, hBX, hRepCompat⟩ := Uniform2.exists_representative_of_blocks hNondegFst hIndep
  obtain ⟨wRepresentative, hRepW, hRepWCompat⟩ := Uniform2.exists_representative_of_blocks hNondegW hIndepXW.symm
  exact ⟨k, xRepresentative, wRepresentative, hRenameXAt, hRenameWAt, hBX, hRepW, hRepWCompat, hRepCompat⟩

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
