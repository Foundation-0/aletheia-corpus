/- Reading edition
Reindexes row mixtures, splits product-valued families into two coordinate families, and
combines these with configuration hypotheses to decompose the top element with a Gram
lower bound involving residue field sizes.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.ZeroEstimates.I.IntegerLiftResidueFibers
public import P.AuxiliaryBounds.D.DenseCorePushforward

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.TopDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

section Auxiliary37

variable {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, SampleDomain → Γ j}

theorem mixRows_reindex_eq [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hDataZ : mutuallyIndep Z) (hL : ∀ j, Loc (Z j)) {ι' : Type}
    [Fintype ι'] (f : ι' → ι) (u : ι' → ℝ≥0) (t : ι → ℝ≥0)
    (h : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), u i = t j) :
    mixRows W (fun i => Z (f i)) u = mixRows W Z t := by
  classical
  obtain ⟨c⟩ := nonempty_core_of_exists_ne_zero_one hK W
  obtain ⟨𝒦, hFamilySpec, hmem⟩ := exists_flat_subcone_of_mutually_indep W c hDataZ hL
  rw [← shift_increment_mix_rows W c (fun i => hL (f i)), ← shift_increment_mix_rows W c hL]
  congr 1
  refine hFamilySpec.ext (ZeroEstimates.finsetBoxSum_mem hFamilySpec _ fun i => hFamilySpec.smul _ _ (hmem (f i)))
    (ZeroEstimates.finsetBoxSum_mem hFamilySpec _ fun j => hFamilySpec.smul _ _ (hmem j)) fun z hz => ?_
  rw [gram_mix_rows_of_flat_subcone c.W' hFamilySpec (fun i => hmem (f i)) hz, gram_mix_rows_of_flat_subcone c.W' hFamilySpec hmem hz,
    ← Finset.sum_fiberwise Finset.univ f (fun i => (u i : ℝ) * pairing2 z (partitionValue c.W' (Z (f i))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h j, NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

end Auxiliary37

def sumFamilyType (κ A B : Type) : κ ⊕ κ → Type := Sum.elim (fun _ => A) (fun _ => B)

instance sumFamilyType.instFintype11 (κ A B : Type) [Fintype A] [Fintype B] : ∀ j, Fintype (sumFamilyType κ A B j)
  | .inl _ => ‹Fintype A›
  | .inr _ => ‹Fintype B›

def splitComponent {κ A B C : Type} (e : C ≃ A × B) : ∀ j : κ ⊕ κ, (κ → C) → sumFamilyType κ A B j
  | .inl α, x => (e (x α)).1
  | .inr α, x => (e (x α)).2

def piEquivPiSumOfProdEquiv {κ A B C : Type} (e : C ≃ A × B) : (κ → C) ≃ ∀ j, sumFamilyType κ A B j where
  toFun x j := splitComponent e j x
  invFun y α := e.symm (y (.inl α), y (.inr α))
  left_inv x := funext fun α => by simp [splitComponent]
  right_inv y := funext fun j => by cases j <;> simp [splitComponent]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem top_decomposition_gram_bound {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {k : RenamingGroup} {blockX blockW : SignedDigitExpansion}
    (hk : ∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) (hRenameW2 : ∀ α, rename2 k (W α) = W α)
    (hBX : blockX.Is (fun o α => X (pos α) o)) (hBlockW2 : blockW.Is (fun o α => W α o))
    (hLocalW : blockW.isLocalOffBlock (fun o γ => X γ o))
    (hLocalX2 : blockX.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ∃ C : (w.A.res p.1.P).M.F, IsPartitionMixture w p W C ∧ mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (W α)) t ⊞₂ C = blockW.top (w.A.res p.1.P) ∧
      norm2 (blockW.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        pairing2 (blockW.top (w.A.res p.1.P)) C := by
  classical
  have hK : ∃ x : algClosureZMod p.1.P, x ≠ 0 ∧ x ≠ 1 := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod p.1.P))
    exact ⟨x, fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩
  obtain ⟨R, _, e, he⟩ := IntegerLiftResidues.exists_equiv_quotient_prod (w.galoisConjugateBasis 1) p.1.ι (N := ω) hG.dvd
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) :=
    Finite.of_injective (fun y => e.symm (y, (e 0).2)) fun y y' h => by simpa using h
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set Z : ∀ j : κ ⊕ κ, SampleDomain → sumFamilyType κ (𝓞 L ⧸ RingHom.ker p.1.ι) R j :=
    fun j o => splitComponent e j (fun α => W α o) with blockMatrix
  have hWNondegenerate : Uniform2 (fun o α => W α o) := Locality.nondegenerate_snd_of_pair hG.nondegeneratePair
  have hZNondegenerate : Uniform2 (fun o j => Z j o) := Locality.nondegenerate_comp_equiv hWNondegenerate (piEquivPiSumOfProdEquiv e)
  obtain ⟨hZLocalData, hZFamilySpec⟩ := nondegenerate_family_iff.1 hZNondegenerate
  have hL : ∀ j, Loc (Z j) := fun j => (hZLocalData j).1
  set M := w.A.res p.1.P
  have htop : blockW.top M = mixRows M Z 1 := by
    have h1 : blockW.top M = partitionValue M (fun o α => W α o) := by
      unfold SignedDigitExpansion.top partitionValue
      rw [hBlockW2]
    rw [h1, mix_rows_one_eq_partition_element M hZFamilySpec hL]
    refine partitionElement_eq_of_refines (fun o o' h => ?_) (fun o o' h => ?_)
    · exact (piEquivPiSumOfProdEquiv e).injective h
    · exact congrArg (piEquivPiSumOfProdEquiv e) h
  have hWEqKerLift : ∀ α o, residueLiftMap p (W α) o = RingHom.kerLift p.1.ι (Z (.inl α) o) := by
    intro α o
    simp [residueLiftMap, Z, splitComponent, he, RingHom.kerLift_mk]
  have hA : mixRows M (fun α => residueLiftMap p (W α)) t = mixRows M Z (Sum.elim t 0) := by
    have h1 : mixRows M (fun α => residueLiftMap p (W α)) t = mixRows M (fun α => Z (.inl α)) t := by
      unfold mixRows
      congr 1
      funext α
      congr 1
      refine partitionElement_eq_of_refines (fun o o' h => ?_) (fun o o' h => ?_)
      · beta_reduce at h ⊢
        rw [hWEqKerLift, hWEqKerLift, h]
      · beta_reduce at h ⊢
        exact RingHom.kerLift_injective _ (by rw [← hWEqKerLift, ← hWEqKerLift, h])
    rw [h1]
    refine mixRows_reindex_eq M hK hZFamilySpec hL Sum.inl t _ fun j => ?_
    cases j with
    | inl β => simp [Finset.filter_eq']
    | inr β => simp
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α => 1 - t α) 1 with hs
  have hsum : Sum.elim t 0 + s = 1 := by
    funext j
    cases j with
    | inl β => simp [hs, add_tsub_cancel_of_le (ht β)]
    | inr β => simp [hs]
  set sumEquivFin := Fintype.equivFin (κ ⊕ κ)
  refine ⟨mixRows M Z s, ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (κ ⊕ κ), fun i => sumFamilyType κ (𝓞 L ⧸ RingHom.ker p.1.ι) R (sumEquivFin.symm i),
      fun i x => splitComponent e (sumEquivFin.symm i) x, fun i => s (sumEquivFin.symm i), ?_⟩
    show mixRows M Z s = mixRows M (fun i => Z (sumEquivFin.symm i)) (fun i => s (sumEquivFin.symm i))
    refine (mixRows_reindex_eq M hK hZFamilySpec hL sumEquivFin.symm _ s fun j => ?_).symm
    have hf : Finset.univ.filter (fun i => sumEquivFin.symm i = j) = {sumEquivFin j} := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hf, Finset.sum_singleton, Equiv.symm_apply_apply]
  · rw [hA, htop, ← mix_rows_add M hK hZFamilySpec hL, hsum]
  · rw [htop, ← MetricCone.inner_self, gram_mixed_rows M hK hZFamilySpec hL, gram_mixed_rows M hK hZFamilySpec hL]
    have hH : ∀ α, H (Z (.inl α)) = Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
      intro α
      rw [(hZLocalData (.inl α)).H, Nat.card_eq_fintype_card]
      rfl
    have hc : ∀ α, ((1 - t α : ℝ≥0) : ℝ) = 1 - t α := fun α => by
      rw [NNReal.coe_sub (ht α), NNReal.coe_one]
    simp only [Fintype.sum_sum_type, Pi.one_apply, NNReal.coe_one, one_mul, hs, Sum.elim_inl, Sum.elim_inr, hc,
      hH, sub_mul, Finset.sum_sub_distrib]
    linarith

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.TopDecomposition
