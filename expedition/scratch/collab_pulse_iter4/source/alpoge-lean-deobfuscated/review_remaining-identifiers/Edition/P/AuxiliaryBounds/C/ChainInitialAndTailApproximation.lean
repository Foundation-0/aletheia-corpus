/- Reading edition
Separates the initial and remaining Galois approximant sums of a chain and bounds the
distance from the full construction to their box sum by 20ε.
-/

module
public import P.AuxiliaryBounds.F.FieldCopySumsOverGaloisTwists
public import P.AuxiliaryBounds.G.GoodCombinedPointsOverNumberRings
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences
public import P.AuxiliaryBounds.C.CombinedGoodPointAssembly
public import P.AuxiliaryBounds.C.ChainGluingShiftAndErrorArithmetic
public import P.AuxiliaryBounds.C.ChainGluingIntoGoodPoints

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {sc : InfiniteDepthScaling} (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def initialApproximantSum (stepFamily2 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  coneSum Finset.univ fun τ' => (stepFamily2 G.n 0 τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)

def tailApproximantSum (stepFamily2 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  coneSum ((Finset.range G.n \ {0}) ×ˢ Finset.univ) fun indexAut2 =>
    (stepFamily2 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M indexAut2.1) (G.largeRecursionAtLevel indexAut2.1 o)

theorem dist_chain_initial_box_tail_le {g : ExtendedGridPoint} {p₀ : Place2 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : ImportedChain g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ}
    (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnNonneg : 0 < G.n)
    (stepFamily2 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.M k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀) :
    dist (G.reducedCopySum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2)
      (G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 ⊞₂ G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2) ≤
      20 * sc.e := by
  classical
  have hω : w.Support2 sc.ω := hF.compat13.2.2.1.2.1
  have hOneLeCardD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_index
  have hCardDNonneg : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have hOneLeW : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD.trans w.card_index_le_scale
  have hc : w.supportedSet ≤ sc.T := by
    have hCTenthLeT : w.supportedSet ^ 10 ≤ sc.T := hF.compat13.2.2.2
    have : w.supportedSet ≤ w.supportedSet ^ 10 := le_self_pow₀ hOneLeW (by norm_num)
    linarith
  have hAutCardEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_index_eq_finrank2, ← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have hTAddOneLeExpT : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let pointFamily : ∀ k, SampleDomain → ResidueVector w.D (G.M k) := fun k o => coordReduce (w.galoisConjugateBasis 1) (G.M k) (G.largeRecursionAtLevel k o)
  have hPointFamilyNondeg : ∀ k, k ≤ G.n → Uniform2 (pointFamily k) := fun k hk => G.reduce_level_nondegenerate hk
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((stepFamily2 (G.n - 0) 0 1).names (pointFamily 0) (hPointFamilyNondeg 0 (Nat.zero_le _)))
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).toBoundedStep
  let V : Fin G.n → SampleDomain → 𝓞 L := fun α => G.largeRecursionAtLevel α
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun indexAut2 => (if h : indexAut2.1 < G.n then ⟨indexAut2.1, h⟩ else ⟨0, hnNonneg⟩, indexAut2.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω (e i).2 (G.M i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => stepFamily2 (G.n - ((e i).1 : ℕ)) i.1 i.2
  have ha : ∀ α, IsDecreasingProfile sc.n (a α) := fun α => C.chain_weight_isDecreasing _ _
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_slotIndex.ne')
  have hCardBound := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [hCardBound, hTAddOneLeExpT, hCardDNonneg]
  have hJ2 : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L),
      (J (k, τ')).Y (pointFamily k) = (stepFamily2 (G.n - k) k τ').Y (pointFamily k) := by
    intro k hk τ'
    show (stepFamily2 (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (pointFamily k) = _
    rw [he k hk τ']
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.hScaledErrorLe2]
  have h4 : 50 * w.supportedSet * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.hGrowthLeG]
  have hFullSumProperty : w.IsGoodCombinedPoint sc a V (G.reducedCopySum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2) := by
    let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
    have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
    have hBoxSumYEq : (coneSum s fun i => (J i).Y (pointFamily i.1)) = G.reducedCopySum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 := by
      refine finsetBoxSum_congr fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hmem _ hi) τ'
    have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ hα
      refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
      rw [he k k.2]
    have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, hAutCardEqCardD]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hZ' : ∀ i ∈ s, Uniform2 (pointFamily i.1) := fun i hi => hPointFamilyNondeg i.1 (hmem i hi).le
    have hV' : ∀ i ∈ s, V (e i).1 = w.galoisIntegerLift 1 (pointFamily i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hmem _ hi)]
      exact (G.integerLift_reduce_level (hmem _ hi).le).symm
    have key := w.good_combined_point_of_boxSum (sc := sc) (q := fun i => G.M i.1) s hcard hN1 e hinj a ha0 ha J
      hω hε₀ (fun i => pointFamily i.1) hZ' V hV' hF.hEZeroPos h1 h2 hF.hOneLeGZero hF.hLogRatioLeT2 h3 h4
    rw [hBoxSumYEq] at key
    exact key
  have hSplitSumProperty : w.IsGoodCombinedPoint sc a V
      (G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 ⊞₂ G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2) := by
    let s₂ : Finset (ℕ × (L ≃ₐ[ℚ] L)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
    have hSTwoIndexBounds : ∀ i ∈ s₂, i.1 < G.n ∧ i.1 ≠ 0 := by
      intro i hi
      have h := (Finset.mem_product.1 hi).1
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at h
      exact h
    let e₁ : (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) := fun τ' => (⟨0, hnNonneg⟩, τ')
    let J₁ : ∀ τ' : L ≃ₐ[ℚ] L, w.RationalApproximantFamily sc.ω (e₁ τ').2 (G.M 0) sc.n (a (e₁ τ')) G₀ G₀ e₀ sc.τ ε₀ :=
      fun τ' => stepFamily2 G.n 0 τ'
    have hBoxSumSTwoEq : (coneSum s₂ fun i => (J i).Y (pointFamily i.1)) = G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 := by
      refine finsetBoxSum_congr fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hSTwoIndexBounds _ hi).1 τ'
    have hBoxSumZeroEq : (coneSum Finset.univ fun τ' => (J₁ τ').Y (pointFamily 0)) = G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 :=
      rfl
    have he₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        e₁ i = e₁ j → i = j := by
      intro i _ j _ hij
      simp only [e₁, Prod.mk.injEq] at hij
      exact hij.2
    have he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hSTwoIndexBounds _ hi).1, he l (hSTwoIndexBounds _ hj).1] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have hImagesDistinct : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ s₂, e₁ i ≠ e j := by
      rintro τ' _ ⟨k, τ''⟩ hj hij
      rw [he k (hSTwoIndexBounds _ hj).1] at hij
      simp only [e₁, Prod.mk.injEq, Fin.mk.injEq] at hij
      exact (hSTwoIndexBounds _ hj).2 hij.1.symm
    have ha0 : ∀ α, (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), e₁ i ≠ α) → (∀ j ∈ s₂, e j ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ h₁ h₂
      by_cases hk : (k : ℕ) = 0
      · refine absurd ?_ (h₁ τ' (Finset.mem_univ _))
        simp only [e₁, Prod.mk.injEq, and_true]
        exact Fin.ext hk.symm
      · refine absurd ?_ (h₂ ((k : ℕ), τ') (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩))
        · rw [he k k.2]
        · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          exact ⟨k.2, hk⟩
    have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card + s₂.card ≤ (G.n + 1) * Fintype.card w.D := by
      have hCardSTwoLe : s₂.card ≤ G.n * Fintype.card w.D := by
        rw [Finset.card_product, Finset.card_univ, hAutCardEqCardD]
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
      rw [Finset.card_univ, hAutCardEqCardD]
      nlinarith
    have hV₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), V (e₁ i).1 = w.galoisIntegerLift 1 (pointFamily 0) :=
      fun _ _ => (G.integerLift_reduce_level (Nat.zero_le _)).symm
    have hV₂ : ∀ i ∈ s₂, V (e i).1 = w.galoisIntegerLift 1 (pointFamily i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hSTwoIndexBounds _ hi).1]
      exact (G.integerLift_reduce_level (hSTwoIndexBounds _ hi).1.le).symm
    have h2' : 3600 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
      push_cast; linarith [hF.hErrorBudget2]
    have hScaledGZeroLeG : (50 * w.supportedSet * ((((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G := by
      push_cast; linarith [hF.hSquareGrowthLeG]
    have key := ZeroEstimates.Field.Quantitative2.GoodPointAssembly2.is_good_combined_point_of_sum w (sc := sc) (q₁ := fun _ => G.M 0)
      (q₂ := fun i => G.M i.1) Finset.univ s₂ hcard hN1 e₁ e he₁ he₂ hImagesDistinct a ha0 ha J₁ J hω hε₀
      (fun _ => pointFamily 0) (fun _ _ => hPointFamilyNondeg 0 (Nat.zero_le _)) (fun i => pointFamily i.1)
      (fun i hi => hPointFamilyNondeg i.1 (hSTwoIndexBounds i hi).1.le) V hV₁ hV₂ hF.hEZeroPos h1 h2' hF.hOneLeGZero hF.hLogRatioLeT2 h3 hScaledGZeroLeG
    rw [hBoxSumZeroEq, hBoxSumSTwoEq] at key
    exact key
  refine ZeroEstimates.Field.Quantitative2.Setup2.IsGoodCombinedPoint.dist_le2 w hFullSumProperty hSplitSumProperty hω hc (fun α => ?_)
    (ZeroEstimates.Field.ChainGluingData.Peeling.exists_near_residue_reductions w G hF hnNonneg)
  have h0 : prob (fun o => V α o ≠ V α o) = 0 := by
    exact AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_eq_zero_of_impossible fun o h => h rfl
  rw [h0]
  linarith [sc.eps_pos]

end ZeroEstimates.Field.ChainGluingData
