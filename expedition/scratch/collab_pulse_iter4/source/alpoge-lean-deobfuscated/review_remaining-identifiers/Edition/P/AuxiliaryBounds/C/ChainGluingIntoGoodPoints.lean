/- Reading edition
Relates chain step weights to digit-indexed slots, proves slot indexing is injective and
invertible, checks nondegeneracy of coordinates, and assembles approximants into a good
combined point.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldChainCoordinatePerturbations
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
public import P.AuxiliaryBounds.G.GoodCombinedPointsOverNumberRings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : ExtendedGridPoint} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem _root_.ZeroEstimates.Field.Quantitative2.ImportedChain.chain_weight_isDecreasing (C : ImportedChain g n R τ₀ τ₁ ϑ) (r : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    IsDecreasingProfile n (C.S r τ').toBoundedStep :=
  (C.S r τ').toBoundedStep_isBounded fun i => C.bounded9 r τ' i

theorem _root_.ZeroEstimates.Field.Quantitative2.ImportedChain.chain_weight_zero_step (C : ImportedChain g n R τ₀ τ₁ ϑ) (τ' : L ≃ₐ[ℚ] L) :
    (C.S 0 τ').toBoundedStep = 0 := by
  funext m μ
  unfold RectangleRepresentation.toBoundedStep
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.hInitZero τ' i, if_neg (by omega)]

section EncodesPermutation
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

def digitIndex (r : ℕ) (hr : r < G.n) (j : ℕ) : Option (Fin r ⊕ Fin (G.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < G.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨G.n - r - 1, by omega⟩)

theorem slotIndex_digitIndex {r : ℕ} (hr : r < G.n) {j : ℕ} (hj : j ≤ G.n) : G.insertIndex r (G.digitIndex r hr j) = j := by
  unfold digitIndex
  split_ifs with h1 h2 h3 <;> simp [insertIndex] <;> omega

theorem chainWeights_digitIndex (C : ImportedChain g n G.n τ₀ τ₁ ϑ) {r : ℕ} (hr : r < G.n) (j : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    G.reindexedStepFamily C r (G.digitIndex r hr j, τ') = (C.S (G.n - j) τ').toBoundedStep := by
  unfold reindexedStepFamily
  by_cases hj : j ≤ G.n
  · rw [G.slotIndex_digitIndex hr hj]
  · have h : G.insertIndex r (G.digitIndex r hr j) = G.n := by
      unfold digitIndex
      split_ifs with h1 h2 h3 <;> simp [insertIndex] <;> omega
    rw [h, Nat.sub_self, show G.n - j = 0 by omega]

theorem digitIndex_injective_iff {r : ℕ} (hr : r < G.n) {i j : ℕ} (hi : i ≤ G.n) (hj : j ≤ G.n) (h : G.digitIndex r hr i = G.digitIndex r hr j) :
    i = j := by
  rw [← G.slotIndex_digitIndex hr hi, ← G.slotIndex_digitIndex hr hj, h]

theorem digitIndex_slotIndex {r : ℕ} (hr : r < G.n) (α : Option (Fin r ⊕ Fin (G.n - r))) (hα : G.insertIndex r α < G.n) :
    G.digitIndex r hr (G.insertIndex r α) = α := by
  rcases α with _ | a | b
  · simp [insertIndex, digitIndex]
  · have := a.2
    simp [insertIndex, digitIndex, a.2]
  · have := b.2
    simp only [insertIndex] at hα ⊢
    unfold digitIndex
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem coordinate_nondegenerate {k : ℕ} (hk : k < G.n) : Uniform2 (G.X k) := by
  have h1 := Locality.nondegenerate_fst_of_pair (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.modulus5 j ω, G.baseCondition3 j ω))) G.exists_uniform_multiplier_of_lifts
  exact (nondegenerate_family_iff.1 h1).1 ⟨k, hk⟩

end EncodesPermutation

theorem cast_approximant_Y {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {m : ℕ}
    {a a' : ℕ → ℝ → ℝ≥0} {R' B e τ ε : ℝ} (h : a = a') (J : w.RationalApproximantFamily ω β q m a R' B e τ ε) :
    (cast (congrArg (fun a'' => w.RationalApproximantFamily ω β q m a'' R' B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem combined_point_is_good (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {sc : InfiniteDepthScaling} (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (C : ImportedChain g sc.n G.n τ₀ τ₁ ϑ)
    {r : ℕ} (hr : r < G.n) (hn : G.n ≤ sc.n + 1)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (lb : ι → L ≃ₐ[ℚ] L) (hcd : ∀ i ∈ s, cd i < G.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → lb i = lb j → i = j)
    (hcov : ∀ j < G.n, ∀ τ' : L ≃ₐ[ℚ] L, ∃ i ∈ s, cd i = j ∧ lb i = τ')
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.RationalApproximantFamily sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (hc : w.supportedSet ≤ sc.T) (hω : w.Support2 sc.ω)
    (Z : ∀ i, SampleDomain → ResidueVector w.D (q i)) (hDataZ : ∀ i ∈ s, Uniform2 (Z i)) (V : Option (Fin r ⊕ Fin (G.n - r)) → SampleDomain → 𝓞 L)
    (hV : ∀ i ∈ s, V (G.digitIndex r hr (cd i)) = w.galoisIntegerLift 1 (Z i)) (he₀ : 0 < e₀)
    (hε : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10)
    (he : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (hLogRatioLeT : Real.log (G₀ / e₀) ≤ sc.T) (hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.supportedSet * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.IsGoodCombinedPoint sc (G.reindexedStepFamily C r) V (coneSum s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega) 1
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (hDataZ i₀ hi₀))
  have hAutCardEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.galoisConjugateBasis 1)]
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    have h0 : s.card ≤ (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card :=
      Finset.card_le_card_of_injOn (fun i => (cd i, lb i))
        (fun i hi => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (hcd i hi), Finset.mem_univ _⟩))
        fun i hi j hj h => hinj i hi j hj (congrArg Prod.fst h) (congrArg Prod.snd h)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, hAutCardEqCardD] at h0
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hs1 : 1 ≤ s.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  let e : ι → Option (Fin r ⊕ Fin (G.n - r)) × (L ≃ₐ[ℚ] L) := fun i => (G.digitIndex r hr (cd i), lb i)
  have hInjOn : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj h =>
    hinj i hi j hj (G.digitIndex_injective_iff hr (hcd i hi).le (hcd j hj).le (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → G.reindexedStepFamily C r α = 0 := by
    intro α hα
    by_cases h : G.insertIndex r α.1 < G.n
    · obtain ⟨i, hi, hci, hli⟩ := hcov _ h α.2
      exact absurd (Prod.ext (by simp only [e]; rw [hci, G.digitIndex_slotIndex hr α.1 h]) hli) (hα i hi)
    · show (C.S (G.n - G.insertIndex r α.1) α.2).toBoundedStep = 0
      rw [show G.n - G.insertIndex r α.1 = 0 by omega]
      exact C.chain_weight_zero_step _
  have ha : ∀ α, IsDecreasingProfile sc.n (G.reindexedStepFamily C r α) := fun α => C.chain_weight_isDecreasing _ _
  let J' : ∀ i, w.RationalApproximantFamily sc.ω (e i).2 (q i) sc.n (G.reindexedStepFamily C r (e i)) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun a'' => w.RationalApproximantFamily sc.ω (lb i) (q i) sc.n a'' G₀ G₀ e₀ sc.τ ε₀)
      (G.chainWeights_digitIndex C hr (cd i) (lb i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => cast_approximant_Y (G.chainWeights_digitIndex C hr (cd i) (lb i)).symm (J i)
  have key := w.good_combined_point_of_boxSum (sc := sc) s hcard (by nlinarith) e hInjOn (G.reindexedStepFamily C r) ha0 ha J' hω hε₀ Z hDataZ V
    hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ hLogRatioLeT (by push_cast; linarith)
    (by push_cast; linarith)
  simpa only [hY] using key

end ZeroEstimates.Field.ChainGluingData
