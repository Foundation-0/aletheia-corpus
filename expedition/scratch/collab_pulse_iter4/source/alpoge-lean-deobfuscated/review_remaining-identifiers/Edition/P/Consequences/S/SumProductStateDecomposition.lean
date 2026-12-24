/- Reading edition
Combines entropy splitting and lexicographic descent to partition a standard sum-product
state into terminal refinements while controlling the loss in weighted transfer cost.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

noncomputable section

namespace ArithmeticResults.SumProduct2
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace FiniteDistribution
variable {Ω α β γ : Type}

private theorem partition_entropy_eq_sum_neg_log_fibre_prob (μ : FiniteDistribution Ω) (X : Ω → α) :
    μ.partitionEntropy X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.hProb2 fun ω' => X ω' = X ω)) := by
  unfold partitionEntropy
  refine Finset.sum_image' _ fun ω _ => ?_
  have h : ∀ j ∈ μ.supp.filter (fun j => X j = X ω),
      -(μ.w j * Real.log (μ.hProb2 fun ω' => X ω' = X j)) =
        -(μ.w j * Real.log (μ.hProb2 fun ω' => X ω' = X ω)) := by
    intro j hj; rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp only [Real.negMulLog, hProb2, neg_mul]

private theorem partition_entropy_eq_of_fibres_iff_on_supp (μ : FiniteDistribution Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.partitionEntropy X = μ.partitionEntropy Y := by
  rw [partition_entropy_eq_sum_neg_log_fibre_prob, partition_entropy_eq_sum_neg_log_fibre_prob]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have : (μ.hProb2 fun ω' => X ω' = X ω) = μ.hProb2 fun ω' => Y ω' = Y ω := by
    unfold hProb2; rw [Finset.filter_congr fun ω' hOmegaMem18 => h ω hω ω' hOmegaMem18]
  rw [this]

private theorem uniform_prob_eq_card_filter_div_card3 (s : Finset Ω) (E : Ω → Prop) :
    (uniform2 s).hProb2 E = (#(s.filter E) : ℝ) / #s := by
  simp [hProb2, uniform2, div_eq_mul_inv]

private theorem uniform_is_probability {s : Finset Ω} (hs : s.Nonempty) : (uniform2 s).IsProbability := by
  refine ⟨fun _ => by simp [uniform2], ?_⟩
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  simp [uniform2]; field_simp

private theorem uniform_entropy_sum_on_saturated_subset (s u : Finset Ω) (Z : Ω → α) (hu : u ⊆ s) (hu0 : u.Nonempty)
    (hDataZ : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ u ↔ ω ∈ u)) :
    ∑ ω ∈ u, -((uniform2 s).w ω * Real.log ((uniform2 s).hProb2 fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) + (#u / #s : ℝ) * (uniform2 u).partitionEntropy Z := by
  have hs : (0:ℝ) < #s := by exact_mod_cast (hu0.mono hu).card_pos
  have hu' : (0:ℝ) < #u := by exact_mod_cast hu0.card_pos
  rw [partition_entropy_eq_sum_neg_log_fibre_prob, Finset.mul_sum]
  have key : ∀ ω ∈ u, -((uniform2 s).w ω * Real.log ((uniform2 s).hProb2 fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) / #u +
        (#u / #s : ℝ) * -((uniform2 u).w ω * Real.log ((uniform2 u).hProb2 fun ω' => Z ω' = Z ω)) := by
    intro ω hω
    have hf : s.filter (fun ω' => Z ω' = Z ω) = u.filter (fun ω' => Z ω' = Z ω) := by
      ext ω'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hDataZ ω (hu hω) ω' h1 h2).2 hω, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hu h1, h2⟩
    have hc : (0:ℝ) < #(u.filter fun ω' => Z ω' = Z ω) := by
      exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [hω]⟩
    rw [uniform_prob_eq_card_filter_div_card3, uniform_prob_eq_card_filter_div_card3, hf]
    have : (#(u.filter fun ω' => Z ω' = Z ω) / #s : ℝ) =
        (#u / #s) * (#(u.filter fun ω' => Z ω' = Z ω) / #u) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    simp only [uniform2, Real.negMulLog]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rfl

private theorem uniform_entropy_split [DecidableEq Ω] (s t : Finset Ω) (Z : Ω → α) (ht : t ⊆ s) (hNonempty19 : t.Nonempty)
    (hu0 : (s \ t).Nonempty) (hDataZ : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ t ↔ ω ∈ t)) :
    (uniform2 s).partitionEntropy Z = negMulLog (#t / #s) + negMulLog (#(s \ t) / #s) +
      (#t / #s : ℝ) * (uniform2 t).partitionEntropy Z + (#(s \ t) / #s : ℝ) * (uniform2 (s \ t)).partitionEntropy Z := by
  have h1 := uniform_entropy_sum_on_saturated_subset s t Z ht hNonempty19 hDataZ
  have h2 := uniform_entropy_sum_on_saturated_subset s (s \ t) Z Finset.sdiff_subset hu0 (fun ω hω ω' hOmegaMem18 he => by
    simp only [Finset.mem_sdiff, hω, hOmegaMem18, true_and]; exact not_congr (hDataZ ω hω ω' hOmegaMem18 he))
  rw [partition_entropy_eq_sum_neg_log_fibre_prob]
  change ∑ ω ∈ s, _ = _
  rw [← Finset.sum_sdiff ht, h1, h2]
  ring

private theorem uniform_cond_entropy_split [DecidableEq Ω] (s t : Finset Ω) (X : Ω → α) (Y : Ω → β) (ht : t ⊆ s)
    (hNonempty19 : t.Nonempty) (hu0 : (s \ t).Nonempty) :
    (uniform2 s).condEntropy X (fun ω => (Y ω, ω ∈ t)) =
      (#t / #s : ℝ) * (uniform2 t).condEntropy X Y + (#(s \ t) / #s : ℝ) * (uniform2 (s \ t)).condEntropy X Y := by
  have d1 : ∀ ω ∈ s, ∀ ω' ∈ s, (X ω', (Y ω', ω' ∈ t)) = (X ω, (Y ω, ω ∈ t)) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2.2) h)
  have d2 : ∀ ω ∈ s, ∀ ω' ∈ s, (Y ω', ω' ∈ t) = (Y ω, ω ∈ t) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2) h)
  unfold condEntropy
  rw [uniform_entropy_split s t _ ht hNonempty19 hu0 d1, uniform_entropy_split s t _ ht hNonempty19 hu0 d2]
  have e1 : (uniform2 t).partitionEntropy (fun ω => (X ω, (Y ω, ω ∈ t))) = (uniform2 t).partitionEntropy (fun ω => (X ω, Y ω)) :=
    partition_entropy_eq_of_fibres_iff_on_supp _ fun ω hω ω' hOmegaMem18 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := hOmegaMem18
      simp [Prod.ext_iff, h1, h2]
  have e2 : (uniform2 t).partitionEntropy (fun ω => (Y ω, ω ∈ t)) = (uniform2 t).partitionEntropy Y :=
    partition_entropy_eq_of_fibres_iff_on_supp _ fun ω hω ω' hOmegaMem18 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := hOmegaMem18
      simp [Prod.ext_iff, h1, h2]
  have hEntropyEq : (uniform2 (s \ t)).partitionEntropy (fun ω => (X ω, (Y ω, ω ∈ t))) =
      (uniform2 (s \ t)).partitionEntropy (fun ω => (X ω, Y ω)) :=
    partition_entropy_eq_of_fibres_iff_on_supp _ fun ω hω ω' hOmegaMem18 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 hOmegaMem18).2
      simp [Prod.ext_iff, h1, h2]
  have hEntropyIndicator : (uniform2 (s \ t)).partitionEntropy (fun ω => (Y ω, ω ∈ t)) = (uniform2 (s \ t)).partitionEntropy Y :=
    partition_entropy_eq_of_fibres_iff_on_supp _ fun ω hω ω' hOmegaMem18 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 hOmegaMem18).2
      simp [Prod.ext_iff, h1, h2]
  rw [e1, e2, hEntropyEq, hEntropyIndicator]; ring

private theorem cond_entropy_le_log_two_add_split (hE : EntropyBasics) (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (hNonzero : μ.supp.Nonempty) (X : Ω → α) (Y : Ω → β) (b : Ω → Prop) :
    μ.condEntropy X Y ≤ Real.log 2 + μ.condEntropy X (fun ω => (Y ω, b ω)) := by
  have hA := (hE μ X Y b hμ).2.2.2.2.2
  have hB := (hE μ b Y X hμ).2.2.2.2.2
  have h0 := (hE μ b (fun ω => (Y ω, X ω)) X hμ).1
  have h1 := (hE μ b Y X hμ).2.1
  have h2 := (hE μ b Y X hμ).2.2.1
  have hCondEntropySwap : μ.condEntropy (fun ω => (X ω, b ω)) Y = μ.condEntropy (fun ω => (b ω, X ω)) Y := by
    unfold condEntropy
    rw [partition_entropy_eq_of_fibres_iff_on_supp μ (X := fun ω => ((X ω, b ω), Y ω)) (Y := fun ω => ((b ω, X ω), Y ω))
      fun _ _ _ _ => by simp only [Prod.ext_iff]; tauto]
  have h3 : μ.partitionEntropy b ≤ Real.log 2 := h2.trans (by
    have hp := (hNonzero.image b).card_pos
    have hl := Finset.card_le_univ (μ.supp.image b)
    rw [Fintype.card_prop] at hl
    apply Real.log_le_log
    · norm_cast; convert hp
    · norm_cast; convert hl)
  rw [hCondEntropySwap, hB] at hA
  linarith

private theorem card_filter_product_eq_sum_card_filter (s : Finset α) (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    #((s ×ˢ t).filter p) = ∑ a ∈ s, #(t.filter fun y => p (a, y)) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

end FiniteDistribution

namespace SumProductState
variable {K : Type} [Field K] [NumberField K]

private def IsRefinementPartition (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : SumProductState K) (L : Finset (SumProductState K)) : Prop :=
  (∀ τ ∈ L, τ.IsStandard P A C ∧ σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F ∧
      (τ.IsStuck P A B C ε κ R₀ ∨ τ.IsSeparated2 P ∨ τ.HasFewRepresentations B C R₀)) ∧
    (L : Set (SumProductState K)).PairwiseDisjoint SumProductState.A' ∧ L.biUnion SumProductState.A' = σ.A'

private def weightedTransferCost (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : SumProductState K)
    (L : Finset (SumProductState K)) : ℝ :=
  ∑ τ ∈ L, (#τ.A' / #σ.A' : ℝ) * τ.transferCost P B C

private def bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) : ℤ :=
  ((P ×ˢ A ×ˢ A).sup fun t => (valuationOrder2 t.1 (t.2.2 - t.2.1)).toNat : ℕ)

private def relatedPairCount (C : Finset K) (σ : SumProductState K) : ℕ :=
  #((σ.A' ×ˢ σ.A').filter fun p => σ.lam.r p.1 p.2) + #((C ×ˢ C).filter fun p => σ.mu.r p.1 p.2) +
    #(((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter fun p => σ.F.r p.1 p.2)

private def remainingValuationDepth (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : SumProductState K) : ℕ :=
  ∑ q ∈ P, (bound P A + 1 - σ.n q).toNat

private theorem distance_potential_nonneg (hE : EntropyBasics) (P : Finset (HeightOneSpectrum (𝓞 K))) {B C : Finset K}
    (σ : SumProductState K) (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 0 ≤ σ.distancePotential P B C := by
  have hμ : (σ.extendedGroupLaw B C).IsProbability := FiniteDistribution.uniform_is_probability (hA.product (hB.product hC))
  unfold distancePotential
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    exact (hE _ _ _ (fun _ => ()) hμ).1

private theorem singleton_decomposition (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : SumProductState K) (hWitness : σ.IsStandard P A C) (hk : σ.IsStuck P A B C ε κ R₀ ∨ σ.IsSeparated2 P ∨ σ.HasFewRepresentations B C R₀) :
    IsRefinementPartition P A B C ε κ R₀ σ {σ} ∧ weightedTransferCost P B C σ {σ} = σ.transferCost P B C := by
  refine ⟨⟨fun τ hτ => ?_, by simp, by simp⟩, ?_⟩
  · rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨hWitness, le_rfl, le_rfl, le_rfl, le_rfl, hk⟩
  · have : (0 : ℝ) < #σ.A' := by exact_mod_cast hWitness.2.1.card_pos
    simp [weightedTransferCost, this.ne']

private theorem lift_decomposition_of_same_set (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ : SumProductState K) (L : Finset (SumProductState K)) (hL : IsRefinementPartition P A B C ε κ R₀ τ L) (hA : τ.A' = σ.A')
    (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F) :
    IsRefinementPartition P A B C ε κ R₀ σ L ∧ weightedTransferCost P B C σ L = weightedTransferCost P B C τ L := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨hEachTau, hSecondCond, hThirdCond, hFourthCond⟩ := hr
  refine ⟨⟨fun τ' hτ' => ?_, h2, h3.trans hA⟩, by simp only [weightedTransferCost, hA]⟩
  obtain ⟨a1, a2, a3, hIterTwoPowLe, hIterAckFiveLe, hIterAckSixLe⟩ := h1 τ' hτ'
  exact ⟨a1, hEachTau.trans a2, a3.trans hSecondCond, hIterTwoPowLe.trans hThirdCond, hIterAckFiveLe.trans hFourthCond, hIterAckSixLe⟩

private theorem union_decompositions (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ₁ τ₂ : SumProductState K) (L₁ L₂ : Finset (SumProductState K)) (h1 : IsRefinementPartition P A B C ε κ R₀ τ₁ L₁)
    (h2 : IsRefinementPartition P A B C ε κ R₀ τ₂ L₂) (hr1 : σ.n ≤ τ₁.n ∧ τ₁.lam ≤ σ.lam ∧ τ₁.mu ≤ σ.mu ∧ τ₁.F ≤ σ.F)
    (hRefines5 : σ.n ≤ τ₂.n ∧ τ₂.lam ≤ σ.lam ∧ τ₂.mu ≤ σ.mu ∧ τ₂.F ≤ σ.F) (hd : Disjoint τ₁.A' τ₂.A')
    (hu : τ₁.A' ∪ τ₂.A' = σ.A') (hn1 : τ₁.A'.Nonempty) (hn2 : τ₂.A'.Nonempty) :
    IsRefinementPartition P A B C ε κ R₀ σ (L₁ ∪ L₂) ∧ weightedTransferCost P B C σ (L₁ ∪ L₂) =
      (#τ₁.A' / #σ.A' : ℝ) * weightedTransferCost P B C τ₁ L₁ + (#τ₂.A' / #σ.A' : ℝ) * weightedTransferCost P B C τ₂ L₂ := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨hL2Spec, hL2Disjoint, hL2BiUnion⟩ := h2
  have hL1Sub : ∀ τ ∈ L₁, τ.A' ⊆ τ₁.A' := fun τ hτ => by
    rw [← a3]; exact Finset.subset_biUnion_of_mem SumProductState.A' hτ
  have hL2Sub : ∀ τ ∈ L₂, τ.A' ⊆ τ₂.A' := fun τ hτ => by
    rw [← hL2BiUnion]; exact Finset.subset_biUnion_of_mem SumProductState.A' hτ
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨x, hx⟩ := (a1 τ h₁).1.2.1
    exact Finset.disjoint_left.1 hd (hL1Sub τ h₁ hx) (hL2Sub τ h₂ hx)
  refine ⟨⟨fun τ hτ => ?_, ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hτ with hτ | hτ
    · obtain ⟨c1, c2, hCardLe73, hLamLe7, hMuLe10, hRest29⟩ := a1 τ hτ
      exact ⟨c1, hr1.1.trans c2, hCardLe73.trans hr1.2.1, hLamLe7.trans hr1.2.2.1, hMuLe10.trans hr1.2.2.2, hRest29⟩
    · obtain ⟨c1, c2, hCardLe73, hLamLe7, hMuLe10, hRest29⟩ := hL2Spec τ hτ
      exact ⟨c1, hRefines5.1.trans c2, hCardLe73.trans hRefines5.2.1, hLamLe7.trans hRefines5.2.2.1, hMuLe10.trans hRefines5.2.2.2, hRest29⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨a2, hL2Disjoint, fun τ hτ τ' hτ' _ => hd.mono (hL1Sub τ hτ) (hL2Sub τ' hτ')⟩
  · rw [Finset.union_biUnion, a3, hL2BiUnion, hu]
  · have hCardTau1Pos : (0 : ℝ) < #τ₁.A' := by exact_mod_cast hn1.card_pos
    have h2' : (0 : ℝ) < #τ₂.A' := by exact_mod_cast hn2.card_pos
    have hσ : (0 : ℝ) < #σ.A' := by
      rw [← hu]; exact_mod_cast (hn1.mono  Finset.subset_union_left).card_pos
    unfold weightedTransferCost
    rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr    rfl fun τ _ => ?_ <;> field_simp

private theorem depth_le_bound_of_not_injective (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : SumProductState K)
    (hA : σ.A' ⊆ A) (h : ¬ σ.IsSeparated2 P) : ∀ q ∈ P, σ.n q ≤ bound P A := by
  intro q hq
  by_contra hlt
  push Not at hlt
  apply h
  intro a ha a' ha' he
  have h1 := congrFun he q
  simp only [localBallFamily, hq, ite_true] at h1
  have h2 : a' ∈ {y : K | y = a ∨ σ.n q ≤ valuationOrder2 q (y - a)} := by rw [h1]; exact Or.inl rfl
  rcases h2 with h2 | h2
  · exact h2.symm
  · exfalso
    have hm : (q, a, a') ∈ P ×ˢ A ×ˢ A := by simp [hq, hA ha, hA ha']
    have := Finset.le_sup (f := fun t : HeightOneSpectrum (𝓞 K) × K × K => (valuationOrder2 t.1 (t.2.2 - t.2.1)).toNat) hm
    have h3 : valuationOrder2 q (a' - a) ≤ bound P A :=
      calc valuationOrder2 q (a' - a) ≤ ((valuationOrder2 q (a' - a)).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ _ := by unfold bound; exact_mod_cast this
    omega

private theorem cond_entropy_eq_of_same_fibres {Ω α β β' : Type} (μ : FiniteDistribution Ω) (X : Ω → α) {Y : Ω → β} {Y' : Ω → β'}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω' = Y ω ↔ Y' ω' = Y' ω) : μ.condEntropy X Y = μ.condEntropy X Y' := by
  unfold FiniteDistribution.condEntropy
  rw [FiniteDistribution.partition_entropy_eq_of_fibres_iff_on_supp μ (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, Y' ω)) fun ω hω ω' hOmegaMem18 => by
      simp only [Prod.mk.injEq, h ω hω ω' hOmegaMem18], FiniteDistribution.partition_entropy_eq_of_fibres_iff_on_supp μ h]

private theorem distance_potential_eq_of_agreement (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ τ : SumProductState K)
    (hA : τ.A' = σ.A') (hres : localBallFamily P τ.n = localBallFamily P σ.n)
    (hl : ∀ a ∈ σ.A', ∀ a' ∈ σ.A', τ.lam.r a a' ↔ σ.lam.r a a')
    (hm : ∀ c ∈ C, ∀ c' ∈ C, τ.mu.r c c' ↔ σ.mu.r c c')
    (hF : ∀ x ∈ σ.A' ×ˢ C, ∀ y ∈ σ.A' ×ˢ C, τ.F.r x y ↔ σ.F.r x y) : τ.distancePotential P B C = σ.distancePotential P B C := by
  have hLawEq : τ.extendedGroupLaw B C = σ.extendedGroupLaw B C := by unfold SumProductState.extendedGroupLaw; rw [hA]
  have hs : ∀ ω ∈ (σ.extendedGroupLaw B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [SumProductState.extendedGroupLaw, FiniteDistribution.uniform2] using hω
  have hCondLamEq : (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk τ.lam ω.1) =
      (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) :=
    cond_entropy_eq_of_same_fibres _ _ fun ω hω ω' hOmegaMem18 => by
      rw [Quotient.eq, Quotient.eq]; exact hl _ (hs ω' hOmegaMem18).1 _ (hs ω hω).1
  have hCondMuEq : (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk τ.mu ω.2.2) =
      (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) :=
    cond_entropy_eq_of_same_fibres _ _ fun ω hω ω' hOmegaMem18 => by
      rw [Quotient.eq, Quotient.eq]; exact hm _ (hs ω' hOmegaMem18).2.2 _ (hs ω hω).2.2
  have hCondFEq : (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk τ.F (ω.1, ω.2.2)) =
      (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
    cond_entropy_eq_of_same_fibres _ _ fun ω hω ω' hOmegaMem18 => by
      rw [Quotient.eq, Quotient.eq]
      exact hF (ω'.1, ω'.2.2) (Finset.mem_product.2 ⟨(hs ω' hOmegaMem18).1, (hs ω' hOmegaMem18).2.2⟩) (ω.1, ω.2.2)
        (Finset.mem_product.2 ⟨(hs ω hω).1, (hs ω hω).2.2⟩)
  unfold distancePotential
  rw [hLawEq, hres, hCondLamEq, hCondMuEq, hCondFEq]

private theorem lex_lt_of_refinement_progress (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ τ : SumProductState K)
    (hA : τ.A' = σ.A') (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F)
    (hle : ∀ q ∈ P, σ.n q ≤ bound P A)
    (h : τ.distancePotential P B C < σ.distancePotential P B C ∨ ∃ q ∈ P, τ.n = Function.update σ.n q (σ.n q + 1)) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (#τ.A', relatedPairCount C τ, remainingValuationDepth P A τ)
      (#σ.A', relatedPairCount C σ, remainingValuationDepth P A σ) := by
  obtain ⟨hn, hl, hm, hF⟩ := hr
  have s1 : (τ.A' ×ˢ τ.A').filter (fun p => τ.lam.r p.1 p.2) ⊆
      (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hl hx.2⟩
  have s2 : (C ×ˢ C).filter (fun p => τ.mu.r p.1 p.2) ⊆ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hm hx.2⟩
  have hFilterSub : ((τ.A' ×ˢ C) ×ˢ (τ.A' ×ˢ C)).filter (fun p => τ.F.r p.1 p.2) ⊆
      ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hF hx.2⟩
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have hCardLe73 := Finset.card_le_card hFilterSub
  have hRelatedPairCountLe : relatedPairCount C τ ≤ relatedPairCount C σ := by unfold relatedPairCount; omega
  have hnl : ∀ q ∈ P, (bound P A + 1 - τ.n q).toNat ≤ (bound P A + 1 - σ.n q).toNat :=
    fun q _ => by have : σ.n q ≤ τ.n q := hn q; omega
  have hstrict : (∃ q ∈ P, σ.n q < τ.n q) → remainingValuationDepth P A τ < remainingValuationDepth P A σ := by
    rintro ⟨q, hq, hlt⟩
    exact Finset.sum_lt_sum hnl ⟨q, hq, by have := hle q hq; omega⟩
  rw [hA]
  rcases lt_or_eq_of_le hRelatedPairCountLe with hlt | heq
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  rw [heq]
  refine Prod.Lex.right _ (Prod.Lex.right _ (hstrict ?_))
  rcases h with hLeft | ⟨q, hq, hqEq3⟩
  · by_contra hno
    push Not at hno
    have hneq : ∀ q ∈ P, τ.n q = σ.n q := fun q hq => le_antisymm (hno q hq) (hn q)
    have hres : localBallFamily P τ.n = localBallFamily P σ.n := by
      funext x q
      unfold localBallFamily
      split_ifs with hq
      · rw [hneq q hq]
      · rfl
    unfold relatedPairCount at heq
    have hEqS1 := Finset.eq_of_subset_of_card_le s1 (by omega)
    have E2 := Finset.eq_of_subset_of_card_le s2 (by omega)
    have hEqSub := Finset.eq_of_subset_of_card_le hFilterSub (by omega)
    refine absurd (distance_potential_eq_of_agreement P B C σ τ hA hres ?_ ?_ ?_) hLeft.ne
    · intro a ha a' ha'
      refine ⟨fun h => hl h, fun h => ?_⟩
      have hx : (a, a') ∈ (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, ha'⟩, h⟩
      rw [← hEqS1] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro c hc c' hc'
      refine ⟨fun h => hm h, fun h => ?_⟩
      have hx : (c, c') ∈ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, hc'⟩, h⟩
      rw [← E2] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro x hx y hy
      refine ⟨fun h => hF h, fun h => ?_⟩
      have hz : (x, y) ∈ ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, h⟩
      rw [← hEqSub] at hz
      exact (Finset.mem_filter.1 hz).2
  · exact ⟨q, hq, by rw [hqEq3, Function.update_self]; omega⟩

private theorem standard_restrict (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (σ : SumProductState K)
    (hWitness : σ.IsStandard P A C) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) :
    ({ σ with A' := D } : SumProductState K).IsStandard P A C := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hWitness
  exact ⟨hD.trans h1, hD0, fun a ha a' ha' c hc c' hc' h => h3 a (hD ha) a' (hD ha') c hc c' hc' h,
    fun a ha a' ha' c hc c' hc' h h' => h4 a (hD ha) a' (hD ha') c hc c' hc' h h',
    fun a ha a' ha' c hc h => h5 a (hD ha) a' (hD ha') c hc h⟩

private theorem small_fibres_of_pointwise_bound (B C : Finset K) (R₀ : ℕ) (σ : SumProductState K)
    (h : ∀ a ∈ σ.A', #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.hRep4 C a p.2 < R₀)) : σ.HasFewRepresentations B C R₀ := by
  unfold HasFewRepresentations
  rw [FiniteDistribution.card_filter_product_eq_sum_card_filter, Finset.mul_sum, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum h

private theorem small_fibres_on_bad_locus (B C : Finset K) (R₀ : ℕ) (σ : SumProductState K) :
    ({ σ with A' := σ.badLocus B C R₀ } : SumProductState K).HasFewRepresentations B C R₀ := by
  refine small_fibres_of_pointwise_bound B C R₀ _ fun _ ha => ?_
  have hb := (Finset.mem_filter.1 ha).2
  refine hb.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) hp.2⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
  exact ⟨⟨Finset.filter_subset _ _ hx.1.1, hx.1.2⟩, hx.2⟩

private theorem small_fibres_of_subset_bad_locus (B C : Finset K) (R₀ : ℕ) (σ : SumProductState K) (h : σ.A' ⊆ σ.badLocus B C R₀) :
    σ.HasFewRepresentations B C R₀ :=
  small_fibres_of_pointwise_bound B C R₀ σ fun _ ha => (Finset.mem_filter.1 (h ha)).2

private theorem cond_entropy_split_bounds (hE : EntropyBasics) {α β : Type} (B C : Finset K) (σ : SumProductState K) (D : Finset K)
    (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (hSizePos2 : (σ.A' \ D).Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (X : K × K × K → α) (Y : K × K × K → β) :
    (σ.extendedGroupLaw B C).condEntropy X Y ≤ Real.log 2 + (#D / #σ.A' : ℝ) * (FiniteDistribution.uniform2 (D ×ˢ B ×ˢ C)).condEntropy X Y +
        (#(σ.A' \ D) / #σ.A' : ℝ) * (FiniteDistribution.uniform2 ((σ.A' \ D) ×ˢ B ×ˢ C)).condEntropy X Y ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * (FiniteDistribution.uniform2 ((σ.A' \ D) ×ˢ B ×ˢ C)).condEntropy X Y ≤
        (σ.extendedGroupLaw B C).condEntropy X Y := by
  have hs : σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C = (σ.A' \ D) ×ˢ B ×ˢ C := by
    ext ⟨a, b, c⟩; simp only [Finset.mem_sdiff, Finset.mem_product]; tauto
  have ht : D ×ˢ B ×ˢ C ⊆ σ.A' ×ˢ B ×ˢ C := Finset.product_subset_product_left hD
  have hNonempty19 : (D ×ˢ B ×ˢ C).Nonempty := hD0.product (hB.product hC)
  have hu0 : (σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C).Nonempty := by rw [hs]; exact hSizePos2.product (hB.product hC)
  have hCardSigmaPos : (0 : ℝ) < #σ.A' := by exact_mod_cast (hD0.mono hD).card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hCCardPos : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have p1 : (#(D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #D / #σ.A' := by
    simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have p2 : (#(σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #(σ.A' \ D) / #σ.A' := by
    rw [hs]; simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have hProb := FiniteDistribution.uniform_is_probability (hNonempty19.mono ht)
  have split := FiniteDistribution.uniform_cond_entropy_split _ _ X Y ht hNonempty19 hu0
  rw [p1, p2, hs] at split
  have h1 := FiniteDistribution.cond_entropy_le_log_two_add_split hE _ hProb (hNonempty19.mono ht) X Y (· ∈ D ×ˢ B ×ˢ C)
  have h2 := (hE (FiniteDistribution.uniform2 (σ.A' ×ˢ B ×ˢ C)) X Y (fun ω => (Y ω, ω ∈ D ×ˢ B ×ˢ C)) hProb).2.2.2.1
    fun _ _ _ _ h => congrArg Prod.fst h
  have h3 := (hE (FiniteDistribution.uniform2 (D ×ˢ B ×ˢ C)) X Y X (FiniteDistribution.uniform_is_probability hNonempty19)).1
  have h4 : (0 : ℝ) ≤ #D / #σ.A' := by positivity
  show (FiniteDistribution.uniform2 (σ.A' ×ˢ B ×ˢ C)).condEntropy X Y ≤ _ ∧ _ ≤ (FiniteDistribution.uniform2 (σ.A' ×ˢ B ×ˢ C)).condEntropy X Y
  rw [split] at h1 h2
  exact ⟨by linarith, by nlinarith [mul_nonneg h4 h3]⟩

private theorem transfer_cost_le_weighted_split (hE : EntropyBasics) (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K)
    (σ : SumProductState K) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (hSizePos2 : (σ.A' \ D).Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    σ.transferCost P B C ≤ (#D / #σ.A' : ℝ) * ({ σ with A' := D } : SumProductState K).transferCost P B C +
        (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : SumProductState K).transferCost P B C + 2 * Real.log 2 ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : SumProductState K).distancePotential P B C ≤ σ.distancePotential P B C := by
  obtain ⟨a1, -⟩ := cond_entropy_split_bounds hE B C σ D hD hD0 hSizePos2 hB hC (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1))
  obtain ⟨a2, -⟩ := cond_entropy_split_bounds hE B C σ D hD hD0 hSizePos2 hB hC (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
  obtain ⟨-, hFirstBound23⟩ := cond_entropy_split_bounds hE B C σ D hD hD0 hSizePos2 hB hC (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1)
  obtain ⟨-, hSecondBound24⟩ := cond_entropy_split_bounds hE B C σ D hD hD0 hSizePos2 hB hC (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1)
  obtain ⟨-, hLamBound11⟩ := cond_entropy_split_bounds hE B C σ D hD hD0 hSizePos2 hB hC (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
  obtain ⟨-, hMuSplit⟩ := cond_entropy_split_bounds hE B C σ D hD hD0 hSizePos2 hB hC (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
  obtain ⟨-, hFSplit⟩ := cond_entropy_split_bounds hE B C σ D hD hD0 hSizePos2 hB hC (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
  constructor
  · simp only [transferCost, extendedGroupLaw] at *; linarith
  · simp only [distancePotential, extendedGroupLaw, mul_add] at *; linarith

end SumProductState

open SumProductState in
private theorem exists_decomposition_cost_bound (hE : EntropyBasics) (ε κ : ℝ) (R₀ : ℕ) {K : Type} [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (hε : 0 < ε) (hκ : 0 < κ)
    (hB : B.Nonempty) (hC : C.Nonempty) (σ : SumProductState K) (hWitness : σ.IsStandard P A C) :
    ∃ L, IsRefinementPartition P A B C ε κ R₀ σ L ∧
      σ.transferCost P B C - ε * σ.distancePotential P B C - 4 * Real.log 2 / κ ≤ weightedTransferCost P B C σ L := by
  induction σ using (InvImage.wf (fun σ : SumProductState K => (#σ.A', relatedPairCount C σ, remainingValuationDepth P A σ))
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))).induction
    with
  | _ σ ih =>
  have hc0 : 0 ≤ 4 * Real.log 2 / κ := by positivity
  by_cases hk : σ.IsStuck P A B C ε κ R₀ ∨ σ.IsSeparated2 P ∨ σ.HasFewRepresentations B C R₀
  · obtain ⟨h1, h2⟩ := singleton_decomposition P A B C ε κ R₀ σ hWitness hk
    refine ⟨{σ}, h1, ?_⟩
    have := distance_potential_nonneg hE P σ hWitness.2.1 hB hC
    rw [h2]; nlinarith
  obtain ⟨hS, hNotSeparated, hXD⟩ : ¬ σ.IsStuck P A B C ε κ R₀ ∧ ¬ σ.IsSeparated2 P ∧ ¬ σ.HasFewRepresentations B C R₀ := by tauto
  have hle := depth_le_bound_of_not_injective P A σ hWitness.1 hNotSeparated
  have hCollision : ∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ localBallFamily P σ.n a = localBallFamily P σ.n a' := by
    by_contra h
    push Not at h
    exact hNotSeparated fun a ha a' ha' he => by_contra fun hNonzero => h a ha a' ha' hNonzero he
  by_cases hSplitExists : ∃ τ₁ τ₂, IsGoodSplit P A B C σ τ₁ τ₂ ε
  · obtain ⟨τ₁, τ₂, ⟨hv1, hv2, hd, hu, hr⟩, hl, hp⟩ := hSplitExists
    have hr1 := hr τ₁ (by simp)
    have hRefines5 := hr τ₂ (by simp)
    have hCardPos11 : (0 : ℝ) < #σ.A' := by exact_mod_cast hWitness.2.1.card_pos
    rcases hv2 with hTau2Empty | hv2
    · have hA1 : τ₁.A' = σ.A' := by rw [← hu, hTau2Empty, Finset.union_empty]
      have hlt := lex_lt_of_refinement_progress P A B C σ τ₁ hA1 hr1 hle (by
        rcases hp with hp | ⟨-, -, -, -, -, hq⟩
        · left; simpa [mean2, hA1, hTau2Empty, hCardPos11.ne'] using hp
        · exact Or.inr hq)
      obtain ⟨L, hL, hm⟩ := ih τ₁ hlt hv1
      obtain ⟨hL', he⟩ := lift_decomposition_of_same_set    P A B C ε κ R₀ σ τ₁ L hL hA1 hr1
      refine ⟨L, hL', ?_⟩
      rw [he]
      simp only [mean2, hA1, hTau2Empty, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero,
        div_self hCardPos11.ne', one_mul] at hl
      linarith
    · have hn1 := hv1.2.1
      have hn2 := hv2.2.1
      have hs1 : τ₁.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => by
          obtain ⟨x, hx⟩ := hn2
          exact Finset.disjoint_left.1 hd (h ▸ Finset.mem_union_right _ hx) hx⟩
      have hStrictSubset : τ₂.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => by
          obtain ⟨x, hx⟩ := hn1
          exact Finset.disjoint_right.1 hd (h ▸ Finset.mem_union_left _ hx) hx⟩
      obtain ⟨L₁, hL₁, hm₁⟩ := ih τ₁ (Prod.Lex.left _ _ (Finset.card_lt_card hs1)) hv1
      obtain ⟨L₂, hL₂, hm₂⟩ := ih τ₂ (Prod.Lex.left _ _ (Finset.card_lt_card hStrictSubset)) hv2
      obtain ⟨h, hsum⟩ := union_decompositions P A B C ε κ R₀ σ τ₁ τ₂ L₁ L₂ hL₁ hL₂ hr1 hRefines5 hd hu hn1 hn2
      refine ⟨L₁ ∪ L₂, h, ?_⟩
      rw [hsum]
      have hp1 : (0 : ℝ) ≤ #τ₁.A' / #σ.A' := by positivity
      have hp2 : (0 : ℝ) ≤ #τ₂.A' / #σ.A' := by positivity
      have hPAux3 : (#τ₁.A' / #σ.A' : ℝ) + #τ₂.A' / #σ.A' = 1 := by
        rw [← add_div, div_eq_one_iff_eq hCardPos11.ne', ← hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
      unfold mean2 at hl
      nlinarith [mul_le_mul_of_nonneg_left hm₁ hp1, mul_le_mul_of_nonneg_left hm₂ hp2]
  · have hBadLarge : κ / 2 * #σ.A' ≤ #(σ.badLocus B C R₀) := by
      by_contra h
      push Not at h
      exact hS ⟨hWitness, hCollision, h, fun τ₁ τ₂ hc => hSplitExists ⟨τ₁, τ₂, hc⟩⟩
    have hCardPos11 : (0 : ℝ) < #σ.A' := by exact_mod_cast hWitness.2.1.card_pos
    have hBadSub : σ.badLocus B C R₀ ⊆ σ.A' := Finset.filter_subset _ _
    have hD0 : (σ.badLocus B C R₀).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < #(σ.badLocus B C R₀) := lt_of_lt_of_le (by positivity) hBadLarge
      exact_mod_cast this
    have hSizePos2 : (σ.A' \ σ.badLocus B C R₀).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hXD (small_fibres_of_subset_bad_locus B C R₀ σ h)
    have hRestrict := standard_restrict P A C σ hWitness _ hBadSub hD0
    have hRestrictDiff := standard_restrict P A C σ hWitness _ Finset.sdiff_subset hSizePos2
    obtain ⟨remainingPieces, hIhMid, hIhLast⟩ := ih { σ with A' := σ.A' \ σ.badLocus B C R₀ }
      (Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset hBadSub hD0))) hRestrictDiff
    obtain ⟨hs1, hStrictSubset⟩ := singleton_decomposition P A B C ε κ R₀ _ hRestrict (Or.inr (Or.inr (small_fibres_on_bad_locus B C R₀ σ)))
    obtain ⟨h, hsum⟩ := union_decompositions P A B C ε κ R₀ σ _ _ _ remainingPieces hs1 hIhMid
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hBadSub) hD0 hSizePos2
    refine ⟨_, h, ?_⟩
    rw [hsum, hStrictSubset]
    obtain ⟨hc1, hc2⟩ := transfer_cost_le_weighted_split hE P B C σ _ hBadSub hD0 hSizePos2 hB hC
    have hRatioNonneg : (0 : ℝ) ≤ #(σ.A' \ σ.badLocus B C R₀) / #σ.A' := by positivity
    have hPAux3 : (#(σ.badLocus B C R₀) / #σ.A' : ℝ) + #(σ.A' \ σ.badLocus B C R₀) / #σ.A' = 1 := by
      rw [← add_div, div_eq_one_iff_eq hCardPos11.ne', ← Nat.cast_add, add_comm, Finset.card_sdiff_add_card_eq_card hBadSub]
    have hBadRatioGe : κ / 2 ≤ (#(σ.badLocus B C R₀) / #σ.A' : ℝ) := by rw [le_div_iff₀ hCardPos11]; exact hBadLarge
    have hLogTwoLe : 2 * Real.log 2 ≤ 4 * Real.log 2 / κ * (#(σ.badLocus B C R₀) / #σ.A' : ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc 2 * Real.log 2 = 4 * Real.log 2 / κ * (κ / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hBadRatioGe (by positivity)
    have hFilteredState := distance_potential_nonneg hE P ({ σ with A' := σ.A' \ σ.badLocus B C R₀ } : SumProductState K) hSizePos2 hB hC
    nlinarith [mul_le_mul_of_nonneg_left hIhLast hRatioNonneg, mul_le_mul_of_nonneg_left hc2 hε.le]

theorem sum_product_state_decomposition : DecompositionLemma := by
  intro hE ε κ R₀ K _ _ P A B C σ₀ hε hκ _ hB hC _ hWitness
  obtain ⟨L, ⟨h1, h2, h3⟩, h4⟩ := exists_decomposition_cost_bound hE ε κ R₀ P A B C hε hκ hB hC σ₀ hWitness
  exact ⟨L, h1, h2, h3, h4⟩

end ArithmeticResults.SumProduct2
