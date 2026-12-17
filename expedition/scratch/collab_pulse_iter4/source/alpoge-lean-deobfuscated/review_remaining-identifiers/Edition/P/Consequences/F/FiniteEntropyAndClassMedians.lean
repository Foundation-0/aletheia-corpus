/- Reading edition
Constructs integer medians in equivalence classes and uses conditional entropy to
control binary observations. Applying the result to valuation orders in a stuck
sum-product state translates separation of two copies into a valuation scale.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain
public import P.Consequences.F.FiniteConditionalEntropyLaws

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace FiniteDistribution
variable {Ω Ω' α β β' γ : Type}

private lemma entropy_eq_sum_over_support (μ : FiniteDistribution Ω) (X : Ω → α) :
    μ.partitionEntropy X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.hProb2 fun ω' => X ω' = X ω)) := by
  unfold partitionEntropy
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  calc negMulLog (μ.hProb2 fun ω => X ω = x)
      = ∑ ω ∈ μ.supp with X ω = x, -(μ.w ω * Real.log (μ.hProb2 fun ω' => X ω' = x)) := by
        simp only [negMulLog, neg_mul, sum_neg_distrib, ← sum_mul]; rfl
    _ = _ := sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

private lemma entropy_eq_of_mutual_determination (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) (h₁ : μ.IsDeterminedBy X Y)
    (h₂ : μ.IsDeterminedBy Y X) : μ.partitionEntropy X = μ.partitionEntropy Y := by
  rw [entropy_eq_sum_over_support, entropy_eq_sum_over_support]
  refine sum_congr rfl fun ω hω => ?_
  have : (μ.hProb2 fun ω' => X ω' = X ω) = μ.hProb2 fun ω' => Y ω' = Y ω := by
    unfold hProb2
    rw [filter_congr fun ω' hOmegaMem19 => ⟨h₁ ω' hOmegaMem19 ω hω, h₂ ω' hOmegaMem19 ω hω⟩]
  rw [this]

private lemma conditional_entropy_refinement_diff (μ : FiniteDistribution Ω) (X : Ω → α) (W : Ω → β) (W' : Ω → β') (Z : Ω → γ)
    (h₁ : μ.IsDeterminedBy (fun ω => (X ω, W ω)) Z) (h₂ : μ.IsDeterminedBy W' fun ω => (W ω, Z ω))
    (h₃ : μ.IsDeterminedBy (fun ω => (W ω, Z ω)) W') : μ.condEntropy X W - μ.condEntropy X W' = μ.condEntropy Z W := by
  unfold condEntropy
  have e₁ : μ.partitionEntropy (fun ω => (X ω, W ω)) = μ.partitionEntropy fun ω => (X ω, W ω, Z ω) :=
    entropy_eq_of_mutual_determination _ _ _ (fun ω hω ω' hOmegaMem19 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2, h₁ ω hω ω' hOmegaMem19 (by simp only [Prod.mk.injEq]; exact ⟨h.1, h.2⟩)⟩)
      fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have e₂ : μ.partitionEntropy (fun ω => (X ω, W' ω)) = μ.partitionEntropy fun ω => (X ω, W ω, Z ω) :=
    entropy_eq_of_mutual_determination _ _ _ (fun ω hω ω' hOmegaMem19 h => by
        simp only [Prod.mk.injEq] at h ⊢
        have h' := h₂ ω hω ω' hOmegaMem19 h.2
        simp only [Prod.mk.injEq] at h'
        exact ⟨h.1, h'⟩)
      fun ω hω ω' hOmegaMem19 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h₃ ω hω ω' hOmegaMem19 (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)⟩
  have e₃ : μ.partitionEntropy W' = μ.partitionEntropy fun ω => (Z ω, W ω) :=
    entropy_eq_of_mutual_determination _ _ _ (fun ω hω ω' hOmegaMem19 h => by
        have h' := h₂ ω hω ω' hOmegaMem19 h
        simp only [Prod.mk.injEq] at h' ⊢
        exact ⟨h'.2, h'.1⟩)
      fun ω hω ω' hOmegaMem19 h => by
        simp only [Prod.mk.injEq] at h
        exact h₃ ω hω ω' hOmegaMem19 (by simp only [Prod.mk.injEq]; exact ⟨h.2, h.1⟩)
  rw [e₁, e₂, e₃]
  ring

private lemma prob_eq_of_iff_on_support (μ : FiniteDistribution Ω) {E F : Ω → Prop} (h : ∀ ω ∈ μ.supp, E ω ↔ F ω) :
    μ.hProb2 E = μ.hProb2 F := by
  unfold hProb2
  rw [filter_congr h]

private lemma sum_weighted_const_eq {s : Finset Ω} {v : Ω → ℝ} (hWitness : ∑ x ∈ s, v x = 1) (g : Ω → ℝ) (c : ℝ)
    (h : ∀ x, g x = v x * c) : ∑ x ∈ s, g x = c := by
  simp only [h, ← sum_mul, hWitness, one_mul]

private lemma prod_prob_snd (μ : FiniteDistribution Ω) (ν : FiniteDistribution Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (E : Ω' → Prop) :
    (μ.abelianProd ν).hProb2 (fun ω => E ω.2) = ν.hProb2 E := by
  simp only [hProb2, FiniteDistribution.abelianProd, sum_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : E y
  · simp only [hy, ite_true]
    exact sum_weighted_const_eq hμ _ _ fun x => by ring
  · simp [hy]

private lemma prod_entropy_fst (μ : FiniteDistribution Ω) (ν : FiniteDistribution Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) :
    (μ.abelianProd ν).partitionEntropy (fun ω => X ω.1) = μ.partitionEntropy X := by
  rw [entropy_eq_sum_over_support, entropy_eq_sum_over_support]
  have hp : ∀ ω : Ω × Ω', ((μ.abelianProd ν).hProb2 fun ω' => X ω'.1 = X ω.1) = μ.hProb2 fun ω' => X ω' = X ω.1 := by
    intro ω
    simp only [hProb2, FiniteDistribution.abelianProd, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : X x = X ω.1
    · simp only [hx, ite_true]
      exact sum_weighted_const_eq hν _ _ fun y => by ring
    · simp [hx]
  simp only [hp]
  simp only [FiniteDistribution.abelianProd, sum_product]
  exact sum_congr rfl fun x _ => sum_weighted_const_eq hν _ _ fun y => by ring

private lemma prod_entropy_snd (μ : FiniteDistribution Ω) (ν : FiniteDistribution Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (Y : Ω' → α) :
    (μ.abelianProd ν).partitionEntropy (fun ω => Y ω.2) = ν.partitionEntropy Y := by
  rw [entropy_eq_sum_over_support, entropy_eq_sum_over_support]
  have hp : ∀ ω : Ω × Ω', ((μ.abelianProd ν).hProb2 fun ω' => Y ω'.2 = Y ω.2) = ν.hProb2 fun ω' => Y ω' = Y ω.2 :=
    fun ω => prod_prob_snd μ ν hμ fun ω' => Y ω' = Y ω.2
  simp only [hp]
  simp only [FiniteDistribution.abelianProd, sum_product_right]
  exact sum_congr rfl fun y _ => sum_weighted_const_eq hμ _ _ fun x => by ring

private lemma prod_cond_entropy_fst (μ : FiniteDistribution Ω) (ν : FiniteDistribution Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) (Y : Ω → β) :
    (μ.abelianProd ν).condEntropy (fun ω => X ω.1) (fun ω => Y ω.1) = μ.condEntropy X Y :=
  congrArg₂ (· - ·) (prod_entropy_fst μ ν hν fun ω => (X ω, Y ω)) (prod_entropy_fst μ ν hν Y)

private lemma prod_cond_entropy_snd (μ : FiniteDistribution Ω) (ν : FiniteDistribution Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (X : Ω' → α) (Y : Ω' → β) :
    (μ.abelianProd ν).condEntropy (fun ω => X ω.2) (fun ω => Y ω.2) = ν.condEntropy X Y :=
  congrArg₂ (· - ·) (prod_entropy_snd μ ν hμ fun ω => (X ω, Y ω)) (prod_entropy_snd μ ν hμ Y)

private lemma prod_expectation_snd (μ : FiniteDistribution Ω) (ν : FiniteDistribution Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (g : Ω' → ℝ) :
    (μ.abelianProd ν).expect2 (fun ω => g ω.2) = ν.expect2 g := by
  simp only [expect2, FiniteDistribution.abelianProd, sum_product_right]
  exact sum_congr rfl fun y _ => sum_weighted_const_eq hμ _ _ fun x => by ring

private lemma expectation_nonneg {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ μ.expect2 g :=
  sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hg ω)

private lemma uniform_is_probability {s : Finset Ω} (hs : s.Nonempty) : (uniform2 s).IsProbability := by
  refine ⟨fun _ => by simp only [uniform2]; positivity, ?_⟩
  simp only [uniform2, sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hs.card_pos.ne')

private lemma prod_is_probability {μ : FiniteDistribution Ω} {ν : FiniteDistribution Ω'} (hμ : μ.IsProbability) (hν : ν.IsProbability) : (μ.abelianProd ν).IsProbability := by
  refine ⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩
  simp only [FiniteDistribution.abelianProd, sum_product, ← mul_sum, hν.2, mul_one, hμ.2]

private lemma uniform_prob_eq_card_ratio (s : Finset Ω) (E : Ω → Prop) : (uniform2 s).hProb2 E = #(s.filter E) / #s := by
  simp only [hProb2, uniform2, sum_const, nsmul_eq_mul, mul_one_div]

private lemma holds_on_support_of_prob_one {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω)
    {E : Ω → Prop} (h : μ.hProb2 E = 1) : ∀ ω ∈ μ.supp, E ω := by
  intro ω hω
  by_contra hE
  have hsplit := sum_filter_add_sum_filter_not μ.supp E μ.w
  have hnot : 0 < ∑ x ∈ μ.supp with ¬ E x, μ.w x :=
    sum_pos' (fun x hx => (hpos x (mem_filter.1 hx).1).le) ⟨ω, mem_filter.2 ⟨hω, hE⟩, hpos ω hω⟩
  unfold hProb2 at h
  linarith [hμ.2]

end FiniteDistribution

private lemma exists_integer_median {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∃ m : ℤ, 2 * #(s.filter (m < f ·)) ≤ #s ∧ 2 * #(s.filter (f · < m)) ≤ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, by simp⟩
  let T := (s.image f).filter fun t => #s ≤ 2 * #(s.filter (f · ≤ t))
  have hT : T.Nonempty := by
    refine ⟨(s.image f).max' (hs.image f), mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    rw [filter_true_of_mem fun x hx => le_max' _ _ (mem_image_of_mem f hx)]
    omega
  have hMinMem := mem_filter.1 (T.min'_mem hT)
  refine ⟨T.min' hT, ?_, ?_⟩
  · have h := card_filter_add_card_filter_not (s := s) fun x => f x ≤ T.min' hT
    simp only [not_le] at h
    omega
  · by_cases hex : ∃ x ∈ s, f x < T.min' hT
    · let U := (s.filter (f · < T.min' hT)).image f
      have hU : U.Nonempty := by
        obtain ⟨x, hx, hlt⟩ := hex
        exact ⟨f x, mem_image_of_mem f (mem_filter.2 ⟨hx, hlt⟩)⟩
      obtain ⟨x, hx, hxt⟩ := mem_image.1 (U.max'_mem hU)
      have htm : U.max' hU < T.min' hT := hxt ▸ (mem_filter.1 hx).2
      have heq : s.filter (f · < T.min' hT) = s.filter (f · ≤ U.max' hU) :=
        filter_congr fun y hy => ⟨fun h => le_max' _ _ (mem_image_of_mem f (mem_filter.2 ⟨hy, h⟩)),
          fun h => lt_of_le_of_lt h htm⟩
      have hnot : ¬ #s ≤ 2 * #(s.filter (f · ≤ U.max' hU)) := fun h =>
        (not_le.2 htm) (T.min'_le _ (mem_filter.2 ⟨hxt ▸ mem_image_of_mem f (mem_filter.1 hx).1, h⟩))
      rw [heq]
      omega
    · push Not at hex
      rw [filter_false_of_mem fun x hx => not_lt.2 (hex x hx)]
      simp

private def integerMedian {ι : Type} (s : Finset ι) (f : ι → ℤ) : ℤ := (exists_integer_median s f).choose

private lemma class_median_eq_of_rel {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) {x y : ι}
    (h : r.r x y) : integerMedian (s.filter (r.r x ·)) f = integerMedian (s.filter (r.r y ·)) f := by
  congr 1
  exact filter_congr fun z _ => ⟨fun hz => r.iseqv.trans (r.iseqv.symm h) hz, fun hz => r.iseqv.trans h hz⟩

private lemma class_median_tail_prob_le_half {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) (l : Quotient r) (t : ℤ)
    (ht : t = 1 ∨ t = -1) :
    2 * (FiniteDistribution.uniform2 s).hProb2 (fun x => Quotient.mk r x = l ∧ 0 < t * (f x - integerMedian (s.filter (r.r x ·)) f)) ≤
      (FiniteDistribution.uniform2 s).hProb2 fun x => Quotient.mk r x = l := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective l
  have hFilterEq : s.filter (fun x => Quotient.mk r x = Quotient.mk r a) = s.filter (r.r a ·) :=
    filter_congr fun x _ => Quotient.eq.trans ⟨r.iseqv.symm, r.iseqv.symm⟩
  have hFilterAndEq : s.filter (fun x => Quotient.mk r x = Quotient.mk r a ∧
      0 < t * (f x - integerMedian (s.filter (r.r x ·)) f)) =
      (s.filter (r.r a ·)).filter fun x => 0 < t * (f x - integerMedian (s.filter (r.r a ·)) f) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, he, hp⟩
      have hr : r.r x a := Quotient.eq.1 he
      exact ⟨⟨hx, r.iseqv.symm hr⟩, by rwa [class_median_eq_of_rel s r f hr] at hp⟩
    · rintro ⟨⟨hx, hr⟩, hp⟩
      exact ⟨hx, Quotient.sound (r.iseqv.symm hr), by rwa [class_median_eq_of_rel s r f (r.iseqv.symm hr)]⟩
  have hm : 2 * #((s.filter (r.r a ·)).filter (integerMedian (s.filter (r.r a ·)) f < f ·)) ≤ #(s.filter (r.r a ·)) ∧
      2 * #((s.filter (r.r a ·)).filter (f · < integerMedian (s.filter (r.r a ·)) f)) ≤ #(s.filter (r.r a ·)) :=
    (exists_integer_median _ f).choose_spec
  have : 2 * #((s.filter (r.r a ·)).filter fun x => 0 < t * (f x - integerMedian (s.filter (r.r a ·)) f)) ≤
      #(s.filter (r.r a ·)) := by
    rcases ht with rfl | rfl
    · simpa only [one_mul, sub_pos] using hm.1
    · simpa only [neg_one_mul, neg_pos, sub_neg] using hm.2
  rw [← hFilterAndEq, ← hFilterEq] at this
  have key := (Nat.cast_le (α := ℝ)).2 this
  push_cast at key
  rw [FiniteDistribution.uniform_prob_eq_card_ratio, FiniteDistribution.uniform_prob_eq_card_ratio, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  convert key

private lemma valuation_order_mul {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {a c : K} (ha : a ≠ 0)
    (hc : c ≠ 0) : valuationOrder2 q (a * c) = valuationOrder2 q a + valuationOrder2 q c := by
  unfold valuationOrder2
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hc)]
  ring

private lemma quotient_inf_ker_eq_iff {ι δ : Type} (r : Setoid ι) (f : ι → δ) (x y : ι) :
    Quotient.mk (r ⊓ Setoid.ker f) x = Quotient.mk (r ⊓ Setoid.ker f) y ↔
      Quotient.mk r x = Quotient.mk r y ∧ f x = f y :=
  Quotient.eq.trans (Setoid.inf_iff_and.trans (and_congr Quotient.eq.symm Setoid.ker_def))

namespace SumProductState
variable {K : Type} [Field K] [NumberField K] {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K}
  {σ : SumProductState K}

private lemma mem_factors_of_mem_support {ω : K × K × K} (h : ω ∈ (σ.extendedGroupLaw B C).supp) : ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
  simpa [SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, mem_product] using h

private lemma triple_law_eq_product : σ.extendedGroupLaw B C = (FiniteDistribution.uniform2 σ.A').abelianProd ((FiniteDistribution.uniform2 B).abelianProd (FiniteDistribution.uniform2 C)) := by
  simp only [SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, FiniteDistribution.abelianProd, card_product, Nat.cast_mul, one_div, mul_inv]

private lemma triple_law_is_probability (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : (σ.extendedGroupLaw B C).IsProbability :=
  FiniteDistribution.uniform_is_probability (hA.product (hB.product hC))

private lemma state_comparison_of_same_subset (τ : SumProductState K) (f : SumProductState K → ℝ) (h : τ.A' = σ.A') (hANonempty : σ.A'.Nonempty) :
    SumProductState.mean2 σ τ {σ with A' := ∅} f = f τ := by
  simp only [SumProductState.mean2, h, card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [div_self (by exact_mod_cast hANonempty.card_pos.ne'), one_mul]

private lemma first_bit_cond_entropy_alternative (hL : EntropyBasics) {ε κ : ℝ} {R₀ : ℕ} (hst : σ.IsStuck P A B C ε κ R₀)
    (hZeroNotMem2 : (0 : K) ∉ C) (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) = 0 ∨
      ε * (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) <
        (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.1) σ.hIncl := by
  obtain ⟨hWitness, -, -, hnc⟩ := hst
  have hLawProb := triple_law_is_probability hWitness.2.1 hB hC
  have hG := (hL (σ.extendedGroupLaw B C) (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) (fun ω => bit ω.1) hLawProb).1
  by_contra hcon
  push Not at hcon
  obtain ⟨hBitCondEntropyNeZero, hle⟩ := hcon
  have hCostDiff : σ.transferCost P B C - SumProductState.transferCost P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.1) σ.hIncl := by
    have h := FiniteDistribution.conditional_entropy_refinement_diff (σ.extendedGroupLaw B C) (fun ω => ω.2.2) σ.hIncl
      (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => bit ω.1)
      (fun ω hω ω' _ h => by
        simp only [SumProductState.hIncl, Prod.mk.injEq] at h
        obtain ⟨hc, hz, -, -⟩ := h
        have hc0 : ω.2.2 ≠ 0 := fun h0 => hZeroNotMem2 (by rw [← h0]; exact (mem_factors_of_mem_support hω).2.2)
        rw [← hc] at hz
        exact congrArg bit (mul_right_cancel₀ hc0 hz))
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotient_inf_ker_eq_iff] at h
        obtain ⟨hz, ⟨hl, hb⟩, hm⟩ := h
        simp only [SumProductState.hIncl, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [SumProductState.hIncl, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotient_inf_ker_eq_iff]
        exact ⟨hz, ⟨hl, hb⟩, hm⟩)
    rw [← h]
    show (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2) σ.hIncl -
      ((σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))) = _
    ring
  have hWeightDiff : σ.distancePotential P B C - SumProductState.distancePotential P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) := by
    have h := FiniteDistribution.conditional_entropy_refinement_diff (σ.extendedGroupLaw B C) (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
      (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) (fun ω => bit ω.1)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotient_inf_ker_eq_iff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotient_inf_ker_eq_iff]; exact h)
    rw [← h]
    show (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))) = _
    ring
  apply hnc {σ with lam := σ.lam ⊓ Setoid.ker bit} {σ with A' := ∅}
  refine ⟨⟨hWitness, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, inf_le_left, le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [state_comparison_of_same_subset (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl hWitness.2.1,
      state_comparison_of_same_subset (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl hWitness.2.1, hCostDiff, hWeightDiff]
    exact hle
  · rw [state_comparison_of_same_subset (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl hWitness.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm hBitCondEntropyNeZero)]

private lemma third_bit_cond_entropy_alternative (hL : EntropyBasics) {ε κ : ℝ} {R₀ : ℕ} (hε : 0 < ε) (hst : σ.IsStuck P A B C ε κ R₀)
    (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) = 0 ∨
      ε * (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) <
        (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.2.2) σ.hIncl := by
  obtain ⟨hWitness, -, -, hnc⟩ := hst
  have hApplyMain := triple_law_is_probability hWitness.2.1 hB hC
  have hG := (hL (σ.extendedGroupLaw B C) (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => bit ω.2.2)
    hApplyMain).1
  by_contra hcon
  push Not at hcon
  obtain ⟨hBitDet, hle⟩ := hcon
  have hRefinedValid : SumProductState.IsStandard P A C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    refine ⟨hWitness.1, hWitness.2.1, fun a ha a' ha' c hc c' hc' h => ?_, fun a ha a' ha' c hc c' hc' hz hm => ?_,
      fun a ha a' ha' c hc hres => ?_⟩
    · have h' := Setoid.inf_iff_and.1 h
      exact Setoid.inf_iff_and.2 ⟨hWitness.2.2.1 a ha a' ha' c hc c' hc' h'.1, h'.2⟩
    · have hm' := Setoid.inf_iff_and.1 hm
      exact Setoid.inf_iff_and.2 ⟨hWitness.2.2.2.1 a ha a' ha' c hc c' hc' hz hm'.1, hm'.2⟩
    · exact Setoid.inf_iff_and.2 ⟨hWitness.2.2.2.2 a ha a' ha' c hc hres, (Setoid.ker_def.2 rfl : (Setoid.ker bit).r c c)⟩
  have hCostDiff : σ.transferCost P B C - SumProductState.transferCost P B C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} =
      (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.2.2) σ.hIncl := by
    have h := FiniteDistribution.conditional_entropy_refinement_diff (σ.extendedGroupLaw B C) (fun ω => ω.2.2) σ.hIncl
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))
      (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotient_inf_ker_eq_iff] at h
        obtain ⟨hz, hl, hm, hb⟩ := h
        simp only [SumProductState.hIncl, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [SumProductState.hIncl, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotient_inf_ker_eq_iff]
        exact ⟨hz, hl, hm, hb⟩)
    rw [← h]
    show (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2) σ.hIncl -
      ((σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))) = _
    ring
  have hWeightDiff : (σ.extendedGroupLaw B C).condEntropy (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
      σ.distancePotential P B C - SumProductState.distancePotential P B C
        {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    have h := FiniteDistribution.conditional_entropy_refinement_diff (σ.extendedGroupLaw B C) (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotient_inf_ker_eq_iff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotient_inf_ker_eq_iff]; exact h)
    have hF := (hL (σ.extendedGroupLaw B C) (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)) hApplyMain).2.2.2.1
      (fun ω _ ω' _ h => Quotient.sound (Setoid.inf_iff_and.1 (Quotient.exact h)).1)
    show _ ≤ (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) +
        (σ.extendedGroupLaw B C).condEntropy (fun ω => ω.1 * ω.2.2)
          (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)))
    linarith
  set τ : SumProductState K :=
    {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} with hτ
  apply hnc τ {σ with A' := ∅}
  refine ⟨⟨hRefinedValid, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, le_rfl, inf_le_left, inf_le_left⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [state_comparison_of_same_subset (σ := σ) τ _ rfl hWitness.2.1, state_comparison_of_same_subset (σ := σ) τ _ rfl hWitness.2.1, hCostDiff]
    exact hle.trans (mul_le_mul_of_nonneg_left hWeightDiff hε.le)
  · rw [state_comparison_of_same_subset (σ := σ) τ _ rfl hWitness.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm hBitDet)]

end SumProductState

end ArithmeticResults.SumProduct2

namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Real NumberField IsDedekindDomain
open scoped Classical

theorem class_median_entropy_result : ValuationScaleOfCopySeparation := by
  intro ε κ κ₁ K₁ hε hKappaLeOne hκ₁ hK₁ hB R₀ K _ _ P A B C σ hBNonempty hCNonempty hZeroNotMemA hZeroNotMem2 hst q hq
  have hL : EntropyBasics := finite_entropy_laws
  have hA := hst.1.2.1
  have hsA : ∑ a ∈ σ.A', (FiniteDistribution.uniform2 σ.A').w a = 1 := (FiniteDistribution.uniform_is_probability hA).2
  have hsB : ∑ b ∈ B, (FiniteDistribution.uniform2 B).w b = 1 := (FiniteDistribution.uniform_is_probability hBNonempty).2
  have hStateFact := SumProductState.triple_law_eq_product (σ := σ) (B := B) (C := C)
  set μ₂ := (FiniteDistribution.uniform2 B).abelianProd (FiniteDistribution.uniform2 C) with hμ₂
  have hMuTwoProb : μ₂.IsProbability := FiniteDistribution.prod_is_probability (FiniteDistribution.uniform_is_probability hBNonempty) (FiniteDistribution.uniform_is_probability hCNonempty)
  set lamMedian : K → ℤ := fun a => integerMedian (σ.A'.filter (σ.lam.r a ·)) (valuationOrder2 q) with hLamMedianDef
  set muMedian : K → ℤ := fun c => integerMedian (C.filter (σ.mu.r c ·)) (valuationOrder2 q) with hMuMedianDef
  have hLamSign : ∀ (l : Quotient σ.lam) (s : ℤ), s = 1 ∨ s = -1 →
      2 * (FiniteDistribution.uniform2 σ.A').hProb2 (fun a => Quotient.mk σ.lam a = l ∧ 0 < s * (valuationOrder2 q a - lamMedian a)) ≤
        (FiniteDistribution.uniform2 σ.A').hProb2 fun a => Quotient.mk σ.lam a = l :=
    fun l s hs => class_median_tail_prob_le_half σ.A' σ.lam (valuationOrder2 q) l s hs
  have hMuSign : ∀ (l : Quotient σ.mu) (s : ℤ), s = 1 ∨ s = -1 →
      2 * μ₂.hProb2 (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (valuationOrder2 q p.2 - muMedian p.2)) ≤
        μ₂.hProb2 fun p => Quotient.mk σ.mu p.2 = l := by
    intro l s hs
    have e₁ : μ₂.hProb2 (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (valuationOrder2 q p.2 - muMedian p.2)) =
        (FiniteDistribution.uniform2 C).hProb2 fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (valuationOrder2 q c - muMedian c) :=
      FiniteDistribution.prod_prob_snd _ _ hsB fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (valuationOrder2 q c - muMedian c)
    have e₂ : μ₂.hProb2 (fun p => Quotient.mk σ.mu p.2 = l) = (FiniteDistribution.uniform2 C).hProb2 fun c => Quotient.mk σ.mu c = l :=
      FiniteDistribution.prod_prob_snd _ _ hsB fun c => Quotient.mk σ.mu c = l
    rw [e₁, e₂]
    exact class_median_tail_prob_le_half C σ.mu (valuationOrder2 q) l s hs
  have hNonzero : ∀ x ∈ σ.A', x ≠ 0 := fun x hx h0 => hZeroNotMemA (by rw [← h0]; exact hst.1.1 hx)
  have hCNeZero : ∀ x ∈ C, x ≠ 0 := fun x hx h0 => hZeroNotMem2 (by rw [← h0]; exact hx)
  have hObsDet : ((FiniteDistribution.uniform2 σ.A').abelianProd μ₂).IsDeterminedBy σ.hIncl
      (fun ω => (Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2, valuationOrder2 q ω.1 - lamMedian ω.1 +
          (valuationOrder2 q ω.2.2 - muMedian ω.2.2))) := by
    rw [← hStateFact]
    intro ω hω ω' hOmegaMem19 h
    obtain ⟨ha, -, hc⟩ := SumProductState.mem_factors_of_mem_support hω
    obtain ⟨ha', -, hc'⟩ := SumProductState.mem_factors_of_mem_support hOmegaMem19
    simp only [SumProductState.hIncl, Prod.mk.injEq] at h
    obtain ⟨hz, hl, hm⟩ := h
    have hSumEq : valuationOrder2 q ω.1 + valuationOrder2 q ω.2.2 = valuationOrder2 q ω'.1 + valuationOrder2 q ω'.2.2 := by
      rw [← valuation_order_mul q (hNonzero _ ha) (hCNeZero _ hc), ← valuation_order_mul q (hNonzero _ ha') (hCNeZero _ hc'), hz]
    have hLamMedEq : lamMedian ω.1 = lamMedian ω'.1 := class_median_eq_of_rel σ.A' σ.lam (valuationOrder2 q) (Quotient.exact hl)
    have hMuMedEq : muMedian ω.2.2 = muMedian ω'.2.2 := class_median_eq_of_rel C σ.mu (valuationOrder2 q) (Quotient.exact hm)
    simp only [Prod.mk.injEq]
    refine ⟨hl, hm, ?_⟩
    rw [hLamMedEq, hMuMedEq]
    linarith
  have hSignBound : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      (FiniteDistribution.uniform2 σ.A').condEntropy (fun a => ρ < ((s * (valuationOrder2 q a - lamMedian a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) = 0 ∨
        ε * (FiniteDistribution.uniform2 σ.A').condEntropy (fun a => ρ < ((s * (valuationOrder2 q a - lamMedian a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) <
          ((FiniteDistribution.uniform2 σ.A').abelianProd μ₂).condEntropy (fun ω => ρ < ((s * (valuationOrder2 q ω.1 - lamMedian ω.1) : ℤ) : ℝ)) σ.hIncl := by
    intro s ρ _ _
    have h := SumProductState.first_bit_cond_entropy_alternative hL hst hZeroNotMem2 hBNonempty hCNonempty fun a => ρ < ((s * (valuationOrder2 q a - lamMedian a) : ℤ) : ℝ)
    have e₁ : (σ.extendedGroupLaw B C).condEntropy (fun ω => ρ < ((s * (valuationOrder2 q ω.1 - lamMedian ω.1) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.lam ω.1) = (FiniteDistribution.uniform2 σ.A').condEntropy
          (fun a => ρ < ((s * (valuationOrder2 q a - lamMedian a) : ℤ) : ℝ)) (fun a => Quotient.mk σ.lam a) := by
      rw [hStateFact]
      exact FiniteDistribution.prod_cond_entropy_fst (FiniteDistribution.uniform2 σ.A') μ₂ hMuTwoProb.2 (fun a => ρ < ((s * (valuationOrder2 q a - lamMedian a) : ℤ) : ℝ))
        (fun a => Quotient.mk σ.lam a)
    rw [e₁, hStateFact] at h
    exact h
  have hSignBound2 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      μ₂.condEntropy (fun p => ρ < ((s * (valuationOrder2 q p.2 - muMedian p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) = 0 ∨
        ε * μ₂.condEntropy (fun p => ρ < ((s * (valuationOrder2 q p.2 - muMedian p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) <
          ((FiniteDistribution.uniform2 σ.A').abelianProd μ₂).condEntropy
            (fun ω => ρ < ((s * (valuationOrder2 q ω.2.2 - muMedian ω.2.2) : ℤ) : ℝ)) σ.hIncl := by
    intro s ρ _ _
    have h := SumProductState.third_bit_cond_entropy_alternative hL hε hst hBNonempty hCNonempty fun c => ρ < ((s * (valuationOrder2 q c - muMedian c) : ℤ) : ℝ)
    have e₁ : (σ.extendedGroupLaw B C).condEntropy (fun ω => ρ < ((s * (valuationOrder2 q ω.2.2 - muMedian ω.2.2) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.mu ω.2.2) = μ₂.condEntropy
          (fun p => ρ < ((s * (valuationOrder2 q p.2 - muMedian p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) := by
      rw [hStateFact]
      exact FiniteDistribution.prod_cond_entropy_snd (FiniteDistribution.uniform2 σ.A') μ₂ hsA (fun p => ρ < ((s * (valuationOrder2 q p.2 - muMedian p.2) : ℤ) : ℝ))
        (fun p => Quotient.mk σ.mu p.2)
    rw [e₁, hStateFact] at h
    exact h
  rcases hB (FiniteDistribution.uniform2 σ.A') μ₂ (fun a => valuationOrder2 q a - lamMedian a) (fun a => Quotient.mk σ.lam a)
      (fun p => valuationOrder2 q p.2 - muMedian p.2) (fun p => Quotient.mk σ.mu p.2) σ.hIncl (FiniteDistribution.uniform_is_probability hA) hMuTwoProb
      hLamSign hMuSign hObsDet hSignBound hSignBound2 with hSmallCase2 | ⟨Δ, hΔ, hMainBound13, hExpectBound⟩
  · exfalso
    have hpos : ∀ ω ∈ ((FiniteDistribution.uniform2 σ.A').abelianProd μ₂).supp, 0 < ((FiniteDistribution.uniform2 σ.A').abelianProd μ₂).w ω := fun ω _ =>
      mul_pos (one_div_pos.2 (by exact_mod_cast hA.card_pos))
        (mul_pos (one_div_pos.2 (by exact_mod_cast hBNonempty.card_pos)) (one_div_pos.2 (by exact_mod_cast hCNonempty.card_pos)))
    have hEntropyBound := FiniteDistribution.holds_on_support_of_prob_one (FiniteDistribution.prod_is_probability (FiniteDistribution.uniform_is_probability hA) hMuTwoProb) hpos hSmallCase2
    obtain ⟨b, hb⟩ := hBNonempty
    obtain ⟨c₀, hc₀⟩ := hCNonempty
    obtain ⟨a₀, ha₀⟩ := hA
    have hAMedian : ∀ a ∈ σ.A', valuationOrder2 q a = lamMedian a := fun a ha => by
      have h : valuationOrder2 q a - lamMedian a = 0 :=
        (hEntropyBound (a, b, c₀) (show (a, b, c₀) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc₀⟩⟩)).1
      omega
    have hCMedian : ∀ c ∈ C, valuationOrder2 q c = muMedian c := fun c hc => by
      have h : valuationOrder2 q c - muMedian c = 0 :=
        (hEntropyBound (a₀, b, c) (show (a₀, b, c) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha₀, mem_product.2 ⟨hb, hc⟩⟩)).2
      omega
    simp only [SumProductState.badPrimes2, mem_filter] at hq
    rcases hq.2 with h | h
    · exact h fun a ha a' ha' hr => by
        rw [hAMedian a ha, hAMedian a' ha']
        exact class_median_eq_of_rel σ.A' σ.lam (valuationOrder2 q) hr
    · exact h fun c hc c' hc' hr => by
        rw [hCMedian c hc, hCMedian c' hc']
        exact class_median_eq_of_rel C σ.mu (valuationOrder2 q) hr
  · refine ⟨Δ, muMedian, hΔ, fun c _ c' _ h => class_median_eq_of_rel C σ.mu (valuationOrder2 q) h, ?_, ?_⟩
    · have e : (σ.extendedGroupLaw B C).expect2 (fun ω => |(valuationOrder2 q ω.2.2 : ℝ) - (muMedian ω.2.2 : ℝ)|) =
          μ₂.expect2 fun p => |((valuationOrder2 q p.2 - muMedian p.2 : ℤ) : ℝ)| := by
        rw [hStateFact]
        refine (FiniteDistribution.prod_expectation_snd (FiniteDistribution.uniform2 σ.A') μ₂ hsA fun p => |(valuationOrder2 q p.2 : ℝ) - (muMedian p.2 : ℝ)|).trans ?_
        push_cast
        rfl
      have hExpectNonneg : 0 ≤ (FiniteDistribution.uniform2 σ.A').expect2 fun a => |((valuationOrder2 q a - lamMedian a : ℤ) : ℝ)| :=
        FiniteDistribution.expectation_nonneg (FiniteDistribution.uniform_is_probability hA) fun _ => abs_nonneg _
      have hExpectSum : (FiniteDistribution.uniform2 σ.A').expect2 (fun a => |((valuationOrder2 q a - lamMedian a : ℤ) : ℝ)|) +
          μ₂.expect2 (fun p => |((valuationOrder2 q p.2 - muMedian p.2 : ℤ) : ℝ)|) ≤ K₁ * Δ := hExpectBound
      rw [e]
      linarith
    · rw [hStateFact]
      refine hMainBound13.trans (le_of_eq (FiniteDistribution.prob_eq_of_iff_on_support _ fun p hp => ?_))
      have hw : σ.hIncl p.1 = σ.hIncl p.2 := by simp only [FiniteDistribution.copyFiltration, mem_filter] at hp; exact hp.2
      have hm : muMedian p.1.2.2 = muMedian p.2.2.2 :=
        class_median_eq_of_rel C σ.mu (valuationOrder2 q) (Quotient.exact (congrArg (fun w => w.2.2) hw))
      show (Δ : ℤ) ≤ |valuationOrder2 q p.1.2.2 - muMedian p.1.2.2 - (valuationOrder2 q p.2.2.2 - muMedian p.2.2.2)| ↔ _
      rw [hm, sub_sub_sub_cancel_right]

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
