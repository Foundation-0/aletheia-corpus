/- Reading edition
Combines residue refinement identities and the product decomposition of the uniform triple
law to bound the probability of separation at the next prime level from below.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.V.ValuationSubgroupsAndResidues
public import P.Consequences.E.EntropyLawsAndCouplingMarginals

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.NearPairMassBound.TripleCopyResidueSeparation
open Finset Real NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section Laws
variable {Ω Ω₁ Ω₂ α β : Type}

private lemma entropy_eq_sum_neg_log_prob (μ : FiniteDistribution Ω) (X : Ω → α) :
    μ.partitionEntropy X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.hProb2 fun ω' => X ω' = X ω) := by
  unfold FiniteDistribution.partitionEntropy
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      μ.w ω * -Real.log (μ.hProb2 fun ω' => X ω' = X ω) = μ.w ω * -Real.log (μ.hProb2 fun ω' => X ω' = x) := by
    intro ω hω
    rw [(mem_filter.1 hω).2]
  rw [sum_congr rfl h, ← sum_mul]
  simp only [Real.negMulLog, FiniteDistribution.hProb2]
  ring

private lemma partition_entropy_eq_of_fibres_iff (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.partitionEntropy X = μ.partitionEntropy Y := by
  rw [entropy_eq_sum_neg_log_prob, entropy_eq_sum_neg_log_prob]
  refine sum_congr rfl fun ω _ => ?_
  have hp : (μ.hProb2 fun ω' => X ω' = X ω) = μ.hProb2 fun ω' => Y ω' = Y ω := by
    unfold FiniteDistribution.hProb2
    exact sum_congr (filter_congr fun ω' _ => h ω ω') fun _ _ => rfl
  rw [hp]

private lemma prod_prob_fst (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₂ : μ₂.IsProbability) (E : Ω₁ → Prop) :
    (μ₁.abelianProd μ₂).hProb2 (fun ω => E ω.1) = μ₁.hProb2 E := by
  unfold FiniteDistribution.hProb2 FiniteDistribution.abelianProd
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> simp [hE, ← mul_sum, h₂.2]

private lemma prod_prob_snd2 (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₁ : μ₁.IsProbability) (E : Ω₂ → Prop) :
    (μ₁.abelianProd μ₂).hProb2 (fun ω => E ω.2) = μ₂.hProb2 E := by
  unfold FiniteDistribution.hProb2 FiniteDistribution.abelianProd
  rw [sum_filter, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  by_cases hE : E b <;> simp [hE, ← sum_mul, h₁.2]

private lemma uniform_is_probability2 {s : Finset Ω} (hs : s.Nonempty) : (FiniteDistribution.uniform2 s).IsProbability := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp [FiniteDistribution.uniform2], ?_⟩
  simp only [FiniteDistribution.uniform2, sum_const, nsmul_eq_mul]
  field_simp

end Laws

private lemma residue_eq_iff_forall_sub_mem {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K) :
    localBallFamily P n x = localBallFamily P n y ↔ ∀ q ∈ P, x - y ∈ ValuationSubgroups.valuationSubgroup q (n q) := by
  constructor
  · intro h q hq
    exact (ValuationSubgroups.residue_apply_eq_iff_sub_mem q n x y hq).1 (congrFun h q)
  · intro h
    funext q
    by_cases hq : q ∈ P
    · exact (ValuationSubgroups.residue_apply_eq_iff_sub_mem q n x y hq).2 (h q hq)
    · simp [localBallFamily, hq]

private lemma residue_update_eq_iff {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (x y : K) :
    localBallFamily P (Function.update n q (n q + 1)) x = localBallFamily P (Function.update n q (n q + 1)) y ↔
      localBallFamily P n x = localBallFamily P n y ∧ x - y ∈ ValuationSubgroups.valuationSubgroup q (n q + 1) := by
  simp only [residue_eq_iff_forall_sub_mem]
  constructor
  · intro h
    refine ⟨fun q' hq' => ?_, by simpa using h q hq⟩
    have h1 := h q' hq'
    by_cases hqEq2 : q' = q
    · rw [hqEq2] at h1 ⊢
      simp only [Function.update_self] at h1
      exact ValuationSubgroups.valuation_subgroup_antitone q (by omega : n q ≤ n q + 1) h1
    · simpa [Function.update_of_ne hqEq2] using h1
  · rintro ⟨h, h'⟩ q' hq'
    by_cases hqEq2 : q' = q
    · rw [hqEq2]
      simpa using h'
    · simpa [Function.update_of_ne hqEq2] using h q' hq'

omit [NumberField K] in
private lemma quotient_eq_iff_sub_mem (S : AddSubgroup K) (a a' : K) : (a : K ⧸ S) = a' ↔ a - a' ∈ S := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]

private lemma cond_entropy_drop_with_side_info {Ω : Type} (μ : FiniteDistribution Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) {γ : Type}
    (S : Ω → γ) :
    μ.condEntropy Z (fun ω => (S ω, localBallFamily P n (Z ω))) -
        μ.condEntropy Z (fun ω => (S ω, localBallFamily P (Function.update n q (n q + 1)) (Z ω))) =
      μ.condEntropy (fun ω => (Z ω : K ⧸ ValuationSubgroups.valuationSubgroup q (n q + 1))) (fun ω => (S ω, localBallFamily P n (Z ω))) := by
  have e1 : μ.partitionEntropy (fun ω => (Z ω, (S ω, localBallFamily P n (Z ω)))) =
      μ.partitionEntropy (fun ω => (Z ω, (S ω, localBallFamily P (Function.update n q (n q + 1)) (Z ω)))) := by
    refine partition_entropy_eq_of_fibres_iff μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
  have e2 : μ.partitionEntropy (fun ω => (S ω, localBallFamily P (Function.update n q (n q + 1)) (Z ω))) =
      μ.partitionEntropy (fun ω => ((Z ω : K ⧸ ValuationSubgroups.valuationSubgroup q (n q + 1)), (S ω, localBallFamily P n (Z ω)))) := by
    refine partition_entropy_eq_of_fibres_iff μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, residue_update_eq_iff n hq, quotient_eq_iff_sub_mem]
    tauto
  unfold FiniteDistribution.condEntropy
  rw [e1, e2]
  ring

private lemma cond_entropy_drop_eq_next_residue2 {Ω : Type} (μ : FiniteDistribution Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) :
    μ.condEntropy Z (fun ω => localBallFamily P n (Z ω)) -
        μ.condEntropy Z (fun ω => localBallFamily P (Function.update n q (n q + 1)) (Z ω)) =
      μ.condEntropy (fun ω => (Z ω : K ⧸ ValuationSubgroups.valuationSubgroup q (n q + 1))) (fun ω => localBallFamily P n (Z ω)) := by
  have e1 : μ.partitionEntropy (fun ω => (Z ω, localBallFamily P n (Z ω))) =
      μ.partitionEntropy (fun ω => (Z ω, localBallFamily P (Function.update n q (n q + 1)) (Z ω))) := by
    refine partition_entropy_eq_of_fibres_iff μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
  have e2 : μ.partitionEntropy (fun ω => localBallFamily P (Function.update n q (n q + 1)) (Z ω)) =
      μ.partitionEntropy (fun ω => ((Z ω : K ⧸ ValuationSubgroups.valuationSubgroup q (n q + 1)), localBallFamily P n (Z ω))) := by
    refine partition_entropy_eq_of_fibres_iff μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, residue_update_eq_iff n hq, quotient_eq_iff_sub_mem]
    tauto
  unfold FiniteDistribution.condEntropy
  rw [e1, e2]
  ring

private lemma triple_law_eq_prod_uniform (σ : SumProductState K) (B C : Finset K) :
    σ.extendedGroupLaw B C = (FiniteDistribution.uniform2 σ.A').abelianProd (FiniteDistribution.uniform2 (B ×ˢ C)) := by
  simp only [SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, FiniteDistribution.abelianProd]
  congr 1
  funext p
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem triple_copy_disagreement_gt_kappa {ε κ : ℝ} (hA : CopyEntropyBound ε κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : SumProductState K} (hB : B.Nonempty) (hC : C.Nonempty)
    (hst : σ.IsStuck P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    κ < ((σ.extendedGroupLaw B C).copyFiltration fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)).hProb2
      fun p => p.1.1 - p.2.1 ∉ ValuationSubgroups.valuationSubgroup q (σ.n q + 1) := by
  by_contra hlt
  have hle := not_lt.1 hlt
  have hV := hst.1
  have hANonempty : σ.A'.Nonempty := hV.2.1
  set S := ValuationSubgroups.valuationSubgroup q (σ.n q + 1) with hS
  set n' := Function.update σ.n q (σ.n q + 1) with hn'
  have hP₁ : (FiniteDistribution.uniform2 σ.A').IsProbability := uniform_is_probability2 hANonempty
  have hP₂ : (FiniteDistribution.uniform2 (B ×ˢ C)).IsProbability := uniform_is_probability2 (hB.product hC)
  have hSigmaAux := triple_law_eq_prod_uniform σ B C
  have hDetBy : ((FiniteDistribution.uniform2 σ.A').abelianProd (FiniteDistribution.uniform2 (B ×ˢ C))).IsDeterminedBy
      (fun ω : K × K × K => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1))
      (fun ω => (localBallFamily P σ.n ω.1, localBallFamily P σ.n ω.2.1, (ω.1 : K ⧸ S) + (ω.2.1 : K ⧸ S))) := by
    intro ω _ ω' _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hs, hr⟩ := h
    refine ⟨hr, ?_, by rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hs]⟩
    rw [residue_eq_iff_forall_sub_mem] at hr ⊢
    intro q' hq'
    have hb : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hs
    rw [hb]
    exact neg_mem (hr q' hq')
  have hProdProp : (((FiniteDistribution.uniform2 σ.A').abelianProd (FiniteDistribution.uniform2 (B ×ˢ C))).copyFiltration
      (fun ω : K × K × K => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1))).hProb2
        (fun p => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) ≤ κ := by
    have hNeEq : (fun p : (K × K × K) × (K × K × K) => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) =
        fun p => p.1.1 - p.2.1 ∉ S := by
      funext p
      simp only [ne_eq, quotient_eq_iff_sub_mem]
    rw [hNeEq, ← hSigmaAux]
    exact hle
  have hApply := hA (FiniteDistribution.uniform2 σ.A') (FiniteDistribution.uniform2 (B ×ˢ C)) (fun a => (a : K ⧸ S)) (fun a => localBallFamily P σ.n a)
    (fun p : K × K => (p.1 : K ⧸ S)) (fun p => localBallFamily P σ.n p.1)
    (fun ω : K × K × K => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) hP₁ hP₂ hDetBy hProdProp
  have t1 : (FiniteDistribution.uniform2 σ.A').condEntropy (fun a => (a : K ⧸ S)) (fun a => localBallFamily P σ.n a) =
      (σ.extendedGroupLaw B C).condEntropy (fun ω => (ω.1 : K ⧸ S)) (fun ω => localBallFamily P σ.n ω.1) := by
    rw [hSigmaAux]
    exact (DistributionIdentities.cond_entropy_eq_of_same_joint_law _ _ _ _ _ _
      fun E => prod_prob_fst _ _ hP₂ fun a : K => E ((a : K ⧸ S), localBallFamily P σ.n a)).symm
  have t2 : (FiniteDistribution.uniform2 (B ×ˢ C)).condEntropy (fun p : K × K => (p.1 : K ⧸ S)) (fun p => localBallFamily P σ.n p.1) =
      (σ.extendedGroupLaw B C).condEntropy (fun ω => (ω.2.1 : K ⧸ S)) (fun ω => localBallFamily P σ.n ω.2.1) := by
    rw [hSigmaAux]
    exact (DistributionIdentities.cond_entropy_eq_of_same_joint_law _ _ _ _ _ _
      fun E => prod_prob_snd2 _ _ hP₁ fun p : K × K => E ((p.1 : K ⧸ S), localBallFamily P σ.n p.1)).symm
  rw [t1, t2, ← hSigmaAux] at hApply
  refine hst.2.2.2 ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ ⟨⟨?_, Or.inl rfl, ?_, ?_, ?_⟩, ?_,
    Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      fun a ha a' ha' c hc h => hV.2.2.2.2 a ha a' ha' c hc ((residue_update_eq_iff σ.n hq a a').1 h).1⟩
  · exact disjoint_empty_right _
  · exact union_empty _
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, le_rfl, le_rfl⟩
      show σ.n q' ≤ Function.update σ.n q (σ.n q + 1) q'
      rw [Function.update_apply]
      split_ifs with h
      · rw [h]; omega
      · exact le_rfl
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast hANonempty.card_pos.ne'
    have hMeanEmptyRight : ∀ f : SumProductState K → ℝ, SumProductState.mean2 σ ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ f =
        f ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ := by
      intro f
      simp [SumProductState.mean2, hc]
    rw [hMeanEmptyRight, hMeanEmptyRight]
    have e1 := cond_entropy_drop_with_side_info (σ.extendedGroupLaw B C) σ.n hq (fun ω : K × K × K => ω.1) (fun ω => ω.1 + ω.2.1)
    have e2 := cond_entropy_drop_eq_next_residue2 (σ.extendedGroupLaw B C) σ.n hq (fun ω : K × K × K => ω.1)
    have hMarginal := cond_entropy_drop_eq_next_residue2 (σ.extendedGroupLaw B C) σ.n hq (fun ω : K × K × K => ω.2.1)
    have hl : SumProductState.extendedGroupLaw B C ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ = σ.extendedGroupLaw B C := rfl
    rw [← hn', ← hS] at e1 e2 hMarginal
    have hEpsMulEq := congrArg (fun t => ε * t) e2
    have hEpsMulAlt := congrArg (fun t => ε * t) hMarginal
    simp only [SumProductState.transferCost, SumProductState.distancePotential, hl]
    linarith

end ArithmeticResults.SumProduct2.NearPairMassBound.TripleCopyResidueSeparation
