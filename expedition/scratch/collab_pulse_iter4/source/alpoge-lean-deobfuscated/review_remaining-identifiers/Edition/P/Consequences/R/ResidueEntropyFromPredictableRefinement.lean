/- Reading edition
Uses stability and a predictor for refined residues on a fraction κ2 of the first set to
bound conditional residue entropy on the second set.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.V.ValuationSubgroupsAndResidues
public import P.Consequences.E.EntropyLawsAndCouplingMarginals
public import P.Consequences.R.RoundedValuationResidueEstimates
public import P.Consequences.U.UniformEntropySubsetDecomposition
public import P.Consequences.S.SumProductStateRefinement
public import P.Consequences.T.TransferCostDropComparison
public import P.Consequences.C.ConditionalEntropyDetermination
public import P.Consequences.R.ResidueRefinementDisagreement

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ResidueEntropyTransfer
open Finset Real NumberField IsDedekindDomain ValuationSubgroups RoundedValuationResidues
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma residue_update_eq_iff2 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {g : ℤ} (hg : 0 ≤ g) (a a' : K) :
    localBallFamily P (Function.update n q (n q + g)) a = localBallFamily P (Function.update n q (n q + g)) a' ↔
      localBallFamily P n a = localBallFamily P n a' ∧ a - a' ∈ valuationSubgroup q (n q + g) := by
  have hle : n ≤ Function.update n q (n q + g) := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hg]
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨SumProductStateRefinement.residue_eq_of_levels_le P hle h, ?_⟩
    have h' := congrFun h q
    rw [residue_apply_eq_iff_sub_mem q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, h'⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [residue_apply_eq_iff_sub_mem q' _ a a' hq']
      by_cases hEq107 : q' = q
      · subst hEq107; simpa using h'
      · have := congrFun h q'
        rw [residue_apply_eq_iff_sub_mem q' _ a a' hq'] at this
        simpa [Function.update_of_ne hEq107] using this
    · simp [localBallFamily, hq']

private lemma coset_eq_iff_sub_mem (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    valuationResidueClass q k x = valuationResidueClass q k y ↔ x - y ∈ valuationSubgroup q k := by
  constructor
  · intro h
    have hx : x ∈ valuationResidueClass q k x := by simp [valuationResidueClass]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [valuationResidueClass, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (valuationSubgroup q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (valuationSubgroup q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

section Laws
variable {Ω α β : Type}

private lemma bool_cond_entropy_drop_bounds (hL : EntropyBasics) (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Bool) :
    0 ≤ μ.condEntropy X Y - μ.condEntropy X (fun ω => (Y ω, Z ω)) ∧
      μ.condEntropy X Y - μ.condEntropy X (fun ω => (Y ω, Z ω)) ≤ Real.log 2 := by
  have hProjEq13 : μ.IsDeterminedBy (fun ω => (Y ω, Z ω)) Y := fun _ _ _ _ h => (Prod.ext_iff.1 h).1
  have h0 := (hL μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hProjEq13
  refine ⟨by linarith, ?_⟩
  have c1 := (hL μ Z Y X hμ).2.2.2.2.2
  have c2 := (hL μ X Y Z hμ).2.2.2.2.2
  have hChain := ConditionalEntropyDetermination.cond_entropy_pair_swap μ X Z Y
  have hn := (hL μ Z (fun ω => (Y ω, X ω)) X hμ).1
  have hSelfInfo := (hL μ Z Y Y hμ).2.1
  have hSelfBound := (hL μ Z Y Y hμ).2.2.1
  have key : ∀ s : Finset Bool, Real.log (#s : ℝ) ≤ Real.log 2 := by
    intro s
    have hc : (#s : ℝ) ≤ 2 := by
      have : #s ≤ #(univ : Finset Bool) := card_le_card (subset_univ _)
      simp only [card_univ, Fintype.card_bool] at this
      exact_mod_cast this
    rcases (Nat.cast_nonneg (α := ℝ) #s).lt_or_eq with h | h
    · exact Real.log_le_log h hc
    · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  have hBoundTrans := hSelfBound.trans (key _)
  have e : μ.condEntropy X Y - μ.condEntropy X (fun ω => (Y ω, Z ω)) =
      μ.condEntropy Z Y - μ.condEntropy Z (fun ω => (Y ω, X ω)) := by linarith
  rw [e]
  linarith

def membershipBit (t : Finset Ω) (ω : Ω) : Bool := decide (ω ∈ t)

private lemma weighted_cond_entropy_eq_split (s t u : Finset Ω) (htSpec : t ⊆ s) (hu : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t) (X : Ω → α)
    (Y : Ω → β) :
    (#t / #s : ℝ) * (FiniteDistribution.uniform2 t).condEntropy X Y + (#u / #s : ℝ) * (FiniteDistribution.uniform2 u).condEntropy X Y =
      (FiniteDistribution.uniform2 s).condEntropy X (fun ω => (Y ω, membershipBit t ω)) := by
  have hu' : u = s \ t := by ext ω; simp [hu]
  subst hu'
  exact (UniformSubsetEntropy.uniform_condEntropy_membership s t htSpec X Y).symm

end Laws

omit [Field K] [NumberField K] in
private lemma cond_entropy_uniform_product_middle {α β : Type} (A₁ B C : Finset K) (hA : A₁.Nonempty) (hC : C.Nonempty) (X : K → α)
    (Y : K → β) :
    (FiniteDistribution.uniform2 (A₁ ×ˢ B ×ˢ C)).condEntropy (fun ω => X ω.2.1) (fun ω => Y ω.2.1) =
      (FiniteDistribution.uniform2 B).condEntropy X Y := by
  refine DistributionIdentities.cond_entropy_eq_of_same_joint_law _ _ _ _ _ _ fun E => ?_
  rw [DistributionIdentities.uniform_prob_eq_card_filter_div_card, DistributionIdentities.uniform_prob_eq_card_filter_div_card]
  have hA' : (#A₁ : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hcard : #((A₁ ×ˢ B ×ˢ C).filter fun ω => E (X ω.2.1, Y ω.2.1)) =
      #A₁ * (#(B.filter fun b => E (X b, Y b)) * #C) := by
    rw [show (A₁ ×ˢ B ×ˢ C).filter (fun ω => E (X ω.2.1, Y ω.2.1)) =
      A₁ ×ˢ ((B.filter fun b => E (X b, Y b)) ×ˢ C) by ext ω; simp only [mem_filter, mem_product]; tauto]
    simp [card_product]
  rw [hcard, card_product, card_product]
  push_cast
  field_simp


theorem residue_entropy_le_of_predictor (hE : EntropyBasics) {ε κ κ₂ : ℝ} (hε : 0 < ε) (hκ₂ : 0 < κ₂) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : SumProductState K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.IsStuck P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K)
    (hx₀ : κ₂ * #σ.A' ≤ #(σ.A'.filter fun a => valuationResidueClass q (σ.n q + lift Δ) a = x₀ (localBallFamily P σ.n a))) :
    (σ.extendedGroupLaw B C).condEntropy (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) ≤
      2 * Real.log 2 / (ε * κ₂) := by
  have hStage := hst.1
  have hA' : σ.A'.Nonempty := hStage.2.1
  have hg : 0 ≤ lift Δ := by simp only [lift, ceilThird]; omega
  set g := lift Δ with hgDef
  set A₁ := σ.A'.filter fun a => valuationResidueClass q (σ.n q + g) a = x₀ (localBallFamily P σ.n a) with hA₁
  set n' := Function.update σ.n q (σ.n q + g) with hn'
  have hnn : σ.n ≤ n' := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hn', hg]
    · simp [hn', Function.update_of_ne h]
  have hACardPos : (0 : ℝ) < #σ.A' := by exact_mod_cast hA'.card_pos
  have hAOneNonempty : A₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #A₁ := lt_of_lt_of_le (mul_pos hκ₂ hACardPos) hx₀
    exact_mod_cast this
  have hStep := SumProductStateRefinement.forward_step_subset_complement P A C σ hStage (filter_subset _ _) hAOneNonempty hnn
  have hnc := hst.2.2.2 ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
  set s := σ.A' ×ˢ B ×ˢ C with hs
  set t := A₁ ×ˢ B ×ˢ C with ht
  have htSpec : t ⊆ s := product_subset_product (filter_subset _ _) subset_rfl
  set u := (σ.A' \ A₁) ×ˢ B ×ˢ C with hu
  have hu' : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t := by
    intro ω
    simp only [hs, ht, hu, mem_sdiff, mem_product]
    tauto
  have hB' : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hACardNe : (#σ.A' : ℝ) ≠ 0 := hACardPos.ne'
  have hTRatio : (#t / #s : ℝ) = #A₁ / #σ.A' := by
    rw [hs, ht, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hURatio2 : (#u / #s : ℝ) = #(σ.A' \ A₁) / #σ.A' := by
    rw [hs, hu, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hμ : (FiniteDistribution.uniform2 s).IsProbability := ResidueRefinementDisagreement.uniform_is_probability (hA'.product (hB.product hC))
  have hμt : (FiniteDistribution.uniform2 t).IsProbability := ResidueRefinementDisagreement.uniform_is_probability (hAOneNonempty.product (hB.product hC))
  have hWeightedCondEntropySplit : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β),
      (#A₁ / #σ.A' : ℝ) * (FiniteDistribution.uniform2 t).condEntropy X Y +
        (#(σ.A' \ A₁) / #σ.A' : ℝ) * (FiniteDistribution.uniform2 ((σ.A' \ A₁) ×ˢ B ×ˢ C)).condEntropy X Y =
      (FiniteDistribution.uniform2 s).condEntropy X (fun ω => (Y ω, membershipBit t ω)) := by
    intro α β X Y
    rw [← weighted_cond_entropy_eq_split s t u htSpec hu' X Y, hTRatio, hURatio2]
  have hres : ∀ a ∈ A₁, ∀ a' ∈ A₁, localBallFamily P σ.n a = localBallFamily P σ.n a' → localBallFamily P n' a = localBallFamily P n' a' := by
    intro a ha a' ha' h
    rw [hn', residue_update_eq_iff2 σ.n hq hg]
    refine ⟨h, ?_⟩
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 ha').2
    rw [← coset_eq_iff_sub_mem, h1, h2, h]
  have hCondEntEqOnT : ∀ {γ : Type} (S : K × K × K → γ),
      (FiniteDistribution.uniform2 t).condEntropy (fun ω => ω.1) (fun ω => (S ω, localBallFamily P n' ω.1)) =
        (FiniteDistribution.uniform2 t).condEntropy (fun ω => ω.1) (fun ω => (S ω, localBallFamily P σ.n ω.1)) := by
    intro γ S
    refine ConditionalEntropyDetermination.cond_entropy_eq_of_mutual_condition hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' hOmegaMem20 h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, SumProductStateRefinement.residue_eq_of_levels_le P hnn h.2⟩
    · intro ω hω ω' hOmegaMem20 h
      simp only [Prod.mk.injEq] at h ⊢
      have h1 : ω.1 ∈ A₁ := (mem_product.1 hω).1
      have h2 : ω'.1 ∈ A₁ := (mem_product.1 hOmegaMem20).1
      exact ⟨h.1, hres _ h1 _ h2 h.2⟩
  have hdet' : (FiniteDistribution.uniform2 t).condEntropy (fun ω => ω.1) (fun ω => localBallFamily P n' ω.1) =
      (FiniteDistribution.uniform2 t).condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) := by
    refine ConditionalEntropyDetermination.cond_entropy_eq_of_mutual_condition hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' hOmegaMem20 h
      exact SumProductStateRefinement.residue_eq_of_levels_le P hnn h
    · intro ω hω ω' hOmegaMem20 h
      exact hres _ (mem_product.1 hω).1 _ (mem_product.1 hOmegaMem20).1 h
  have hDiffEq : σ.transferCost P B C - SumProductState.mean2 σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (SumProductState.transferCost P B C) =
      ((FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) -
        (FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.1)
          (fun ω => ((ω.1 + ω.2.1, localBallFamily P σ.n ω.1), membershipBit t ω))) +
      ((FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) -
        (FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.2.2)
          (fun ω => ((ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2), membershipBit t ω))) := by
    rw [← hWeightedCondEntropySplit, ← hWeightedCondEntropySplit]
    simp only [SumProductState.mean2, SumProductState.transferCost, SumProductState.extendedGroupLaw]
    rw [hCondEntEqOnT (fun ω => ω.1 + ω.2.1)]
    ring
  have hb1 := bool_cond_entropy_drop_bounds hE _ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) (membershipBit t)
  have hb2 := bool_cond_entropy_drop_bounds hE _ hμ (fun ω => ω.2.2)
    (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (membershipBit t)
  have hEstimate := TransferCostDropComparison.scaled_potential_drop_le_cost_drop P A B C σ _ _ ε hε.le hStep hnc (by rw [hDiffEq]; linarith)
  rw [hDiffEq] at hEstimate
  set t₁ : ℝ := #A₁ / #σ.A' with ht₁
  set t₂ : ℝ := #(σ.A' \ A₁) / #σ.A' with ht₂
  have hDiffEqAlt : σ.distancePotential P B C - SumProductState.mean2 σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (SumProductState.distancePotential P B C) =
      ((FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) -
        (FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.1) (fun ω => (localBallFamily P σ.n ω.1, membershipBit t ω))) +
      ((FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) -
        (t₁ * (FiniteDistribution.uniform2 t).condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P n' ω.2.1) +
          t₂ * (FiniteDistribution.uniform2 u).condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1))) +
      ((FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) -
        (FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.1) (fun ω => (Quotient.mk σ.lam ω.1, membershipBit t ω))) +
      ((FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) -
        (FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.2.2) (fun ω => (Quotient.mk σ.mu ω.2.2, membershipBit t ω))) +
      ((FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
        (FiniteDistribution.uniform2 s).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), membershipBit t ω))) := by
    rw [← hWeightedCondEntropySplit, ← hWeightedCondEntropySplit, ← hWeightedCondEntropySplit, ← hWeightedCondEntropySplit]
    simp only [SumProductState.mean2, SumProductState.distancePotential, SumProductState.extendedGroupLaw]
    rw [hdet']
    ring
  have hc1 := bool_cond_entropy_drop_bounds hE _ hμ (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) (membershipBit t)
  have hc3 := bool_cond_entropy_drop_bounds hE _ hμ (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) (membershipBit t)
  have hMuDropBounds := bool_cond_entropy_drop_bounds hE _ hμ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (membershipBit t)
  have hFDropBounds := bool_cond_entropy_drop_bounds hE _ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) (membershipBit t)
  have hEntMiddle := cond_entropy_uniform_product_middle σ.A' B C hA' hC (fun b => b) (fun b => localBallFamily P σ.n b)
  have hEntAOne := cond_entropy_uniform_product_middle A₁ B C hAOneNonempty hC (fun b => b) (fun b => localBallFamily P n' b)
  have hEntA := cond_entropy_uniform_product_middle σ.A' B C hA' hC (fun b => valuationResidueClass q (σ.n q + g) b) (fun b => localBallFamily P σ.n b)
  have hWeightedEntropy : t₂ * (FiniteDistribution.uniform2 u).condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) =
      t₂ * (FiniteDistribution.uniform2 B).condEntropy (fun b => b) (fun b => localBallFamily P σ.n b) := by
    rcases (σ.A' \ A₁).eq_empty_or_nonempty with he | hNonzero
    · simp [ht₂, he]
    · rw [cond_entropy_uniform_product_middle (σ.A' \ A₁) B C hNonzero hC (fun b => b) (fun b => localBallFamily P σ.n b)]
  have hμB : (FiniteDistribution.uniform2 B).IsProbability := ResidueRefinementDisagreement.uniform_is_probability hB
  have hEntropyDiff : (FiniteDistribution.uniform2 B).condEntropy (fun b => b) (fun b => localBallFamily P σ.n b) -
      (FiniteDistribution.uniform2 B).condEntropy (fun b => b) (fun b => localBallFamily P n' b) =
      (FiniteDistribution.uniform2 B).condEntropy (fun b => valuationResidueClass q (σ.n q + g) b) (fun b => localBallFamily P σ.n b) := by
    have c1 := (hE (FiniteDistribution.uniform2 B) (fun b => b) (fun b => localBallFamily P σ.n b) (fun b => valuationResidueClass q (σ.n q + g) b)
      hμB).2.2.2.2.2
    have c2 := (hE (FiniteDistribution.uniform2 B) (fun b => valuationResidueClass q (σ.n q + g) b) (fun b => localBallFamily P σ.n b) (fun b => b)
      hμB).2.2.2.2.2
    have z := (hE (FiniteDistribution.uniform2 B) (fun b => valuationResidueClass q (σ.n q + g) b) (fun b => (localBallFamily P σ.n b, b))
      (fun b => valuationResidueClass q (σ.n q + g) b) hμB).2.2.2.2.1 (fun _ _ _ _ h => by
        have h2 := (Prod.ext_iff.1 h).2
        simp only at h2 ⊢
        rw [h2])
    have hChainB := ConditionalEntropyDetermination.cond_entropy_pair_swap (FiniteDistribution.uniform2 B) (fun b => b) (fun b => valuationResidueClass q (σ.n q + g) b)
      (fun b => localBallFamily P σ.n b)
    have cg : (FiniteDistribution.uniform2 B).condEntropy (fun b => b) (fun b => (localBallFamily P σ.n b, valuationResidueClass q (σ.n q + g) b)) =
        (FiniteDistribution.uniform2 B).condEntropy (fun b => b) (fun b => localBallFamily P n' b) := by
      refine ConditionalEntropyDetermination.cond_entropy_eq_of_mutual_condition hE hμB _ _ _ ?_ ?_
      · intro b _ b' _ h
        simp only [Prod.mk.injEq] at h
        rw [hn', residue_update_eq_iff2 σ.n hq hg]
        exact ⟨h.1, (coset_eq_iff_sub_mem q _ b b').1 h.2⟩
      · intro b _ b' _ h
        simp only at h
        rw [hn', residue_update_eq_iff2 σ.n hq hg] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, (coset_eq_iff_sub_mem q _ b b').2 h.2⟩
    linarith
  have hTSum : t₁ + t₂ = 1 := by
    rw [ht₁, ht₂, ← add_div, div_eq_one_iff_eq hACardNe]
    have := card_sdiff_add_card_eq_card (filter_subset (fun a => valuationResidueClass q (σ.n q + g) a = x₀ (localBallFamily P σ.n a)) σ.A')
    rw [← hA₁] at this
    exact_mod_cast (by omega : #A₁ + #(σ.A' \ A₁) = #σ.A')
  have hEntBound := (hE (FiniteDistribution.uniform2 B) (fun b => valuationResidueClass q (σ.n q + g) b) (fun b => localBallFamily P σ.n b)
    (fun b => b) hμB).1
  have hKappaLe : κ₂ ≤ t₁ := by rw [ht₁, le_div_iff₀ hACardPos]; exact hx₀
  show (FiniteDistribution.uniform2 s).condEntropy (fun ω => valuationResidueClass q (σ.n q + g) ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) ≤ _
  rw [hEntA]
  rw [hDiffEqAlt, hWeightedEntropy, hEntAOne, hEntMiddle] at hEstimate
  rw [le_div_iff₀ (mul_pos hε hκ₂)]
  set H := (FiniteDistribution.uniform2 B).condEntropy (fun b => valuationResidueClass q (σ.n q + g) b) (fun b => localBallFamily P σ.n b)
  have hTHBound : t₁ * H ≤ (FiniteDistribution.uniform2 B).condEntropy (fun b => b) (fun b => localBallFamily P σ.n b) -
      (t₁ * (FiniteDistribution.uniform2 B).condEntropy (fun b => b) (fun b => localBallFamily P n' b) +
        t₂ * (FiniteDistribution.uniform2 B).condEntropy (fun b => b) (fun b => localBallFamily P σ.n b)) := by
    have : t₂ = 1 - t₁ := by linarith
    rw [this, ← hEntropyDiff]
    ring_nf
    linarith
  have hKappaH : κ₂ * H ≤ t₁ * H := mul_le_mul_of_nonneg_right hKappaLe hEntBound
  nlinarith [hc1.1, hc3.1, hMuDropBounds.1, hFDropBounds.1, hb1.2, hb2.2]

end ArithmeticResults.SumProduct2.ResidueEntropyTransfer
