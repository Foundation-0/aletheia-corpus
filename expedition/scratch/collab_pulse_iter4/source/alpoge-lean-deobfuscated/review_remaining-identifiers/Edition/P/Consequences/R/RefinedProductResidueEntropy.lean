/- Reading edition
Combines stability, valuation spread, and a conditional residue entropy bound for the
second set to control refined product residues given the pair partition.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.V.ValuationSubgroupsAndResidues
public import P.Consequences.I.IntegerEntropyFirstMomentBound
public import P.Consequences.R.RoundedValuationResidueEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.RefinedProductEntropy
open Finset Real NumberField IsDedekindDomain ValuationSubgroups RoundedValuationResidues
open scoped Classical

section Laws
variable {Ω α β γ : Type}

private lemma partition_entropy_comp_injective (μ : FiniteDistribution Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.partitionEntropy (fun ω => f (X ω)) = μ.partitionEntropy X := by
  unfold FiniteDistribution.partitionEntropy
  rw [show μ.supp.image (fun ω => f (X ω)) = (μ.supp.image X).image f by rw [Finset.image_image]; rfl,
    Finset.sum_image fun x _ y _ h => hf h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [FiniteDistribution.hProb2, hf.eq_iff]

private lemma cond_entropy_pair_swap (μ : FiniteDistribution Ω) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    μ.condEntropy (fun ω => (Z ω, X ω)) Y = μ.condEntropy (fun ω => (X ω, Z ω)) Y := by
  unfold FiniteDistribution.condEntropy
  congr 1
  have h := partition_entropy_comp_injective μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h

private lemma cond_entropy_le_of_determined_by_pair2 (hE : EntropyBasics) (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.IsDeterminedBy (fun ω => (W ω, Y ω)) X) : μ.condEntropy X W ≤ μ.condEntropy Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := cond_entropy_pair_swap μ X Y W
  linarith

private lemma cond_entropy_drop_le_cond_entropy (hE : EntropyBasics) (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hDataZ : μ.IsDeterminedBy (fun ω => (Y ω, X ω)) Z)
    (hY : μ.IsDeterminedBy (fun ω => (Y ω, Z ω)) Y') : μ.condEntropy X Y - μ.condEntropy X Y' ≤ μ.condEntropy Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 hDataZ
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := cond_entropy_pair_swap μ X Z Y
  linarith

private lemma cond_entropy_drop_le_of_refinement (hE : EntropyBasics) (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hY : μ.IsDeterminedBy Y' (fun ω => (Y ω, Z ω))) :
    μ.condEntropy Z Y - μ.condEntropy Z (fun ω => (Y ω, X ω)) ≤ μ.condEntropy X Y - μ.condEntropy X Y' := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h4 := (hE μ X (fun ω => (Y ω, Z ω)) Y' hμ).2.2.2.1 hY
  have h5 := cond_entropy_pair_swap μ X Z Y
  linarith

private lemma uniform_is_probability (s : Finset Ω) (hs : s.Nonempty) : (FiniteDistribution.uniform2 s).IsProbability := by
  refine ⟨fun _ => by simp [FiniteDistribution.uniform2], ?_⟩
  simp only [FiniteDistribution.uniform2, Finset.sum_const, nsmul_eq_mul]
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

end Laws

variable {K : Type} [Field K] [NumberField K]

def valuationEntropyBound (K₁ : ℝ) : ℝ := 3 + Real.log (2 + 3 * K₁)

private lemma residue_class_eq_iff_sub_mem2 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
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

theorem refined_product_residue_entropy_le (hE : EntropyBasics) {ε κ K₁ constC7 : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : SumProductState K} (hB : B.Nonempty)
    (hC : C.Nonempty) (hcNotZero : (0 : K) ∉ C) (hst : σ.IsStuck P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (hSpread : σ.HasValuationSpread B C q Δ m K₁ κ₁)
    (hy : (σ.extendedGroupLaw B C).condEntropy (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) ≤ constC7) :
    (σ.extendedGroupLaw B C).condEntropy (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ valuationEntropyBound K₁ + (valuationEntropyBound K₁ + constC7) / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨hSubset, hANonempty, hAAux, hVProp, hPair4⟩ := hV
  obtain ⟨hΔ, hm, hMuProp, -⟩ := hSpread
  have hμ : (σ.extendedGroupLaw B C).IsProbability := uniform_is_probability _ (hANonempty.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.extendedGroupLaw B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, Finset.mem_product] using hω
  have hg : 1 ≤ lift Δ := by simp only [lift, ceilThird]; omega
  set n' := Function.update σ.n q (σ.n q + lift Δ) with hn'
  have hBallAway : ∀ x q', q' ≠ q → localBallFamily P n' x q' = localBallFamily P σ.n x q' := by
    intro x q' hqNe
    simp only [localBallFamily, hn', Function.update_of_ne hqNe]
  have hBallAtQ : ∀ x, localBallFamily P n' x q = valuationResidueClass q (σ.n q + lift Δ) x := by
    intro x
    rw [residue_apply_eq_coset q n' x hq]
    simp [hn', valuationResidueClass]
  have hBallInj : ∀ a a', localBallFamily P n' a = localBallFamily P n' a' →
      localBallFamily P σ.n a = localBallFamily P σ.n a' ∧ a - a' ∈ valuationSubgroup q (σ.n q + lift Δ) := by
    intro a a' h
    have hq' : a - a' ∈ valuationSubgroup q (σ.n q + lift Δ) := by
      have := congrFun h q
      rw [hBallAtQ, hBallAtQ, residue_class_eq_iff_sub_mem2] at this
      exact this
    refine ⟨funext fun q' => ?_, hq'⟩
    by_cases hqNe : q' = q
    · subst hqNe
      rw [residue_apply_eq_iff_sub_mem q' σ.n a a' hq]
      exact valuation_subgroup_antitone q' (by omega) hq'
    · rw [← hBallAway a q' hqNe, ← hBallAway a' q' hqNe, h]
  have hBallEqImplies : ∀ a a', localBallFamily P σ.n a = localBallFamily P σ.n a' →
      valuationResidueClass q (σ.n q + lift Δ) a = valuationResidueClass q (σ.n q + lift Δ) a' → localBallFamily P n' a = localBallFamily P n' a' := by
    intro a a' h1 h2
    funext q'
    by_cases hqNe : q' = q
    · subst hqNe
      rw [hBallAtQ, hBallAtQ, h2]
    · rw [hBallAway a q' hqNe, hBallAway a' q' hqNe, h1]
  let keyMap : K × K → ℤ × Set K := fun p =>
    (roundedValuationLevel q m Δ p.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ roundedValuationLevel q m Δ c = roundedValuationLevel q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ keyMap p = keyMap p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : SumProductState K := ⟨σ.A', n', σ.lam, mu', F'⟩
  let τ₂ : SumProductState K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have hTauValid : SumProductState.IsStandard P A C τ₁ := by
    refine ⟨hSubset, hANonempty, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨hAAux a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz hPair
      refine ⟨hVProp a ha a' ha' c hc c' hc' hz hPair.1, ?_⟩
      show (roundedValuationLevel q m Δ c, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ c) (a * c)) =
        (roundedValuationLevel q m Δ c', valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ c') (a' * c'))
      rw [hPair.2, hz]
    · intro a ha a' ha' c hc h
      obtain ⟨h1, h2⟩ := hBallInj a a' h
      refine ⟨hPair4 a ha a' ha' c hc h1, ?_⟩
      show (roundedValuationLevel q m Δ c, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ c) (a * c)) =
        (roundedValuationLevel q m Δ c, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => hcNotZero (h0 ▸ hc)
      have := mul_mem_valuation_subgroup q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((residue_class_eq_iff_sub_mem2 _ _ _ _).2 ?_)
      exact valuation_subgroup_antitone q (by linarith [rounded_level_le_valuation q m hΔ c]) this
  have hStep : SumProductState.ForwardStep P A C σ τ₁ τ₂ := by
    refine ⟨hTauValid, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
      by_cases hqNe : q' = q
      · subst hqNe
        show σ.n q' ≤ Function.update σ.n q' (σ.n q' + lift Δ) q'
        rw [Function.update_self]
        omega
      · show σ.n q' ≤ Function.update σ.n q (σ.n q + lift Δ) q'
        rw [Function.update_of_ne hqNe]
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hcard : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast hANonempty.card_pos.ne'
  have hMomentEq : ∀ f : SumProductState K → ℝ, SumProductState.mean2 σ τ₁ τ₂ f = f τ₁ := by
    intro f
    show (#σ.A' / #σ.A' : ℝ) * f τ₁ + (#(∅ : Finset K) / #σ.A' : ℝ) * f τ₂ = f τ₁
    rw [div_self hcard]
    simp
  have hNotCompat := hnc τ₁ τ₂
  unfold SumProductState.IsGoodSplit at hNotCompat
  rw [hMomentEq, hMomentEq] at hNotCompat
  set μ := σ.extendedGroupLaw B C with hMuDef
  have hCondEntBound : μ.condEntropy (fun ω => roundedValuationLevel q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤ valuationEntropyBound K₁ := by
    set J : K × K × K → ℤ := fun ω => (valuationOrder2 q ω.2.2 - m ω.2.2) / ceilThird Δ with hIndexJ
    have hd := third_ceiling_pos hΔ
    have h1 : μ.condEntropy (fun ω => roundedValuationLevel q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
        μ.condEntropy J (fun ω => Quotient.mk σ.mu ω.2.2) := by
      refine cond_entropy_le_of_determined_by_pair2 hE μ hμ _ _ _ fun ω hω ω' hOmegaMem16 h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hMEq : m ω.2.2 = m ω'.2.2 := hm _ (hsupp ω hω).2.2 _ (hsupp ω' hOmegaMem16).2.2 (Quotient.exact h1)
      show m ω.2.2 + ceilThird Δ * J ω = m ω'.2.2 + ceilThird Δ * J ω'
      rw [hMEq, h2]
    have h2 := (hE μ J (fun ω => Quotient.mk σ.mu ω.2.2) J hμ).2.1
    have h3 := IntegerEntropyFirstMoment.int_entropy_le_log_first_moment μ J hμ
    have hJBound : ∀ ω, |(J ω : ℝ)| ≤ |(valuationOrder2 q ω.2.2 : ℝ) - m ω.2.2| / ceilThird Δ + 1 := by
      intro ω
      have e1 := Int.mul_ediv_add_emod (valuationOrder2 q ω.2.2 - m ω.2.2) (ceilThird Δ)
      have e2 := Int.emod_nonneg (valuationOrder2 q ω.2.2 - m ω.2.2) hd.ne'
      have hModLt := Int.emod_lt_of_pos (valuationOrder2 q ω.2.2 - m ω.2.2) hd
      have hdR : (0 : ℝ) < ceilThird Δ := by exact_mod_cast hd
      have key : (ceilThird Δ : ℝ) * |(J ω : ℝ)| ≤ |(valuationOrder2 q ω.2.2 : ℝ) - m ω.2.2| + ceilThird Δ := by
        have hDivDecomp : (ceilThird Δ : ℝ) * (J ω : ℝ) + ((valuationOrder2 q ω.2.2 - m ω.2.2) % ceilThird Δ : ℤ) =
            (valuationOrder2 q ω.2.2 : ℝ) - m ω.2.2 := by exact_mod_cast e1
        have hModNonneg : (0 : ℝ) ≤ ((valuationOrder2 q ω.2.2 - m ω.2.2) % ceilThird Δ : ℤ) := by exact_mod_cast e2
        have hModLtDelta : (((valuationOrder2 q ω.2.2 - m ω.2.2) % ceilThird Δ : ℤ) : ℝ) < ceilThird Δ := by exact_mod_cast hModLt
        rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
        have : (ceilThird Δ : ℝ) * (J ω : ℝ) = ((valuationOrder2 q ω.2.2 : ℝ) - m ω.2.2) -
            ((valuationOrder2 q ω.2.2 - m ω.2.2) % ceilThird Δ : ℤ) := by linarith
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hModNonneg]
        linarith
      rw [div_add_one hdR.ne', le_div_iff₀ hdR]
      linarith
    have hExpectBound : μ.expect2 (fun ω => |(J ω : ℝ)|) ≤ 1 + 3 * K₁ := by
      have hdR : (0 : ℝ) < ceilThird Δ := by exact_mod_cast hd
      have hDeltaLe : (Δ : ℝ) ≤ 3 * ceilThird Δ := by
        have : (Δ : ℤ) ≤ 3 * ceilThird Δ := by unfold ceilThird; omega
        exact_mod_cast this
      have hle : μ.expect2 (fun ω => |(J ω : ℝ)|) ≤
          μ.expect2 (fun ω => |(valuationOrder2 q ω.2.2 : ℝ) - m ω.2.2|) / ceilThird Δ + 1 := by
        unfold FiniteDistribution.expect2
        calc ∑ ω ∈ μ.supp, μ.w ω * |(J ω : ℝ)|
            ≤ ∑ ω ∈ μ.supp, μ.w ω * (|(valuationOrder2 q ω.2.2 : ℝ) - m ω.2.2| / ceilThird Δ + 1) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hJBound ω) (hμ.1 ω)
          _ = (∑ ω ∈ μ.supp, μ.w ω * |(valuationOrder2 q ω.2.2 : ℝ) - m ω.2.2|) / ceilThird Δ + ∑ ω ∈ μ.supp, μ.w ω := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              ring
          _ = _ := by rw [hμ.2]
      have hK : μ.expect2 (fun ω => |(valuationOrder2 q ω.2.2 : ℝ) - m ω.2.2|) / ceilThird Δ ≤ 3 * K₁ := by
        rw [div_le_iff₀ hdR]
        nlinarith
      linarith
    have hExpectNonneg : 0 ≤ μ.expect2 (fun ω => |(J ω : ℝ)|) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
    have h4 : Real.log (1 + μ.expect2 fun ω => |(J ω : ℝ)|) ≤ Real.log (2 + 3 * K₁) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold valuationEntropyBound
    linarith
  have hCostDiff : σ.transferCost P B C - τ₁.transferCost P B C ≤ constC7 + valuationEntropyBound K₁ := by
    have hSigmaCost : σ.transferCost P B C = μ.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have hCostEq : τ₁.transferCost P B C = μ.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P n' ω.1)) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c1 := cond_entropy_drop_le_cond_entropy hE μ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1))
      (fun ω => (ω.1 + ω.2.1, localBallFamily P n' ω.1)) (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.1)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show valuationResidueClass q _ ω.1 = valuationResidueClass q _ ω'.1
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨hFstEq, h12⟩ := Prod.mk.inj h1
        show (ω.1 + ω.2.1, localBallFamily P n' ω.1) = (ω'.1 + ω'.2.1, localBallFamily P n' ω'.1)
        rw [hFstEq, hBallEqImplies _ _ h12 h2])
    have hEntropyLe3 : μ.condEntropy (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) ≤
        μ.condEntropy (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.2.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) :=
      cond_entropy_le_of_determined_by_pair2 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨hFstEq, -⟩ := Prod.mk.inj h1
        show valuationResidueClass q _ ω.1 = valuationResidueClass q _ ω'.1
        have h2' : valuationResidueClass q (σ.n q + lift Δ) ω.2.1 = valuationResidueClass q (σ.n q + lift Δ) ω'.2.1 := h2
        rw [residue_class_eq_iff_sub_mem2] at h2' ⊢
        have e : ω.1 - ω'.1 = -(ω.2.1 - ω'.2.1) := by linear_combination hFstEq
        rw [e]
        exact neg_mem h2'
    have hEntropy := (hE μ (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1)
      (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨hFstEq, h12⟩ := Prod.mk.inj h
        show localBallFamily P σ.n ω.2.1 = localBallFamily P σ.n ω'.2.1
        funext q'
        by_cases hq' : q' ∈ P
        · rw [residue_apply_eq_iff_sub_mem q' σ.n _ _ hq']
          have := (residue_apply_eq_iff_sub_mem q' σ.n _ _ hq').1 (congrFun h12 q')
          have e : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hFstEq
          rw [e]
          exact neg_mem this
        · simp [localBallFamily, hq'])
    have c2 := cond_entropy_drop_le_cond_entropy hE μ hμ (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) (fun ω => roundedValuationLevel q m Δ ω.2.2)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show roundedValuationLevel q m Δ ω.2.2 = roundedValuationLevel q m Δ ω'.2.2
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨hFstEq, h12⟩ := Prod.mk.inj h1
        obtain ⟨hSqEq, hQuotEq⟩ := Prod.mk.inj h12
        have hr : mu'.r ω.2.2 ω'.2.2 := ⟨Quotient.exact hQuotEq, h2⟩
        show (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2) =
          (ω'.1 * ω'.2.2, Quotient.mk σ.lam ω'.1, Quotient.mk mu' ω'.2.2)
        rw [hFstEq, hSqEq, Quotient.sound (s := mu') hr])
    have hEntIneq2 := (hE μ (fun ω => roundedValuationLevel q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨-, hSndEq⟩ := Prod.mk.inj h2
        exact hSndEq)
    rw [hSigmaCost, hCostEq]
    linarith
  have hEntropyLe : μ.condEntropy (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - valuationEntropyBound K₁ ≤
      σ.distancePotential P B C - τ₁.distancePotential P B C := by
    have hp1 : σ.distancePotential P B C = μ.condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) +
        μ.condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) +
        μ.condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.distancePotential P B C = μ.condEntropy (fun ω => ω.1) (fun ω => localBallFamily P n' ω.1) +
        μ.condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P n' ω.2.1) +
        μ.condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have g1 := (hE μ (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) (fun ω => localBallFamily P n' ω.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (hBallInj _ _ h).1)
    have g2 := (hE μ (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) (fun ω => localBallFamily P n' ω.2.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (hBallInj _ _ h).1)
    have hEntMono := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have hProdEnt := cond_entropy_drop_le_of_refinement hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have hResEq : keyMap (ω.1, ω.2.2) = keyMap (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), keyMap (ω.1, ω.2.2)) = (Quotient.mk σ.F (ω'.1, ω'.2.2), keyMap (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, hResEq])
    have hEntropyBound : μ.condEntropy (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.condEntropy (fun ω => roundedValuationLevel q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      cond_entropy_le_of_determined_by_pair2 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : roundedValuationLevel q m Δ ω.2.2 = roundedValuationLevel q m Δ ω'.2.2 := h2
        have hProdEq : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (roundedValuationLevel q m Δ ω'.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
        rw [h2', hProdEq]
    have hEntIneq := (hE μ (fun ω => roundedValuationLevel q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) hμ).2.2.2.1 (fun ω hω ω' hOmegaMem16 h => by
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact Quotient.sound (hAAux _ (hsupp ω hω).1 _ (hsupp ω' hOmegaMem16).1 _ (hsupp ω hω).2.2 _ (hsupp ω' hOmegaMem16).2.2
          (Quotient.exact h1)))
    rw [hp1, hp2]
    linarith
  have hK₂ : 0 ≤ valuationEntropyBound K₁ := by
    unfold valuationEntropyBound
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 3 * K₁ by linarith)
    linarith
  have hAuxConstNonneg2 : 0 ≤ constC7 :=
    le_trans (hE μ (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) (fun ω => ω) hμ).1 hy
  by_cases hlt : τ₁.distancePotential P B C < σ.distancePotential P B C
  · have hc : ¬ (σ.transferCost P B C - τ₁.transferCost P B C ≤ ε * (σ.distancePotential P B C - τ₁.distancePotential P B C)) :=
      fun h => hNotCompat ⟨hStep, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left hEntropyLe hε.le
    have h2 : μ.condEntropy (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - valuationEntropyBound K₁ < (valuationEntropyBound K₁ + constC7) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    linarith
  · rw [not_lt] at hlt
    have : 0 ≤ (valuationEntropyBound K₁ + constC7) / ε := div_nonneg (by linarith) hε.le
    linarith

end ArithmeticResults.SumProduct2.RefinedProductEntropy
