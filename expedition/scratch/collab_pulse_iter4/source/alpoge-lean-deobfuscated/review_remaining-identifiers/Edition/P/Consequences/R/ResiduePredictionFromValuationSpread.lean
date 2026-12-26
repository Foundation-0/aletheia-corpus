/- Reading edition
Combines a product residue entropy bound with coupling estimates to construct a predictor
for refined residues on an explicitly bounded fraction of the first set.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.V.ValuationSubgroupsAndResidues
public import P.Consequences.I.IntegerEntropyFirstMomentBound
public import P.Consequences.R.RoundedValuationResidueEstimates
public import P.Consequences.E.EntropyLawsAndCouplingMarginals
public import P.Consequences.R.ResiduePredictionCopyBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ResiduePrediction
open Finset Real NumberField IsDedekindDomain ValuationSubgroups RoundedValuationResidues
open scoped Classical

section Laws
variable {Ω α β γ : Type}

private lemma entropy_comp_injective (μ : FiniteDistribution Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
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
  have h := entropy_comp_injective μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h

private lemma cond_entropy_le_of_determined_by_pair (hE : EntropyBasics) (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.IsDeterminedBy (fun ω => (W ω, Y ω)) X) : μ.condEntropy X W ≤ μ.condEntropy Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := cond_entropy_pair_swap μ X Y W
  linarith

private lemma entropy_drop_le_aux_cond_entropy (hE : EntropyBasics) (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hDataZ : μ.IsDeterminedBy (fun ω => (Y ω, X ω)) Z)
    (hY : μ.IsDeterminedBy (fun ω => (Y ω, Z ω)) Y') : μ.condEntropy X Y - μ.condEntropy X Y' ≤ μ.condEntropy Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 hDataZ
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := cond_entropy_pair_swap μ X Z Y
  linarith

private lemma entropy_drop_le_of_refinement (hE : EntropyBasics) (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {δ : Type} (X : Ω → α) (Y : Ω → β)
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

private lemma residue_class_eq_iff_sub_mem (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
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

private lemma product_residue_entropy_le (hE : EntropyBasics) {ε κ K₁ : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : SumProductState K} (hB : B.Nonempty)
    (hC : C.Nonempty) (hcNotZero : (0 : K) ∉ C) (hst : σ.IsStuck P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (hSpread : σ.HasValuationSpread B C q Δ m K₁ κ₁) :
    (σ.extendedGroupLaw B C).condEntropy (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ valuationEntropyBound K₁ + 2 * valuationEntropyBound K₁ / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨hSubset, hANonempty, hAAux, hVProp10, hPair4⟩ := hV
  obtain ⟨hΔ, hm, hMuProp, -⟩ := hSpread
  have hμ : (σ.extendedGroupLaw B C).IsProbability := uniform_is_probability _ (hANonempty.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.extendedGroupLaw B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, Finset.mem_product] using hω
  let residueKey : K × K → ℤ × Set K := fun p =>
    (roundedValuationLevel q m Δ p.2, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ roundedValuationLevel q m Δ c = roundedValuationLevel q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ residueKey p = residueKey p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : SumProductState K := ⟨σ.A', σ.n, σ.lam, mu', F'⟩
  let τ₂ : SumProductState K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have hTauValid : SumProductState.IsStandard P A C τ₁ := by
    refine ⟨hSubset, hANonempty, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨hAAux a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz hPair
      refine ⟨hVProp10 a ha a' ha' c hc c' hc' hz hPair.1, ?_⟩
      show (roundedValuationLevel q m Δ c, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ c) (a * c)) =
        (roundedValuationLevel q m Δ c', valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ c') (a' * c'))
      rw [hPair.2, hz]
    · intro a ha a' ha' c hc h
      refine ⟨hPair4 a ha a' ha' c hc h, ?_⟩
      show (roundedValuationLevel q m Δ c, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ c) (a * c)) =
        (roundedValuationLevel q m Δ c, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => hcNotZero (h0 ▸ hc)
      have h2 := (residue_apply_eq_iff_sub_mem q σ.n a a' hq).1 (congrFun h q)
      have := mul_mem_valuation_subgroup q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((residue_class_eq_iff_sub_mem _ _ _ _).2 ?_)
      exact valuation_subgroup_antitone q (by linarith [rounded_level_le_valuation q m hΔ c]) this
  have hStep : SumProductState.ForwardStep P A C σ τ₁ τ₂ := by
    refine ⟨hTauValid, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨le_rfl, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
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
      refine cond_entropy_le_of_determined_by_pair hE μ hμ _ _ _ fun ω hω ω' hOmegaMem16 h => ?_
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
  have hCostDiff : σ.transferCost P B C - τ₁.transferCost P B C ≤ valuationEntropyBound K₁ := by
    have hSigmaCost : σ.transferCost P B C = μ.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have hTauCost : τ₁.transferCost P B C = μ.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c2 := entropy_drop_le_aux_cond_entropy hE μ hμ (fun ω => ω.2.2)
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
    rw [hSigmaCost, hTauCost]
    linarith
  have hJointEnt : μ.condEntropy (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - valuationEntropyBound K₁ ≤ σ.distancePotential P B C - τ₁.distancePotential P B C := by
    have hp1 : σ.distancePotential P B C = μ.condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) +
        μ.condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) +
        μ.condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.distancePotential P B C = μ.condEntropy (fun ω => ω.1) (fun ω => localBallFamily P σ.n ω.1) +
        μ.condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) +
        μ.condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have hEntMono := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have hProdEnt := entropy_drop_le_of_refinement hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (roundedValuationLevel q m Δ ω.2.2,
        valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have hResEq : residueKey (ω.1, ω.2.2) = residueKey (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), residueKey (ω.1, ω.2.2)) =
          (Quotient.mk σ.F (ω'.1, ω'.2.2), residueKey (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, hResEq])
    have hJointEnt2 : μ.condEntropy (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.condEntropy (fun ω => roundedValuationLevel q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      cond_entropy_le_of_determined_by_pair hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : roundedValuationLevel q m Δ ω.2.2 = roundedValuationLevel q m Δ ω'.2.2 := h2
        have hProdEq : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (roundedValuationLevel q m Δ ω'.2.2, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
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
  have hEntropyDivNonneg : 0 ≤ valuationEntropyBound K₁ / ε := div_nonneg hK₂ hε.le
  by_cases hlt : τ₁.distancePotential P B C < σ.distancePotential P B C
  · have hc : ¬ (σ.transferCost P B C - τ₁.transferCost P B C ≤ ε * (σ.distancePotential P B C - τ₁.distancePotential P B C)) :=
      fun h => hNotCompat ⟨hStep, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left hJointEnt hε.le
    have h2 : μ.condEntropy (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - valuationEntropyBound K₁ < valuationEntropyBound K₁ / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have : 2 * valuationEntropyBound K₁ / ε = 2 * (valuationEntropyBound K₁ / ε) := by ring
    linarith
  · rw [not_lt] at hlt
    have : 2 * valuationEntropyBound K₁ / ε = 2 * (valuationEntropyBound K₁ / ε) := by ring
    linarith

def productEntropyBound (ε K₁ : ℝ) : ℝ := valuationEntropyBound K₁ + 2 * valuationEntropyBound K₁ / ε

def predictionFraction (ε κ₁ K₁ : ℝ) : ℝ := κ₁ / 4 * Real.exp (-4 * productEntropyBound ε K₁ / κ₁)

section DisjointCopySystem
variable {Ω γ : Type}

private lemma coupling_prob_swap (μ : FiniteDistribution Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.copyFiltration W).hProb2 (fun x => E x.swap) = (μ.copyFiltration W).hProb2 E := by
  unfold FiniteDistribution.hProb2 FiniteDistribution.copyFiltration
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hx.1.2, mul_comm]

private lemma pushforward_is_probability (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (W : Ω → γ) : (μ.copyFiltration W).IsProbability := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold FiniteDistribution.copyFiltration
    exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (Finset.sum_nonneg fun ω _ => hμ.1 ω)
  · have h := DistributionIdentities.coupling_fst_prob μ W hμ (fun _ => True)
    simp only [FiniteDistribution.hProb2] at h
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    rw [h, hμ.2]

private lemma prob_union_le (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E F : Ω → Prop) :
    μ.hProb2 (fun ω => E ω ∨ F ω) ≤ μ.hProb2 E + μ.hProb2 F := by
  simp only [FiniteDistribution.hProb2, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hμ.1 ω
  split_ifs <;> simp_all

end DisjointCopySystem

theorem exists_refined_residue_predictor (hE : EntropyBasics) (hC' : ConditionalGuessing) {ε κ κ₁ K₁ : ℝ} (hε : 0 < ε) (hκ₁ : 0 < κ₁)
    (hK₁ : 0 < K₁) {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : SumProductState K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hcNotZero : (0 : K) ∉ C) (hst : σ.IsStuck P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} (hScaled8 : σ.HasValuationSpread B C q Δ m K₁ κ₁) :
    ∃ x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K, predictionFraction ε κ₁ K₁ * #σ.A' ≤
      #(σ.A'.filter fun a => valuationResidueClass q (σ.n q + lift Δ) a = x₀ (localBallFamily P σ.n a)) := by
  have hK₃ := product_residue_entropy_le hE hε hK₁ hB hC hcNotZero hst hq hScaled8
  obtain ⟨hV, -, -, -⟩ := hst
  obtain ⟨-, hANonempty, -, hVProp10, hPair4⟩ := hV
  obtain ⟨hΔ, -, -, hFourKSpec⟩ := hScaled8
  set μ := σ.extendedGroupLaw B C with hMuDef
  have hμ : μ.IsProbability := uniform_is_probability _ (hANonempty.product (hB.product hC))
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [hMuDef, SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, Finset.mem_product] using hω
  set ν := μ.copyFiltration σ.hIncl with hNuDef
  have hν : ν.IsProbability := pushforward_is_probability μ hμ σ.hIncl
  have hSuppProp : ∀ x ∈ ν.supp, x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp ∧ σ.hIncl x.1 = σ.hIncl x.2 := fun x hx => by
    simp only [hNuDef, FiniteDistribution.copyFiltration, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  set keyMap : K × K × K → ℤ × Set K := fun ω =>
    (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)) with hAuxEstimate5
  set V : (K × K × K) × (K × K × K) → (HeightOneSpectrum (𝓞 K) → Set K) × K :=
    fun x => (localBallFamily P σ.n x.1.1, x.1.2.2) with hV
  have hThetaEnt : ν.condEntropy (fun x => keyMap x.2) V ≤ productEntropyBound ε K₁ := by
    have h1 : ν.condEntropy (fun x => keyMap x.2) V ≤ ν.condEntropy (fun x => keyMap x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) :=
      (hE ν (fun x => keyMap x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) V hν).2.2.2.1 (fun x hx y hy h => by
        obtain ⟨hx1, hx2, hxw⟩ := hSuppProp x hx
        obtain ⟨hy1, hy2, hyw⟩ := hSuppProp y hy
        obtain ⟨hr, hc⟩ := Prod.mk.inj h
        have fx : σ.F.r (x.1.1, x.1.2.2) (x.2.1, x.2.2.2) := by
          simp only [SumProductState.hIncl, Prod.mk.injEq, Quotient.eq] at hxw
          exact hVProp10 _ (hsupp _ hx1).1 _ (hsupp _ hx2).1 _ (hsupp _ hx1).2.2 _ (hsupp _ hx2).2.2 hxw.1 hxw.2.2
        have hFRel : σ.F.r (y.1.1, y.1.2.2) (y.2.1, y.2.2.2) := by
          simp only [SumProductState.hIncl, Prod.mk.injEq, Quotient.eq] at hyw
          exact hVProp10 _ (hsupp _ hy1).1 _ (hsupp _ hy2).1 _ (hsupp _ hy1).2.2 _ (hsupp _ hy2).2.2 hyw.1 hyw.2.2
        have hc' : x.1.2.2 = y.1.2.2 := hc
        have fxy : σ.F.r (x.1.1, x.1.2.2) (y.1.1, y.1.2.2) := by
          rw [← hc']
          exact hPair4 _ (hsupp _ hx1).1 _ (hsupp _ hy1).1 _ (hsupp _ hx1).2.2 hr
        exact Quotient.sound (σ.F.iseqv.trans (σ.F.iseqv.symm fx) (σ.F.iseqv.trans fxy hFRel)))
    have h2 : ν.condEntropy (fun x => keyMap x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) =
        μ.condEntropy keyMap (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
      DistributionIdentities.cond_entropy_eq_of_same_joint_law ν μ _ _ _ _ fun E =>
        DistributionIdentities.coupling_snd_prob μ σ.hIncl hμ (fun ω => E (keyMap ω, Quotient.mk σ.F (ω.1, ω.2.2)))
    rw [h2] at h1
    exact h1.trans hK₃
  set gapEvent : (K × K × K) × (K × K × K) → Prop := fun x => (Δ : ℤ) ≤ valuationOrder2 q x.2.2.2 - valuationOrder2 q x.1.2.2 with hEventDef
  have hEventDef : κ₁ / 2 ≤ ν.hProb2 gapEvent := by
    have h1 : ν.hProb2 (fun p => (Δ : ℤ) ≤ |valuationOrder2 q p.1.2.2 - valuationOrder2 q p.2.2.2|) ≤
        ν.hProb2 (fun x => gapEvent x.swap) + ν.hProb2 gapEvent := by
      refine le_trans (ResiduePredictionCopyBound.prob_mono_on_support2 ν hν.1 fun x _ hx => ?_) (prob_union_le ν hν _ _)
      show (Δ : ℤ) ≤ valuationOrder2 q x.1.2.2 - valuationOrder2 q x.2.2.2 ∨ (Δ : ℤ) ≤ valuationOrder2 q x.2.2.2 - valuationOrder2 q x.1.2.2
      rcases le_abs'.1 hx with h | h
      · right; omega
      · left; omega
    rw [coupling_prob_swap] at h1
    linarith
  obtain ⟨τ, hτ⟩ := hC' ν (fun x => keyMap x.2) V gapEvent (productEntropyBound ε K₁) (κ₁ / 2) hν (by positivity) hThetaEnt hEventDef
  let x₀' : (HeightOneSpectrum (𝓞 K) → Set K) × K → Set K := fun v =>
    valuationResidueClass q (σ.n q + lift Δ) (Classical.epsilon (fun s : K => s ∈ (τ v).2) / v.2)
  have hThetaRes : ∀ x ∈ ν.supp, gapEvent x → keyMap x.2 = τ (V x) →
      valuationResidueClass q (σ.n q + lift Δ) x.1.1 = x₀' (localBallFamily P σ.n x.1.1, x.1.2.2) := by
    intro x hx hg ht
    obtain ⟨hx1, hx2, hxw⟩ := hSuppProp x hx
    have hc0 : x.1.2.2 ≠ 0 := fun h0 => hcNotZero (h0 ▸ (hsupp _ hx1).2.2)
    have hz : x.1.1 * x.1.2.2 = x.2.1 * x.2.2.2 := by
      simp only [SumProductState.hIncl, Prod.mk.injEq] at hxw
      exact hxw.1
    have hResSnd : (τ (V x)).2 = valuationResidueClass q (σ.n q + roundedValuationLevel q m Δ x.2.2.2) (x.2.1 * x.2.2.2) := by
      rw [← ht]
    have hResNonempty : ∃ s : K, s ∈ (τ (V x)).2 := ⟨x.2.1 * x.2.2.2, by rw [hResSnd]; simp [valuationResidueClass]⟩
    have hs := Classical.epsilon_spec hResNonempty
    set s := Classical.epsilon (fun s : K => s ∈ (τ (V x)).2) with hsDef
    rw [hResSnd] at hs
    have hs' : s - x.1.1 * x.1.2.2 ∈ valuationSubgroup q (σ.n q + roundedValuationLevel q m Δ x.2.2.2) := by
      rw [hz]; exact hs
    have hm1 := mul_mem_valuation_subgroup q hs' (inv_ne_zero hc0)
    rw [valuation_inv2] at hm1
    have hlv := valuation_lt_rounded_level_add_width q m hΔ x.2.2.2
    have hmem : s / x.1.2.2 - x.1.1 ∈ valuationSubgroup q (σ.n q + lift Δ) := by
      have e : s / x.1.2.2 - x.1.1 = (s - x.1.1 * x.1.2.2) * (x.1.2.2)⁻¹ := by field_simp
      rw [e]
      refine valuation_subgroup_antitone q ?_ hm1
      have hg' : (Δ : ℤ) ≤ valuationOrder2 q x.2.2.2 - valuationOrder2 q x.1.2.2 := hg
      unfold lift
      omega
    show valuationResidueClass q (σ.n q + lift Δ) x.1.1 = valuationResidueClass q (σ.n q + lift Δ) (s / x.1.2.2)
    rw [residue_class_eq_iff_sub_mem]
    have := neg_mem hmem
    rwa [neg_sub] at this
  have hProbLower : predictionFraction ε κ₁ K₁ ≤
      μ.hProb2 (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.1 = x₀' (localBallFamily P σ.n ω.1, ω.2.2)) := by
    have e : κ₁ / 2 / 2 * Real.exp (-2 * productEntropyBound ε K₁ / (κ₁ / 2)) = predictionFraction ε κ₁ K₁ := by
      unfold predictionFraction
      rw [show -2 * productEntropyBound ε K₁ / (κ₁ / 2) = -4 * productEntropyBound ε K₁ / κ₁ by field_simp; ring]
      ring
    rw [← e, ← DistributionIdentities.coupling_fst_prob μ σ.hIncl hμ]
    exact hτ.trans (ResiduePredictionCopyBound.prob_mono_on_support2 ν hν.1 fun x hx h => hThetaRes x hx h.1 h.2)
  set g : K → ℕ := fun c => #(σ.A'.filter fun a => valuationResidueClass q (σ.n q + lift Δ) a = x₀' (localBallFamily P σ.n a, c))
    with hg
  obtain ⟨c₀, hc₀, hmax⟩ := C.exists_max_image g hC
  refine ⟨fun r => x₀' (r, c₀), ?_⟩
  have hCardEq : #((σ.A' ×ˢ B ×ˢ C).filter fun ω =>
      valuationResidueClass q (σ.n q + lift Δ) ω.1 = x₀' (localBallFamily P σ.n ω.1, ω.2.2)) = #B * ∑ c ∈ C, g c := by
    simp only [hg, Finset.card_filter, Finset.sum_product]
    have hb : ∀ a, (∑ _b ∈ B, ∑ c ∈ C, if valuationResidueClass q (σ.n q + lift Δ) a = x₀' (localBallFamily P σ.n a, c) then 1 else 0) =
        #B * ∑ c ∈ C, if valuationResidueClass q (σ.n q + lift Δ) a = x₀' (localBallFamily P σ.n a, c) then 1 else 0 :=
      fun a => by rw [Finset.sum_const, smul_eq_mul]
    simp only [hb]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ c ∈ C, g c ≤ #C * g c₀ := by
    calc ∑ c ∈ C, g c ≤ ∑ c ∈ C, g c₀ := Finset.sum_le_sum fun c hc => hmax c hc
      _ = #C * g c₀ := by rw [Finset.sum_const, smul_eq_mul]
  have hProbEq : μ.hProb2 (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.1 = x₀' (localBallFamily P σ.n ω.1, ω.2.2)) =
      (#B * ∑ c ∈ C, g c : ℕ) / (#σ.A' * #B * #C : ℝ) := by
    rw [hMuDef, SumProductState.extendedGroupLaw, DistributionIdentities.uniform_prob_eq_card_filter_div_card, Finset.card_product, Finset.card_product]
    convert congrArg (fun k : ℕ => (k : ℝ) / (#σ.A' * (#B * #C) : ℕ)) hCardEq using 2
    · ring_nf
    · push_cast; ring_nf
  have hACardPos : (0 : ℝ) < #σ.A' := by exact_mod_cast hANonempty.card_pos
  have hBCardPos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hCCardPos : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have h1 := hProbLower.trans (le_of_eq hProbEq)
  rw [le_div_iff₀ (by positivity)] at h1
  have hCardLe : ((#B * ∑ c ∈ C, g c : ℕ) : ℝ) ≤ #B * (#C * g c₀) := by
    have := Nat.mul_le_mul_left #B hsum
    exact_mod_cast this
  show predictionFraction ε κ₁ K₁ * #σ.A' ≤ (g c₀ : ℝ)
  have h2 : predictionFraction ε κ₁ K₁ * #σ.A' * (#B * #C) ≤ g c₀ * (#B * #C) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

end ArithmeticResults.SumProduct2.ResiduePrediction
