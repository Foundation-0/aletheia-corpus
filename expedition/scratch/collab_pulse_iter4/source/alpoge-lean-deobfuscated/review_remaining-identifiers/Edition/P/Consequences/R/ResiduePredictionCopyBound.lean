/- Reading edition
Combines successful prediction of a rounded valuation and residue class with a threshold
condition to bound the probability of relatively close conditional copies from below.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.V.ValuationSubgroupsAndResidues
public import P.Consequences.C.CoupledAgreementFromPrediction
public import P.Consequences.R.RoundedValuationResidueEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ResiduePredictionCopyBound
open Finset NumberField IsDedekindDomain ValuationSubgroups RoundedValuationResidues
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem uniform_is_probability2 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (FiniteDistribution.uniform2 s).IsProbability := by
  refine ⟨fun _ => by simp [FiniteDistribution.uniform2], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [FiniteDistribution.uniform2, this]

theorem triple_law_is_probability2 {B C : Finset K} {σ : SumProductState K} (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (σ.extendedGroupLaw B C).IsProbability :=
  uniform_is_probability2 (hA.product (hB.product hC))

theorem prob_mono_on_support2 {Ω : Type} (μ : FiniteDistribution Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.hProb2 E ≤ μ.hProb2 F := by
  unfold FiniteDistribution.hProb2
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω
  intro ω hω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem conditional_copy_weight_nonneg {Ω γ : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (μ.copyFiltration W).w p := by
  unfold FiniteDistribution.copyFiltration
  exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (sum_nonneg fun ω _ => hμ.1 ω)

theorem threshold_value_eq_of_copy_key_eq {C : Finset K} (σ : SumProductState K) {ω ω' : K × K × K} (h : σ.hIncl ω = σ.hIncl ω') :
    σ.hRep4 C ω.1 ω.2.2 = σ.hRep4 C ω'.1 ω'.2.2 := by
  simp only [SumProductState.hIncl, Prod.mk.injEq, Quotient.eq] at h
  obtain ⟨hz, hl, hm⟩ := h
  unfold SumProductState.hRep4
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans (σ.lam.iseqv.symm hl) h2, σ.mu.iseqv.trans (σ.mu.iseqv.symm hm) h3⟩
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans hl h2, σ.mu.iseqv.trans hm h3⟩


theorem prediction_sq_le_close_copy_prob {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : SumProductState K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hcNotZero : (0 : K) ∉ C) (hWitness : σ.IsStandard P A C) (q : HeightOneSpectrum (𝓞 K))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ) (R₀ : ℕ) (τ : Quotient σ.F → ℤ × Set K) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (h : κ' ≤ (σ.extendedGroupLaw B C).hProb2 fun ω =>
      (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (lift Δ + roundedValuationLevel q m Δ ω.2.2) ω.2.2) = τ (Quotient.mk σ.F (ω.1, ω.2.2)) ∧
        R₀ ≤ σ.hRep4 C ω.1 ω.2.2) :
    κ' ^ 2 ≤ σ.nearPairMass B C q Δ R₀ := by
  set μ := σ.extendedGroupLaw B C with hMuDef
  have hμ : μ.IsProbability := triple_law_is_probability2 hWitness.2.1 hB hC
  set T : K × K × K → ℤ × Set K := fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (lift Δ + roundedValuationLevel q m Δ ω.2.2) ω.2.2)
  let rep : K × Quotient σ.lam × Quotient σ.mu → K × K × K := fun w =>
    if hw : ∃ ω ∈ μ.supp, σ.hIncl ω = w then hw.choose else (0, 0, 0)
  have hrep : ∀ ω ∈ μ.supp, rep (σ.hIncl ω) ∈ μ.supp ∧ σ.hIncl (rep (σ.hIncl ω)) = σ.hIncl ω := by
    intro ω hω
    have hw : ∃ ω' ∈ μ.supp, σ.hIncl ω' = σ.hIncl ω := ⟨ω, hω, rfl⟩
    simp only [rep, hw, ↓reduceDIte]
    exact hw.choose_spec
  let τ' : K × Quotient σ.lam × Quotient σ.mu → ℤ × Set K := fun w =>
    τ (Quotient.mk σ.F ((rep w).1, (rep w).2.2))
  let G : K × Quotient σ.lam × Quotient σ.mu → Prop := fun w => R₀ ≤ σ.hRep4 C (rep w).1 (rep w).2.2
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
    intro ω hω
    simpa [hMuDef, SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, mem_product] using hω
  have hF : ∀ ω ∈ μ.supp, Quotient.mk σ.F ((rep (σ.hIncl ω)).1, (rep (σ.hIncl ω)).2.2) = Quotient.mk σ.F (ω.1, ω.2.2) := by
    intro ω hω
    obtain ⟨hr, hw⟩ := hrep ω hω
    have h1 := hsupp _ hr
    have h2 := hsupp ω hω
    simp only [SumProductState.hIncl, Prod.mk.injEq, Quotient.eq] at hw
    exact Quotient.sound (hWitness.2.2.2.1 _ h1.1 _ h2.1 _ h1.2.2 _ h2.2.2 hw.1 hw.2.2)
  have hG : ∀ ω ∈ μ.supp, G (σ.hIncl ω) ↔ R₀ ≤ σ.hRep4 C ω.1 ω.2.2 := by
    intro ω hω
    simp only [G]
    rw [threshold_value_eq_of_copy_key_eq σ (hrep ω hω).2]
  have h' : κ' ≤ μ.hProb2 fun ω => T ω = τ' (σ.hIncl ω) ∧ G (σ.hIncl ω) := by
    refine h.trans (prob_mono_on_support2 μ hμ.1 fun ω hω hE => ?_)
    refine ⟨?_, (hG ω hω).2 hE.2⟩
    simp only [τ', T]
    rw [hF ω hω]
    exact hE.1
  have hsq := CouplingAgreement.sq_prediction_le_coupled_agreement μ σ.hIncl T τ' G hμ hκ' h'
  refine hsq.trans (prob_mono_on_support2 _ (conditional_copy_weight_nonneg μ hμ σ.hIncl) fun x hx hE => ?_)
  have hx' : x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp := by
    simp only [FiniteDistribution.copyFiltration, mem_filter, mem_product] at hx
    exact hx.1
  refine ⟨(hG x.1 hx'.1).1 hE.2, ?_⟩
  have hc0 : x.1.2.2 ≠ 0 := fun h0 => hcNotZero (h0 ▸ (hsupp _ hx'.1).2.2)
  obtain ⟨hl, hs⟩ := Prod.mk.injEq _ _ _ _ ▸ hE.1
  have hmem : x.2.2.2 ∈ valuationResidueClass q (lift Δ + roundedValuationLevel q m Δ x.1.2.2) x.1.2.2 := by
    rw [hs]
    simp [valuationResidueClass]
  exact eq_or_relative_valuation_large q m hΔ hc0 hmem

end ArithmeticResults.SumProduct2.ResiduePredictionCopyBound
