/- Reading edition
Combines conditional entropy bounds for individual residues and product residues to bound
their joint conditional entropy across two coupled copies.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.V.ValuationSubgroupsAndResidues
public import P.Consequences.E.EntropyLawsAndCouplingMarginals
public import P.Consequences.R.RoundedValuationResidueEstimates
public import P.Consequences.R.ResiduePredictionCopyBound
public import P.Consequences.C.ConditionalTripleSwap
public import P.Consequences.C.ConditionalEntropyDetermination
public import P.Consequences.R.ResidueRefinementDisagreement

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.CoupledResidueEntropy
open Finset Real NumberField IsDedekindDomain RoundedValuationResidues
open scoped Classical

variable {Ω α β γ δ : Type}

private lemma cond_entropy_pair_le_add (hE : EntropyBasics) {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) (X : Ω → α) (Z : Ω → γ)
    (Y : Ω → β) : μ.condEntropy (fun ω => (X ω, Z ω)) Y ≤ μ.condEntropy X Y + μ.condEntropy Z Y := by
  have h1 := (hE μ X Y Z hμ).2.2.2.2.2
  have h2 := (hE μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 fun ω _ ω' _ h => congrArg Prod.fst h
  linarith

private lemma cond_entropy_le_of_determined_by_pair3 (hE : EntropyBasics) {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.IsDeterminedBy (fun ω => (W ω, Y ω)) X) : μ.condEntropy X W ≤ μ.condEntropy Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := ConditionalEntropyDetermination.cond_entropy_pair_swap μ X Y W
  linarith

private lemma cond_entropy_le_of_refinement2 (hE : EntropyBasics) {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : μ.IsDeterminedBy Z Y) : μ.condEntropy X Z ≤ μ.condEntropy X Y :=
  (hE μ X Y Z hμ).2.2.2.1 h

private lemma cond_self_coupling_is_probability (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (W : Ω → γ) : (μ.copyFiltration W).IsProbability := by
  refine ⟨ResiduePredictionCopyBound.conditional_copy_weight_nonneg μ hμ W, ?_⟩
  have h := DistributionIdentities.coupling_fst_prob μ W hμ fun _ => True
  simp only [FiniteDistribution.hProb2, filter_true] at h
  rw [h]
  exact hμ.2

variable {K : Type} [Field K] [NumberField K]

theorem coupled_residue_entropy_le (hE : EntropyBasics) {ε κ constC7 entropyBudget3 : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : SumProductState K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.IsStuck P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} {Δ : ℕ} (m : K → ℤ)
    (hy : (σ.extendedGroupLaw B C).condEntropy (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) ≤ constC7)
    (hξ : (σ.extendedGroupLaw B C).condEntropy
      (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ entropyBudget3) :
    ((σ.extendedGroupLaw B C).copyFiltration fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)).condEntropy
      (fun x => (roundedValuationLevel q m Δ x.1.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        valuationResidueClass q (σ.n q + lift Δ) x.1.2.1, valuationResidueClass q (σ.n q + lift Δ) x.2.2.1))
      (fun x => (Quotient.mk σ.F (x.1.1, x.1.2.2), localBallFamily P σ.n x.1.2.1)) ≤ 2 * constC7 + 2 * entropyBudget3 := by
  have hstFirst := hst.1
  set μ := σ.extendedGroupLaw B C with hMuDef
  have hμ : μ.IsProbability := ResiduePredictionCopyBound.triple_law_is_probability2 hstFirst.2.1 hB hC
  set ν := μ.copyFiltration fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1) with hNuDef
  have hν : ν.IsProbability := cond_self_coupling_is_probability μ hμ _
  have hsupp : ∀ x ∈ ν.supp, (x.1.1 ∈ σ.A' ∧ x.1.2.1 ∈ B ∧ x.1.2.2 ∈ C) ∧ (x.2.1 ∈ σ.A' ∧ x.2.2.1 ∈ B ∧ x.2.2.2 ∈ C) ∧
      x.1.1 + x.1.2.1 = x.2.1 + x.2.2.1 ∧ localBallFamily P σ.n x.1.1 = localBallFamily P σ.n x.2.1 := by
    intro x hx
    simp only [hNuDef, hMuDef, FiniteDistribution.copyFiltration, SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, mem_filter, mem_product, Prod.mk.injEq] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  set e : K → ℤ := roundedValuationLevel q m Δ
  set k : ℤ := σ.n q + lift Δ
  set pairProj : K × K × K → Quotient σ.F := fun ω => Quotient.mk σ.F (ω.1, ω.2.2)
  set V : (K × K × K) × (K × K × K) → Quotient σ.F × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun x => (pairProj x.1, localBallFamily P σ.n x.1.2.1)
  set X₁ : (K × K × K) × (K × K × K) → ℤ × Set K := fun x => (e x.1.2.2, valuationResidueClass q (k + e x.1.2.2) (x.1.1 * x.1.2.2))
  set X₂ : (K × K × K) × (K × K × K) → Set K := fun x => valuationResidueClass q (k + e x.1.2.2) (x.2.1 * x.1.2.2)
  set X₃ : (K × K × K) × (K × K × K) → Set K := fun x => valuationResidueClass q k x.1.2.1
  set X₄ : (K × K × K) × (K × K × K) → Set K := fun x => valuationResidueClass q k x.2.2.1
  have hCondEntropyLe : ν.condEntropy (fun x => (e x.1.2.2, valuationResidueClass q (k + e x.1.2.2) (x.1.1 * x.1.2.2), X₂ x, X₃ x, X₄ x)) V ≤
      ν.condEntropy (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V :=
    cond_entropy_le_of_determined_by_pair3 hE hν _ _ V fun x _ x' _ h => by
      simp only [Prod.mk.injEq, X₁] at h ⊢
      exact ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsplit : ν.condEntropy (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V ≤
      ν.condEntropy X₁ V + ν.condEntropy X₂ V + ν.condEntropy X₃ V + ν.condEntropy X₄ V := by
    have a1 := cond_entropy_pair_le_add hE hν X₁ (fun x => (X₂ x, X₃ x, X₄ x)) V
    have a2 := cond_entropy_pair_le_add hE hν X₂ (fun x => (X₃ x, X₄ x)) V
    have a3 := cond_entropy_pair_le_add hE hν X₃ X₄ V
    linarith
  have h₁ : ν.condEntropy X₁ V ≤ entropyBudget3 := by
    have s1 := cond_entropy_le_of_refinement2 hE hν X₁ (fun x => pairProj x.1) V fun x _ x' _ h => congrArg Prod.fst h
    have s2 : ν.condEntropy X₁ (fun x => pairProj x.1) = μ.condEntropy
        (fun ω => (e ω.2.2, valuationResidueClass q (k + e ω.2.2) (ω.1 * ω.2.2))) pairProj :=
      DistributionIdentities.cond_entropy_eq_of_same_joint_law ν μ _ _ _ _ fun E =>
        DistributionIdentities.coupling_fst_prob μ _ hμ fun ω => E ((e ω.2.2, valuationResidueClass q (k + e ω.2.2) (ω.1 * ω.2.2)), pairProj ω)
    linarith
  have h₂ : ν.condEntropy X₂ V ≤ entropyBudget3 := by
    have s0 := cond_entropy_le_of_determined_by_pair3 hE hν X₂
      (fun x => (e x.1.2.2, valuationResidueClass q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) V fun x _ x' _ h => by
        simp only [Prod.mk.injEq] at h
        exact h.2.2
    have hMeasurable : ν.IsDeterminedBy V (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) := by
      intro x hx x' hx' h
      simp only [V, pairProj, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := hsupp x hx
      obtain ⟨hFirst, h2', hTLe, hFour⟩ := hsupp x' hx'
      have e1 : Quotient.mk σ.F (x.2.1, x.1.2.2) = Quotient.mk σ.F (x.1.1, x.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (hstFirst.2.2.2.2 _ h1.1 _ h2.1 _ h1.2.2 h4))
      have e2 : Quotient.mk σ.F (x'.2.1, x'.1.2.2) = Quotient.mk σ.F (x'.1.1, x'.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (hstFirst.2.2.2.2 _ hFirst.1 _ h2'.1 _ hFirst.2.2 hFour))
      dsimp only
      rw [e1, e2]
      exact h.1
    have s1 := cond_entropy_le_of_refinement2 hE hν
      (fun x => (e x.1.2.2, valuationResidueClass q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) _ V hMeasurable
    have s2 : ν.condEntropy (fun x => (e x.1.2.2, valuationResidueClass q (k + e x.1.2.2) (x.2.1 * x.1.2.2)))
        (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) =
        μ.condEntropy (fun ω => (e ω.2.2, valuationResidueClass q (k + e ω.2.2) (ω.1 * ω.2.2))) pairProj := by
      refine DistributionIdentities.cond_entropy_eq_of_same_joint_law ν μ _ _ _ _ fun E => ?_
      have hx := ConditionalTripleSwap.copy_prob_swap_tagged σ.A' B C (fun p => (p.1 + p.2, localBallFamily P σ.n p.1))
        fun x => E ((e x.1.2.2, valuationResidueClass q (k + e x.1.2.2) (x.1.1 * x.1.2.2)), pairProj x.1)
      rw [← DistributionIdentities.coupling_fst_prob μ _ hμ fun ω => E ((e ω.2.2, valuationResidueClass q (k + e ω.2.2) (ω.1 * ω.2.2)), pairProj ω)]
      exact hx
    linarith
  have h₃ : ν.condEntropy X₃ V ≤ constC7 := by
    have s1 := cond_entropy_le_of_refinement2 hE hν X₃ (fun x => localBallFamily P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have s2 : ν.condEntropy X₃ (fun x => localBallFamily P σ.n x.1.2.1) =
        μ.condEntropy (fun ω => valuationResidueClass q k ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) :=
      DistributionIdentities.cond_entropy_eq_of_same_joint_law ν μ _ _ _ _ fun E =>
        DistributionIdentities.coupling_fst_prob μ _ hμ fun ω => E (valuationResidueClass q k ω.2.1, localBallFamily P σ.n ω.2.1)
    linarith
  have h₄ : ν.condEntropy X₄ V ≤ constC7 := by
    have s1 := cond_entropy_le_of_refinement2 hE hν X₄ (fun x => localBallFamily P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have hb : ∀ x ∈ ν.supp, localBallFamily P σ.n x.1.2.1 = localBallFamily P σ.n x.2.2.1 := by
      intro x hx
      obtain ⟨-, -, h3, h4⟩ := hsupp x hx
      have hEqA : x.1.2.1 = (x.1.1 + x.1.2.1) - x.1.1 := by ring
      have eb' : x.2.2.1 = (x.1.1 + x.1.2.1) - x.2.1 := by rw [h3]; ring
      rw [hEqA, eb']
      exact ResidueRefinementDisagreement.residue_sub_left_congr P σ.n _ h4
    have s2 : ν.condEntropy X₄ (fun x => localBallFamily P σ.n x.1.2.1) = ν.condEntropy X₄ (fun x => localBallFamily P σ.n x.2.2.1) :=
      ConditionalEntropyDetermination.cond_entropy_eq_of_mutual_condition hE hν _ _ _
        (fun x hx x' hx' h => by rw [← hb x hx, ← hb x' hx']; exact h)
        (fun x hx x' hx' h => by rw [hb x hx, hb x' hx']; exact h)
    have hCondEntropyEq : ν.condEntropy X₄ (fun x => localBallFamily P σ.n x.2.2.1) =
        μ.condEntropy (fun ω => valuationResidueClass q k ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) :=
      DistributionIdentities.cond_entropy_eq_of_same_joint_law ν μ _ _ _ _ fun E =>
        DistributionIdentities.coupling_snd_prob μ _ hμ fun ω => E (valuationResidueClass q k ω.2.1, localBallFamily P σ.n ω.2.1)
    linarith
  have := hCondEntropyLe.trans hsplit
  linarith

end ArithmeticResults.SumProduct2.CoupledResidueEntropy
