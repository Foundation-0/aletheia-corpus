module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RetractionStatements
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.TaylorSpanStatements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Core

theorem retraction_of_leaves (hE : InvClearEqn) (hD : InvClearDegree) (hR : RelationDegree) (hW : WittProductIso)
    (hC : CorrectionRelOf) (hT : CleanTaylorOf) (hP : RetractionPull) (h1 : RetractionOne)
    (hRD : RetractionDegreeOf) (hRT : RetractionRelationWeightOf) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), Retraction p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum hbar
  exact ⟨retraction p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => hRD hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum hbar b A hb hA hV⟩

theorem rationalSystemTools_of_parts
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), Retraction p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), TaylorRelationWeightBound p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), BarLeibniz p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), PullFacts p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), Clear p K n) : RationalSystemLocalFacts :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

theorem algMain_at (hRE : RelationEval) (hSD : TaylorSpanDegree) (hSL : TaylorSpanLocal)
    (hSC : TaylorSpanCancel) (hEP : EliminationPad) (hCa : AbcNumberFields.SharpDiscriminant.Master.Cancel) (hT : RationalSystemLocalFacts)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : ElimAt (s * (n - 1)) ((a + stepOrder s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : Jet K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (hbar : denBar p K n (β := β) den ≠ 0)
    (hIn : Input p K n den num e u k P) :
    ∃ 𝒳, Output p K n den num e u a ((2 * k + n * k + 1) * stepOrder s n) κ (localExp n k (stepOrder s n) a + cancelExp n k (stepOrder s n) a)
      (localDeg n k (stepOrder s n) a + cancelDeg n k (stepOrder s n) a + spanDeg n k (stepOrder s n) a + k * (localExp n k (stepOrder s n) a + cancelExp n k (stepOrder s n) a) + κ) P 𝒳 := by
  have hθ : 0 < stepOrder s n := Nat.succ_pos _
  obtain ⟨T, hTp, hT1, hTd, hTt⟩ := (hT p K n).1 α β den num k (stepOrder s n) hn hθ hden hnum hbar
  have hspec : RetractionSpec p K n den num T k (stepOrder s n) := ⟨hTp, hT1, hTd, hTt⟩
  obtain ⟨hdeg, htau⟩ := hSD p K n α β den num T k (stepOrder s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, hQ0, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨taylorSpan p K n T (stepOrder s n) a P, ⟨hdeg _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => htau τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, hVR⟩ := hIn.loc f
    exact hSL n k (stepOrder s n) a p K α β den num T P R (u f) hRE hT hCa hn hθ hden hnum hbar hspec hIn.deg hR hVR _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact hEP s n k (stepOrder s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 hQ0 hQ hγ
      le_rfl fun I hI => hSC n k (stepOrder s n) a p K α β den num σ e T P Q γ A j hRE hT hCa hn hθ he hden hnum hbar hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI

theorem algMainOf_of_leaves (hRE : RelationEval) (hSD : TaylorSpanDegree) (hSL : TaylorSpanLocal)
    (hSC : TaylorSpanCancel) (hEP : EliminationPad) (hCa : AbcNumberFields.SharpDiscriminant.Master.Cancel) : AlgMainOf := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * stepOrder s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_elim (s * (n - 1)) ((a + stepOrder s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum hbar hIn =>
    algMain_at hRE hSD hSL hSC hEP hCa hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum hbar hIn⟩

end AbcNumberFields.SharpDiscriminant.RationalSystems
