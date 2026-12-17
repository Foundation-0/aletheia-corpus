/- Reading edition
Proves list reindexing lemmas for finite types, invariance of conjugate box sums under
such reindexing, defines bucketed profile sums, and derives a quantitative bucket
correlation bound from the prime correlation statement.
-/

module

public import P.Zeta.D.DepthProfileConstructionStatements

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open scoped NNReal

namespace BucketCorrelation

theorem exists_equiv_map_of_nodup_lists {α β : Type} (l : List α) (l' : List β) (hl : l.Nodup) (hl' : l'.Nodup)
    (hm : ∀ a, a ∈ l) (hm' : ∀ b, b ∈ l') (hlen : l.length = l'.length) :
    ∃ f : α ≃ β, l' = l.map f := by
  classical
  let e₁ := List.Nodup.getEquivOfForallMemList l hl hm
  let e₂ := List.Nodup.getEquivOfForallMemList l' hl' hm'
  refine ⟨e₁.symm.trans ((finCongr hlen).trans e₂), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
  have hi : i < l.length := hlen ▸ h₁
  have k : e₁.symm l[i] = ⟨i, hi⟩ := by
    rw [Equiv.symm_apply_eq]
    simp [e₁]
  simp [k, e₂]

theorem exists_fin_equiv_univ_toList (ν : Type) [Fintype ν] :
    ∃ f : Fin (Fintype.card ν) ≃ ν,
      (Finset.univ : Finset ν).toList = (Finset.univ : Finset (Fin (Fintype.card ν))).toList.map f :=
  exists_equiv_map_of_nodup_lists _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ => Finset.mem_toList.2 (Finset.mem_univ _)) (fun _ => Finset.mem_toList.2 (Finset.mem_univ _))
    (by simp [Finset.length_toList])

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combinedConjugateBoxSum_reindex (w : Setup2 L) {σ τ : Type} [Fintype σ] [Fintype τ] (f : τ ≃ σ)
    (hf : (Finset.univ : Finset σ).toList = (Finset.univ : Finset τ).toList.map f) {sc : InfiniteDepthScaling}
    {q : ℕ} [NeZero q] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeightsFamily sc ((fun _ => q) α) (a α)) (X : ∀ α : σ, SampleDomain → ResidueVector w.D ((fun _ => q) α)) :
    w.combinedConjugateBoxSum J X = w.combinedConjugateBoxSum (fun β => J (f β)) (fun β => X (f β)) := by
  unfold Setup2.combinedConjugateBoxSum coneSum
  rw [hf, List.map_map]
  rfl

end BucketCorrelation

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
noncomputable def bucketProfileSum {ν β : Type} [Fintype ν] (η : ℝ) (matrixBlock : ν → β) (start : ν → ℕ)
    (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : β) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ n ∈ Finset.univ.filter (fun n => matrixBlock n = b), shiftedStepFunction η (fun j => (ψ n τ j : ℝ)) (start n) u

open Classical in
theorem primeCorrelation_bucket_bound (hl : primeCorrelationStatement L) (w₀ : Setup2 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₀ ≤ 1 / 10) :
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : Setup2 L), w.toLocalExpansionData = w₀.toLocalExpansionData → ∀ (sc : InfiniteDepthScaling) (h : ℝ), FieldScaleHypotheses w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (ν β : Type) [Fintype ν] [DecidableEq ν] [Fintype β] [DecidableEq β] (matrixBlock : ν → β),
      (Fintype.card ν : ℝ) ≤ x ^ a → (Fintype.card β : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun n => matrixBlock n = b).card : ℝ) ≤ x) →
    ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ n n', n ≠ n' → matrixBlock n = matrixBlock n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β₀ < start n' * η ∨ (start n' : ℝ) * η + β₀ < start n * η) →
    ∀ D : ℝ, ∀ J : ∀ n : ν, w.VanishingWeightsFamily sc ((fun _ => q) n) fun τ' =>
        WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile K (start n) (ψ n τ'))) h η,
      conjugateBoxSumApprox w J (x ^ a) D (x ^ (-A)) →
      ∑ b, primeShiftCorrelation (frobeniusShare L) K₀ (Real.log x) (bucketProfileSum L η matrixBlock start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, dampedMass (Real.log x) (bucketProfileSum L η matrixBlock start ψ b) +
          ∑ b, (dampedMass (Real.log x) (bucketProfileSum L η matrixBlock start ψ b) *
              mass2 (Real.log x) (bucketProfileSum L η matrixBlock start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * dampedMass (Real.log x) (bucketProfileSum L η matrixBlock start ψ b)) +
          C * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
          Fintype.card β / Real.sqrt x := by
  obtain ⟨K₀, C, A, hBoundK⟩ := hl w₀ β₀ hβ₀ hβ₁
  refine ⟨K₀, C, A, fun a => ?_⟩
  obtain ⟨c, hc⟩ := hBoundK a
  refine ⟨c, fun B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc B
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ K hK w hw sc h hS q _ hq₁ hq₂ ν β _ _ _ _ matrixBlock hν hβ hBlockAux start num ψ hψ hnum hRangeAux
    hstart hdisj D J hIndexJ
  obtain ⟨f, hf⟩ := BucketCorrelation.exists_fin_equiv_univ_toList ν
  obtain ⟨eB⟩ : Nonempty (β ≃ Fin (Fintype.card β)) := ⟨Fintype.equivFin β⟩
  have hF : ∀ b : Fin (Fintype.card β),
      bucketWeight L η (fun α => eB (matrixBlock (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b =
        bucketProfileSum L η matrixBlock start ψ (eB.symm b) := by
    intro b
    funext τ u
    simp only [bucketWeight, bucketProfileSum, Finset.sum_filter]
    exact Fintype.sum_equiv f _ _ fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply]
  have hFunctionalAux : ∀ G : ((L ≃ₐ[ℚ] L) → ℝ → ℝ) → ℝ,
      ∑ b, G (bucketWeight L η (fun α => eB (matrixBlock (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b) =
        ∑ b, G (bucketProfileSum L η matrixBlock start ψ b) := fun G =>
    Fintype.sum_equiv eB.symm _ _ fun b => by rw [hF]
  have key := hx₀ x hx η hη₁ hη₂ K hK w hw sc h hS q hq₁ hq₂ (Fintype.card ν) (Fintype.card β)
    (fun α => eB (matrixBlock (f α))) hν hβ
    (fun b => by
      rw [Finset.card_equiv f (t := Finset.univ.filter fun n => matrixBlock n = eB.symm b)
        (fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply])]
      exact hBlockAux _)
    (fun α => start (f α)) (fun α => num (f α)) (fun α => ψ (f α))
    (fun α τ j => hψ _ τ j) (fun α => hnum _) (fun α τ j => hRangeAux _ τ j) (fun α => hstart _)
    (fun α α' hAlphaNe hb τ h₁ h₂ => hdisj _ _ (fun e => hAlphaNe (f.injective e)) (eB.injective hb) τ h₁ h₂)
    D (fun α => J (f α))
    (by
      intro X hX
      have hY : Uniform2 fun o (n : ν) => X (f.symm n) o :=
        Locality.nondegenerate_comp_equiv hX (Equiv.arrowCongr f (Equiv.refl _))
      have hX' : (fun α => (fun (n : ν) => X (f.symm n)) (f α)) = X := by
        funext α
        exact congrArg (X : Fin (Fintype.card ν) → SampleDomain → ResidueVector w.D q) (f.symm_apply_apply α)
      have e := BucketCorrelation.combinedConjugateBoxSum_reindex w f hf J fun n => X (f.symm n)
      rw [hX'] at e
      rw [← e, Fintype.card_fin]
      exact hIndexJ _ hY)
  rw [hFunctionalAux (fun F => primeShiftCorrelation (frobeniusShare L) K₀ (Real.log x) F), hFunctionalAux (fun F => dampedMass (Real.log x) F),
    hFunctionalAux (fun F => dampedMass (Real.log x) F * mass2 (Real.log x) F / Fintype.card (L ≃ₐ[ℚ] L) +
      Real.log x ^ 2 * dampedMass (Real.log x) F),
    Equiv.sum_comp f (fun n => (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)))] at key
  exact key

end ZetaTheory.ParameterEstimates
