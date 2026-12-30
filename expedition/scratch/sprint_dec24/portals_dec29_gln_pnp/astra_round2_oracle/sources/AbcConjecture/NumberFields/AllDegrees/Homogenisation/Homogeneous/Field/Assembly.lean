import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree homogenisationEta kap kH scH homogenisingTowerWeight tau' gam' pl' iQ)

private theorem weight_nonneg {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hJ : 0 < J)
    (h : lh x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ lh x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hJ
  linarith

theorem hPre_of (hH : HouseLaws) (hW : WeightLaws) (hP : PrePlaces) : HomogenisedHypotheses := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M hJ hz hu hM hMJ
  have hτ0 : ∀ l, 0 ≤ τ l := fun l => weight_nonneg hJ (hz l).1
  exact ⟨hτ0, (hW ι n s k τ u hn hnk fun l => ⟨hτ0 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M hJ hz hu hM hMJ⟩

theorem hVal_of (hN : ValNumbers) (hH : HouseLaws) (hO : OriginalTowerValuesSmall) (hVE : QuotientTowerValuesSmall) (hSC : RemainderTowerValuesSmall) : HomogenisedPointBounds := by
  intro hT F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c hJ hz hbal hq hq2 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨hJ0, -, hkey, heta, hQq, hQr⟩ := hN hT F k Q' q J hk hJ hq hq2
  have hz' : ∀ l, lh (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, weight_nonneg hJ0 (hz l).1, (hz l).2⟩
  have hO' := hO F ι n s k hn hnk Q' J z u τ q c hJ0 hq heta hz'
  have hVE' := hVE hH F ι n s k hn hnk Q' J z u τ q c hJ0 hq heta hQq hz' (fun j => (hbal j j.2).1)
  have hSC' := hSC hH F ι n s k hn hnk Q' J z u τ q c hJ0 hq heta hQq hQr hz' (fun j => hbal j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hkey⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hO'.1 l
  · exact hO'.2
  · fin_cases a
    · exact hVE' j 0 (Or.inl rfl)
    · exact hVE' j 1 (Or.inr rfl)
    · exact hSC' j 2 (Or.inl rfl)
    · exact hSC' j 3 (Or.inr rfl)

theorem hRel_of (hS : RelSlow) (hV : RelVanish) : HomogenisedRelationsVanish₂ := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ Qc Q' J z ρ u τ q c hJ hQ hτ hρ hq
  obtain ⟨hvan, hpl⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk Qc Q' J ρ u τ hJ hQ hτ (fun i => (hρ i).1) i, hvan i⟩, hpl⟩

theorem mapRel_of (hM : MapHom) (hW : MapWeight) : MapRel := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (kap n k τ) (relWeight n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [relH]

end AbcNumberFields.DegreeFree.Homog
