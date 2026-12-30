module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.TorusAuxiliaryPolynomial

@[expose] public section

namespace AbcNumberFields.V.Four
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Forms
open Fintype (card)

theorem torusAuxiliaryOfParts_holds : TorusAuxiliaryOfParts := by
  intro hU htw hne hvan hforms hch hcount hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (graphSystem e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold graphSystem
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, hηd, hηi⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (graphSystem e ρ) hf
  obtain ⟨q, hq0, hc, ht, hw, hchq, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 hcount η hηd hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (wD p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨normedLift p K e (2 ^ l) (l + 10 * g + 10) q, hne p K _ _ e _ _ q ht' hq0,
    htw p K _ _ e _ _ q hc ht', hvan p K σ ν ρ l y _ _ e η hηi q ht' hw hk, ?_⟩
  exact hforms p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw hchq

end AbcNumberFields.V.Four
