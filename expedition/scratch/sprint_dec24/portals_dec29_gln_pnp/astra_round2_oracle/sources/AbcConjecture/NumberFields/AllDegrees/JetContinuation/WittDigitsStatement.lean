import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb)

def WittDigits : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : Witt p), ∃ t : ℕ → Kb p,
  (p : Witt p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : Witt p) ^ c * WittVector.teichmuller p (t c)

end AbcNumberFields.DegreeFree.Continued
