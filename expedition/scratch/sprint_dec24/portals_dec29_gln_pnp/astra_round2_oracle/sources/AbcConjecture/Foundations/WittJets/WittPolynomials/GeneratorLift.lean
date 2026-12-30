module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.CharacterFactorization
public import AbcConjecture.Foundations.WittJets.WittPolynomials.MonomialCount
import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Transfer

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem exists_lift {c : ℕ → ℕ} (hc : IsArtinHasseCoeff p c) {K : Type} [Field K] [CharP K p] [Infinite K] {E : Type} [Ring E]
    [Algebra K E] (D : ℕ) {t : Mon (blockOrder dep) →₀ E} (ht : IsRep p K t)
    (hcut : ∀ I (β : Var dep), p ^ (D + β.1.2 + 1) ≤ tw p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (ePt p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hval⟩ := ht.exists_comm
  obtain ⟨n, M, h, hM, hval'⟩ := BlockLift.exists_blk hc ht hcut hf hT hcoeff hval
  obtain ⟨M', ν, g⟩ := h.exists_tower_of_block hc
  exact ⟨_, _, BlockLift.lift_of_tower hc h g hM hval'⟩

end AbcFoundations.WittJets.WittPolynomials
