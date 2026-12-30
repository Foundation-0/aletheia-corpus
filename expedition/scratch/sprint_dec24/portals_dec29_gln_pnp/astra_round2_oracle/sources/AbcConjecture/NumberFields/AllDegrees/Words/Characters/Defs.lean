import AbcConjecture.Foundations.WittJets.WittPolynomials.DistributionLift

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

variable (p) in
def frobIter {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ

variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
def character (y : Pt p ι K) : O K dep :=
  ∏ β : Var dep, truncArtinHassePairing c (dep β.1.1)
    (WittVector.map (C : K →+* O K dep) (frobIter p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)

variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
def corrAt (D : ℕ) (n : Var dep → ℕ → A) (β : Var dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, truncArtinHassePairing c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-frobIter p i ξ)) (n β i)

end AbcNumberFields.DegreeFree.Words.Chars
