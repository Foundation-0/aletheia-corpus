module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Defs
import AbcConjecture.Foundations.WittJets.WittPolynomials.ArtinHasse.Additivity

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def truncArtinHassePairing (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure IsArtinHasseCoeff (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    truncArtinHassePairing c n (ξ + η) ν = truncArtinHassePairing c n ξ ν * truncArtinHassePairing c n η ν

theorem map_truncArtinHassePairing (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (truncArtinHassePairing c n ξ ν) = truncArtinHassePairing c n (WittVector.map f ξ) (f ν) := by
  simp [truncArtinHassePairing, WittVector.map_coeff]

theorem exists_isArtinHasseCoeff : ∃ c, IsArtinHasseCoeff p c := by
  obtain ⟨b, hb0, hb1, hb⟩ := ArtinHasse.exists_logDer_int p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [hb0, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [truncArtinHassePairing, ArtinHasse.artinHasseProd, hf] using ArtinHasse.artinHasseProd_add hb0 (hb n) f hν ξ η

end AbcFoundations.WittJets.WittPolynomials
