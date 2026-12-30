import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Defs

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.WittDistributions
  AbcFoundations.WittJets.WittPolynomials.BlockLift MvPolynomial

def EvFac : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : Pt p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (fac p dep c l i x) = truncArtinHassePairing c (dep l) (frobIter p i (z l)) x

def CharacterAtInt : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), character dep c K (auxiliaryPoint p K z) = ePt p dep c K z

def CharacterConst : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : Pt p ι K), c 0 = 1 → constantCoeff (character dep c K y) = 1

def GenCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : Pt p ι K,
      gen dep K ν (character dep c K y) =
        ev A dep (Pt.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, fac p dep c l i (ν l i))

def LevelAtPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), IsArtinHasseCoeff p c → ∀ N : ℝ, N ≤ p →
    ∃ π : O K dep →ₗ[K] TruncatedDistribution p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : Mon dep | S (btw p a)}).map π =
        ann p dep K N (restrictSupport K {a : Mon dep | ¬ S (tw p a)})) ∧
      ∀ (y : Pt p ι K) (B M : Submodule K (O K dep)), B.map π = ann p dep K N M →
        (B.map (LinearMap.mulLeft K (character dep c K y))).map π =
          ann p dep K N (M.comap (tr dep K y).toLinearMap)

def ValAtBlocks : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : Mon (blockOrder dep) →₀ E) (ht : IsRep p K t) (f : A →ₐ[K] E) (T : O A (blockOrder dep)),
    IsArtinHasseCoeff p c → (∀ I (β : Var dep), p ^ (D + β.1.2 + 1) ≤ tw p I β → t I = 0) → Function.Injective f →
    IsWittGroupCharacter p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : Pt p (Var dep) K, f (ev A (blockOrder dep) (Pt.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : Var dep → ℕ → A) (M : ℕ), Blk p (fam ht f) D n ∧ (∀ β : Var dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ x : Pt p (Var dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, truncArtinHassePairing c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobIter p i (x β))) (n β i))

def CorrectionWeightAt : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : Fam K A (Var dep → ℕ)) (D : ℕ)
  (n : Var dep → ℕ → A), Blk p F D n → IsArtinHasseCoeff p c → ∀ (β : Var dep) (ξ : WittVector p K),
    corrAt c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0

def ProdMulCorrectionAt : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : Fam K A (Var dep → ℕ)) (D : ℕ)
  (n : Var dep → ℕ → A), Blk p F D n → IsArtinHasseCoeff p c → ∀ (β : Var dep) (ξ : WittVector p K) (M : ℕ),
    D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, truncArtinHassePairing c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobIter p i ξ)) (n β i)) *
        corrAt c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1),
        truncArtinHassePairing c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobIter p (D + k) ξ)) (n β (D + k))

def EvChrAt : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : Fam K A (Var dep → ℕ)) (D : ℕ) (n : Var dep → ℕ → A), Blk p F D n → IsArtinHasseCoeff p c →
    ∀ (y : Pt p ι K) (x : Pt p (Var dep) K),
      (∀ β : Var dep, frobIter p (D + β.1.2) (x β) = frobIter p (dep β.1.1 - 1) (y β.1.1)) →
      ev A dep (Pt.map (algebraMap K A) y) (chr p c D n) =
        ∏ β : Var dep, ∏ k ∈ Finset.range (β.1.2 + 1),
          truncArtinHassePairing c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobIter p (D + k) (x β))) (n β (D + k))

def PointAt : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : Fam K A (Var dep → ℕ)) (D : ℕ) (n : Var dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A),
    TowerGenerators p c F D n M ν → Blk p F D n → IsArtinHasseCoeff p c → ∀ y : Pt p ι K,
      ∏ β : Var dep, truncArtinHassePairing c (dep β.1.1) (WittVector.map (algebraMap K A) (frobIter p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (Pt.map (algebraMap K A) y) (chr p c D n) ∈
        F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

def LiftAtPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), IsArtinHasseCoeff p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : Mon (blockOrder dep) →₀ E), IsRep p K t →
    (∀ I (β : Var dep), p ^ (D + β.1.2 + 1) ≤ tw p I β → t I = 0) →
    ∃ (ϱ : O K dep →ₐ[K] E) (ν : Var dep → E), Lift p K D t (ePt p dep c K) ϱ ν ∧
      ∀ (x : Pt p (Var dep) K) (y : Pt p ι K),
        (∀ β : Var dep, frobIter p (D + β.1.2) (x β) = frobIter p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ piece p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (character dep c K y) - val t x * J ∈ piece p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

end AbcNumberFields.DegreeFree.Words.Chars
