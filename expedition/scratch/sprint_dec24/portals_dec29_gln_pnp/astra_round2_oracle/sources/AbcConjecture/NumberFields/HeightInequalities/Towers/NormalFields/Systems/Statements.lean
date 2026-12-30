module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Systems
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)

def CutOutLaws : Prop :=
  (∀ (γ ι : Type) (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b b' : ℕ), b ≤ b' →
    CutOut P b → CutOut P b') ∧
  (∀ (γ ι : Type) (P Q : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S), P S c u ↔ Q S c u) → CutOut P b → CutOut Q b) ∧
  ∀ (γ ι J : Type) [Fintype J] (P : J → ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ j, CutOut (P j) b) → CutOut (fun S _ _ c u => ∀ j, P j S c u) ((card J + 1) * b)

def RootRemainder : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (W f : Polynomial R), W.Monic →
  ((∀ (K : Type) [Field K] [Algebra R K] (ϑ : K), Polynomial.aeval ϑ W = 0 → Polynomial.aeval ϑ f = 0) ↔
    f ^ W.natDegree %ₘ W = 0)

def RootCutOut : Prop := ∀ (γ ι : Type) (s b : ℕ) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)), W.Monic → BoundedPoly b W → BoundedPoly b D →
  BoundedPoly b P → ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), (∀ i, Bounded ((b + 2) ^ 4) (Y i)) ∧
    ∀ (S : Type) [Field S] (c : γ → S) (u : ι → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        evalRoot (algebraMap S S' ∘ c) t ϑ W = 0 → evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 →
          evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0)

def RootCutOutOf : Prop := RootRemainder → RootCutOut

def TangentialNumerator : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsMonotoneDominating a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size ρ g → ∀ (b : Fin (card σ)) (i : Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ WitnessIdx γ σ s r n) ⊕ Fin s) ℤ), BoundedPoly (G g) D ∧
      BoundedPoly (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : WitnessIdx γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let cu := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular c' t ϑ → ∑ l, aeval (𝒮.coord c' t ϑ) (pderiv l (ρ i)) *
            (𝒮.coord c' t ϑ l * 𝒮.logSlope c' t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) 0) l) = 0) ↔
          (evalRoot c' t ϑ 𝒮.W = 0 → evalRoot cu t ϑ D ≠ 0 → evalRoot cu t ϑ P = 0))

def IntegralNumerator : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsMonotoneDominating a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size ρ g →
  ∀ (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ WitnessIdx γ σ s r n) ⊕ Fin s) ℤ), BoundedPoly (G g) D ∧
      BoundedPoly (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : WitnessIdx γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let cu := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular c' t ϑ → ∀ y, 𝒮.minor c' t ϑ I ≠ 0 →
            let v := 𝒮.logSlope c' t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) y)
            (∀ j, v (I j) = 0) → v l ^ n +
              ∑ k, aeval (fun I' => 𝒮.minor c' t ϑ I' / 𝒮.minor c' t ϑ I) (eqnOf u b I l k) * v l ^ (k : ℕ) = 0) ↔
          (evalRoot c' t ϑ 𝒮.W = 0 → evalRoot cu t ϑ D ≠ 0 → evalRoot cu t ϑ P = 0))

def ClauseCutOut : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsMonotoneDominating a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size ρ g →
    CutOut (fun S _ _ c (u : WitnessIdx γ σ s r n → S) => Clause 𝒮 ρ c n (dirOf u) (eqnOf u)) (G^[3] g)

def ClauseCutOutOf : Prop := CutOutLaws → RootCutOut → TangentialNumerator → IntegralNumerator → ClauseCutOut

def SpanningCutOut : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsMonotoneDominating a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size ρ g →
    CutOut (fun S _ _ c (u : WitnessIdx γ σ s r n → S) =>
      𝒮.Regular c (pointOf u) (rootOf u) ∧ 𝒮.Spanning c (pointOf u) (rootOf u) (dirOf u)) (G g)

def EqnEncoding : Prop := ∀ (γ σ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S] (s r n : ℕ),
  (∀ (u : WitnessIdx γ σ s r n → S) b I l k, (eqnOf u b I l k).totalDegree ≤ n ∧
    ∀ α, (eqnOf u b I l k).coeff α ∈ insert 0 (Set.range u)) ∧
  ∀ (z : Fin (card σ) → γ → S) (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n →
    MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (ϑ₀ : S), (∀ b I l k, (q b I l k).totalDegree ≤ n) →
    ∃ u : WitnessIdx γ σ s r n → S, dirOf u = z ∧ eqnOf u = q ∧ pointOf u = t₀ ∧ rootOf u = ϑ₀

def WitnessSystemOf : Prop := CutOutLaws → EqnEncoding → SpanningCutOut → ClauseCutOut →
  ∀ a G G', Step a G G' → WitnessSystem a G'

def ValidNumerator : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsMonotoneDominating a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r g : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ),
  card σ + r ≤ a → 𝒮.Size ρ g → ∃ (J : Type) (_ : Fintype J) (D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)),
    (∀ j, BoundedPoly (G g) (D j) ∧ BoundedPoly (G g) (P j)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular c t ϑ → (∀ i, aeval (𝒮.coord c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.coord c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, evalRoot c t ϑ 𝒮.W = 0 → evalRoot (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          evalRoot (Sum.elim c Empty.elim) t ϑ (P j) = 0)

def ValidSystemOf : Prop := RootCutOut → ValidNumerator → ∀ a G G', Step a G G' → ValidSystem a G'

end AbcNumberFields.Extra.Towers.Normal.Systems
