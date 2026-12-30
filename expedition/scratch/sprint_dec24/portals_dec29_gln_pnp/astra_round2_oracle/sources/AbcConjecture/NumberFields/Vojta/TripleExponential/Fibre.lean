module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
public import AbcConjecture.NumberFields.Vojta.EffectiveSharp.RationalAdjunction
public import AbcConjecture.NumberFields.Vojta.Effective.LangVojta.Statement
public import AbcConjecture.NumberFields.Vojta.PolynomialModel.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Taylor AbcNumberFields.V.FrameModel
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def KernelMinor : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ) (A : μ → ι → MvPolynomial π ℤ),
  card ι ≤ g → (∀ m l, Bounded g (A m l)) → (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) →
    ∃ y : ι → MvPolynomial π ℤ, (∀ l, Bounded (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧
      ∀ m, ∑ l, aeval p (A m l) * aeval p (y l) = 0

def EtaleParameters : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K] [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) (x : ι → K),
  card ι ≤ 2 * a → (∀ i, Bounded g (ρ i)) → Bounded g h → EtaleAt T (fun i => subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, Bounded (G g) P ∧ subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) (subst p P) = 0

def FactorHeight : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (P W : MvPolynomial ι F) (h : ℝ),
  card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g → (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) →
    ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def Enlarges {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F) (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def Generator : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a → card γ ≤ g →
  (∀ i, Bounded g (ρ i)) → EtaleAt (Finset.univ.map e) (fun i => subst c (ρ i)) x → AlgebraicIndependent F (x ∘ e) →
    ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ') (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      Enlarges c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ Bounded (G g) θ ∧ BoundedPoly (G g) W ∧ BoundedPoly (G g) B ∧
      (∀ l, BoundedPoly (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := evalAt c'' x θ
      evalRoot c'' (x ∘ e) ϑ W = 0 ∧ IsMinimal c'' (x ∘ e) ϑ W ∧ evalRoot c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, evalRoot c'' (x ∘ e) ϑ B * x l = evalRoot c'' (x ∘ e) ϑ (A l)

def InverseInRoot : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → BoundedPoly g W → BoundedPoly g b → evalRoot c t ϑ W = 0 →
  IsMinimal c t ϑ W → evalRoot c t ϑ b ≠ 0 → ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    Bounded (G g) q ∧ BoundedPoly (G g) b' ∧ evalAt c t q ≠ 0 ∧ evalAt c t q = evalRoot c t ϑ b' * evalRoot c t ϑ b

def ModelAtPoint : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, Bounded g (ρ i)) →
  EtaleAt (Finset.univ.map e) (fun i => subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, Bounded g (num f) ∧ Bounded g (den f) ∧ evalAt c x (num f) ≠ 0 ∧ evalAt c x (den f) ≠ 0) →
    HasRelation (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : Model γ' s Φ Unit) (c' : γ' → F) (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), Enlarges c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      Valid (G g) 𝓜 (relations c') ∧ IsPoint 𝓜 c' (x ∘ e) ϑ v ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), Satisfies (relations c') c'' →
        IsPoint 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (evalAt (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * evalAt (c'' ∘ j) (v' ∘ co) (den f) = evalAt (c'' ∘ j) (v' ∘ co) (num f)) ∧
          ∀ h, Bounded g h → evalAt c x h = 0 → evalAt (c'' ∘ j) (v' ∘ co) h = 0

def EtaleParametersOf : Prop := ∀ a G G', Step a G G' → KernelMinor G → EtaleParameters a G'
def FactorHeightOf : Prop := ∀ a G G', Step a G G' → Lang.RootHeight G → QuotHeight G → FactorHeight a G'
def GeneratorOf : Prop := ∀ a G G', Step a G G' → QuotHeight G → EtaleParameters a G → FactorHeight a G → Generator a G'
def ModelAtPointOf : Prop := RelativeLift → FreeCoordinates → CoverSpecialises → ∀ a G G', Step a G G' → QuotHeight G →
  EtaleParameters a G → Generator a G → InverseInRoot G → ModelAtPoint a G'

end AbcNumberFields.V.Four
