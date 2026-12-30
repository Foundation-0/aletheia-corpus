module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate AbcNumberFields.V.Taylor
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.SharpDiscriminant.Rat (Jet)
open AbcFoundations.JetTheory (Kb)
open Fintype (card)

structure Classes (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))

def monoVal {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ) (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)

namespace Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : Classes Φ η ψ ζ)

def gain {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := monoVal v u (𝒞.β f)

def entry {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S := (𝒞.z f i).elim 0 (monoVal v u)

def Size [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g

def gainTop {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.gain v u f.1 ^ b * v f.2 ^ D

def entryTop {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.entry v u f.1) fun o => o.elim 1 v * v (inv f.2)
end Classes

section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : Model γ s Φ Unit) (𝒞 : Classes Φ η ψ ζ) (p : ℕ) [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (Kb p))

def WittPoint {S : Type} [CommRing S] [Algebra (Kb p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S) (v : Pt p Φ S) :
    Prop := IsPoint 𝓜 (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T Θ v

def GenericSections (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (Kb p) Ω] T Θ (v : Pt p Φ Ω),
  WittPoint 𝓜 p c T Θ v → Function.Injective (ev (Kb p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ weightedDegreeLE p (fun _ : Φ => n) (Kb p) 1 k, ev (Kb p) _ v Q ≠ 0 ∧ ∀ f, ∃ R ∈ weightedDegreeLE p (fun _ : ζ => n) (Kb p) 1 k,
      ∀ (Ω' : Type) [Field Ω'] [Algebra (Kb p) Ω'] [Algebra Ω Ω'] [IsScalarTower (Kb p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (Kb p) _ v Q) =
          formValue (𝒞.gain (Pt.map (algebraMap Ω Ω') v) u f) R (𝒞.entry (Pt.map (algebraMap Ω Ω') v) u f)

def IsSection (b D k : ℕ) (P : Jet (Kb p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ weightedDegreeLE p (fun _ : ζ ⊕ Option Φ => n) (Kb p) 1 k, ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] T Θ
    (v : Pt p Φ S) (u : η → (WittVector p S)ˣ), WittPoint 𝓜 p c T Θ v →
      ev (Kb p) _ v P = formValue (𝒞.gainTop b D v u f) R (𝒞.entryTop 𝓜.inv v u f)

def GenericallyNonzero (P : Jet (Kb p) n Φ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (Kb p) Ω] T Θ (v : Pt p Φ Ω),
  WittPoint 𝓜 p c T Θ v → Function.Injective (ev (Kb p) (fun _ : Fin s => n) T) → ev (Kb p) _ v P ≠ 0

def FamilyAt (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Jet (Kb p) n (Fin s)) (P : Fin m → Jet (Kb p) n Φ) (h : MvPolynomial (Fin s) (Kb p)),
    h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ weightedDegreeLE p _ _ 1 e ∧ IsSection 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S), WittPoint 𝓜 p c T Θ v →
      ev (Kb p) _ T (bar p (fun _ : Fin s => n) _ h) = ∑ i, ev (Kb p) _ T (A i) * ev (Kb p) _ v (P i)
end AtPrime

def Valid (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : Model γ s Φ Unit) (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := ModelHolds 𝓜 I ∧ ModelComplete 𝓜 I ∧ ModelBounded g 𝓜

variable (a : ℕ) (G : ℕ → ℕ)

def JetCoordinates : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : Model γ s Φ Unit) I (n g : ℕ),
  Valid g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Kb p)), Satisfies I c →
    ∀ P ∈ weightedDegreeLE p (fun _ : Φ => n) (Kb p) 1 g, ∃ A : Fin 𝓜.W.natDegree → Jet (Kb p) n (Fin s),
      (∀ j, A j ∈ weightedDegreeLE p _ _ 1 (G g)) ∧ ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S),
        WittPoint 𝓜 p c T Θ v →
        (evalAt (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (Kb p) _ v P = ∑ j, ev (Kb p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)

def GenericVanishing : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : Model γ s Φ Unit) I, ModelHolds 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (Kb p)) (P : Jet (Kb p) n (Φ ⊕ η ⊕ η)), Satisfies I c → 0 < n →
    (∀ (Ω : Type) [Field Ω] [Algebra (Kb p) Ω] T Θ (v : Pt p Φ Ω) (u : η → (WittVector p Ω)ˣ), WittPoint 𝓜 p c T Θ v →
      Function.Injective (ev (Kb p) (fun _ : Fin s => n) T) →
      ev (Kb p) _ (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S) (u : η → (WittVector p S)ˣ), WittPoint 𝓜 p c T Θ v →
      ev (Kb p) _ (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0

def Components : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : Model γ s Φ Unit) I (n g : ℕ),
  Valid g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Kb p)), Satisfies I c →
    ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i)) (_ : ∀ i, Algebra (Kb p) (Ω i)) (T : ∀ i, Pt p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, Pt p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (Kb p)),
      (∀ i, WittPoint 𝓜 p c (T i) (Θ i) (v i) ∧ Function.Injective (ev (Kb p) (fun _ : Fin s => n) (T i)) ∧
        (Γ i).totalDegree ≤ 2 * g ∧ ∀ j, aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (Kb p) Ω'] T' Θ' (v' : Pt p Φ Ω'), WittPoint 𝓜 p c T' Θ' v' →
        Function.Injective (ev (Kb p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[Kb p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j

def OneSection : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ) (𝓜 : Model γ s Φ Unit) I
  (𝒞 : Classes Φ η ψ ζ) (n g k b : ℕ), Valid g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Kb p)),
    Satisfies I c → GenericSections 𝓜 𝒞 p n c k → ∃ P ∈ weightedDegreeLE p (fun _ : Φ => n) (Kb p) 1 (b * k + 2 * g : ℕ),
      GenericallyNonzero 𝓜 p n c P ∧ IsSection 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P

def JetNorm : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : Model γ s Φ Unit) I (n g : ℕ),
  Valid g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Kb p)), Satisfies I c →
    ∀ P ∈ weightedDegreeLE p (fun _ : Φ => n) (Kb p) 1 g, GenericallyNonzero 𝓜 p n c P →
      ∃ N ∈ weightedDegreeLE p (fun _ : Fin s => n) (Kb p) 1 (G g), ∃ P' ∈ weightedDegreeLE p (fun _ : Φ => n) (Kb p) 1 (G g), N ≠ 0 ∧
        ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S), WittPoint 𝓜 p c T Θ v →
          ev (Kb p) _ T N = ev (Kb p) _ v P * ev (Kb p) _ v P'

def SectionTaylor : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : Model γ s Φ Unit) I (n t g : ℕ),
  Valid g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Kb p)), Satisfies I c →
    ∃ Δ : (Mon fun _ : Fin s => n) → Jet (Kb p) n Φ → Jet (Kb p) n Φ, ∀ J, deg p 1 J ≤ t →
      (∀ (k : ℕ) P, P ∈ weightedDegreeLE p _ _ 1 k → Δ J P ∈ weightedDegreeLE p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : Classes Φ η ψ ζ) (b E k : ℕ) P, IsSection 𝓜 𝒞 p n c b E k P →
        IsSection 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : Jet (Kb p) n (Fin s)) P P', (∀ (S : Type) [CommRing S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S),
          WittPoint 𝓜 p c T Θ v → ev (Kb p) _ T N = ev (Kb p) _ v P * ev (Kb p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] T Θ (v : Pt p Φ S), WittPoint 𝓜 p c T Θ v →
          ev (Kb p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J, ev (Kb p) _ v (Δ q.1 P) * ev (Kb p) _ v (Δ q.2 P')

def MonomialFamily : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ζ] (s : ℕ)
  (𝓜 : Model γ s Φ Unit) I (𝒞 : Classes Φ η ψ ζ) (n g : ℕ), Valid g 𝓜 I → 0 < n → n + s ≤ a → ∃ D ≤ G g, ∀ b : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (Kb p), Satisfies I c →
      GenericSections 𝓜 𝒞 p n c g → FamilyAt 𝓜 𝒞 p n c b D (G (g + b))

def MonomialCover : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : Model γ s Φ Unit) (𝒞 : Classes Φ η ψ ζ) (b D g : ℕ), ModelBounded g 𝓜 → 𝒞.Size g → b + D ≤ g →
  ∃ 𝒜 : Cover γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), CoverSize (G g) 𝒜 ∧ (∀ I, ModelHolds 𝓜 I → 𝒜.Etale I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ) (c : γ → WittVector p (Kb p)), FamilyAt 𝓜 𝒞 p n c b D e →
      ImplicitAt 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ), IsPoint 𝓜 c t ϑ v →
      let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      evalAt c x 𝒜.D ≠ 0 ∧ evalRoot c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalRoot c x ϑ (𝒜.z f i) / evalAt c x 𝒜.D = 𝒞.entryTop 𝓜.inv v u f i) ∧
        ∀ f, evalRoot c x ϑ (𝒜.β f) / evalAt c x 𝒜.D = 𝒞.gainTop b D v u f

def MonomialFormula : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : Model γ s Φ Unit) I (𝒞 : Classes Φ η ψ ζ) (n g Q : ℕ), Valid g 𝓜 I → 𝒞.Size g → 0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, Satisfies I c → GenericSections 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a → ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → Satisfies I c →
    IsPoint 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.entry v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.entry v u (f₁ w) i) ≤ 1) →
    J ≤ g * orderSum (𝒞.gain v u) f₀ f₁ → HasRelation (G g) (J / (Q + 1)) t

def JetCoordinatesOf : Prop := ∀ a G G', Step a G G' → RootJetsPower a G → JetCoordinates a G'
def OneSectionOf : Prop := Components → GenericVanishing → OneSection
def JetNormOf : Prop := ∀ a G G', Step a G G' → JetCoordinates a G → JetNorm a G'
def SectionTaylorOf : Prop := ClearRing → ∀ a G G', Step a G G' → DeformationWith G → SectionTaylor G'
def MonomialFamilyOf : Prop := OneSection → ∀ a G G', Step a G G' → JetCoordinates a G → JetNorm a G →
  SectionTaylor G → EliminationPower a G → MonomialFamily a G'
def MonomialFormulaOf : Prop := Types.LocalSizes → ∀ a G G', Step a G G' → MonomialFamily a G → MonomialCover G →
  (ProductPower a G fun _ => True) → MonomialFormula a G'

end AbcNumberFields.V.Four
