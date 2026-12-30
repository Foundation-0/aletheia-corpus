module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.ProductFormulas
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.Frames

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Types
open AbcFoundations AbcFoundations.WittJets.WittPolynomials NumberField Module AbcVojtaHyperbolicity Height
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.SharpDiscriminant.Forms (FrameAlg)

structure Class (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev Tower (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace Class
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (κ : Class Φ B s)

def tower {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : Tower Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def gain (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.ph κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def Admissible (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))

def Form (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (JetTheory.Kb p))
    (Q : O (JetTheory.Kb p) fun _ : Fin s => n) (R : O (JetTheory.Kb p) fun _ : Tower Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (JetTheory.Kb p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S) (v : Pt p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (JetTheory.Kb p) S) (c g)
    IsUnit (evalAt c' T 𝓜.dl) → evalRoot c' T Θ 𝓜.W = 0 →
    (∀ f, evalAt c' T 𝓜.dl * v f = evalRoot c' T Θ (𝓜.el f)) →
    ev (JetTheory.Kb p) _ T Q =
      (κ.gain 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (JetTheory.Kb p) _ (κ.tower 𝓜 v u) R
end Class

def IsUniversal {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : Model γ s Φ B) (c : γ → Λ)
    (M : FrameAlg Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.phi β = M.gen (𝓜.ph β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (evalAt (τ ∘ c) T 𝓜.dl) → evalRoot (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, evalAt (τ ∘ c) T 𝓜.dl * v f = evalRoot (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def UniversalAlgebra : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), ModelHolds 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), Satisfies I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : FrameAlg Λ 𝒜 s g ρ Φ B), IsUniversal 𝓜 c M

def FormOfLocal : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  ModelHolds 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (JetTheory.Kb p)), Satisfies I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (JetTheory.Kb p)) 𝒜] (g ρ : ℕ)
    (M : FrameAlg (WittVector p (JetTheory.Kb p)) 𝒜 s g ρ Φ B), IsUniversal 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : O (JetTheory.Kb p) fun _ : Fin s => m + 1) (κ : Class Φ B s),
    M.LocalForm p (JetTheory.Kb p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ weightedDegreeLE p _ _ 1 (D + k : ℕ) ∧ κ.Form 𝓜 l D p (m + 1) c Q R

def ClassCover : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : Model γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → Class Φ B s)
  (l D : ℕ), ∃ 𝒜 : Cover γ (Fin s ⊕ Bool) (Tower Φ s) φ,
    (∀ I, ModelHolds 𝓜 I → 𝒜.Etale I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (JetTheory.Kb p)) (f : φ) Q R,
      (κ f).Form 𝓜 l D p n c Q R → 𝒜.Form p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 → (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      evalAt c x 𝒜.D ≠ 0 ∧ evalRoot c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalRoot c x ϑ (𝒜.z f i) / evalAt c x 𝒜.D = (κ f).tower 𝓜 v u i) ∧
        ∀ f, evalRoot c x ϑ (𝒜.β f) / evalAt c x 𝒜.D = (κ f).gain 𝓜 l D v u

def AdmissibleFinite : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : Class Φ B s | κ.Admissible l c W A}.Finite

def LocalSizes : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def FiniteValues : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def PrimeBelow : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def Uniformiser : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def LocalClass : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : Model γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : Class Φ B s, κ.Admissible l c W A ∧
    (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.gain 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.ph β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : Class Φ B s, κ.Admissible l c W A ∧ (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.gain 𝓜 l D v u)) = l * Real.log (w (v (𝓜.ph β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : Class Φ B s, κ.Admissible l c W A ∧
    (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.gain 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.ph β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))

def HeightNat : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def ClassChoice : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → Class Φ B s) (b' : FinitePlace F → Class Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).Admissible l c W A ∧ ∀ i, w ((a' w).tower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).Admissible l c W A ∧ ∀ i, w ((b' w).tower 𝓜 v u i) ≤ 1) ∧
      l * frameSum (fun β => (v (𝓜.ph β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a' b'

def UniformiserOf : Prop := PrimeBelow → Uniformiser

def ClassChoiceOf : Prop :=
  LocalSizes → FiniteValues → Uniformiser → LocalClass → HeightNat → ClassChoice

end AbcNumberFields.V.Types
