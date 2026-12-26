/- Reading edition
Defines Laurent monomial data and conditions for generic nonvanishing, homogeneous
representations, bounded elimination, and the deduction of small height relations from
local estimates.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module _root_.StatementData
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open Fintype (card)

structure LaurentFrameData (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))

def evalLaurentTerm {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ)
    (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)

namespace LaurentFrameData
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : LaurentFrameData Φ η ψ ζ)

def evalBeta {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := evalLaurentTerm v u (𝒞.β f)

def chartCoordinate {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S :=
  (𝒞.z f i).elim 0 (evalLaurentTerm v u)

def IsBounded3 [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g

def homogeneousFactor {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.evalBeta v u f.1 ^ b * v f.2 ^ D

def extendedCoordinates {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) :
    ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.chartCoordinate v u f.1) fun o => o.elim 1 v * v (inv f.2)
end LaurentFrameData

section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (𝒞 : LaurentFrameData Φ
    η ψ ζ) (p : ℕ)
  [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (PrimeFieldClosure p))

def isWittFrameRealization {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p
    (Fin s) S) (Θ : WittVector p S)
    (v : CoordinateFamily p Φ S) :
    Prop := WittPerturbations.IsFrameSolution 𝓜
        (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v

def genericAuxiliaryExistence (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] T Θ (v : CoordinateFamily p Φ Ω),
  isWittFrameRealization 𝓜 p c T Θ v → Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ weightAtMost p (fun _ : Φ => n) (PrimeFieldClosure p) 1 k, ev (PrimeFieldClosure p) _ v Q ≠ 0 ∧ ∀ f,
      ∃ R ∈ weightAtMost p (fun _ : ζ => n) (PrimeFieldClosure p) 1 k,
          ∀ (Ω' : Type) [Field Ω'] [Algebra (PrimeFieldClosure p) Ω'] [Algebra Ω Ω'] [IsScalarTower (PrimeFieldClosure p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (PrimeFieldClosure p) _ v Q) =
          leadingProduct (𝒞.evalBeta (CoordinateFamily.map (algebraMap Ω Ω') v) u f) R
              (𝒞.chartCoordinate (CoordinateFamily.map (algebraMap Ω Ω') v) u f)

def IsSection2 (b D k : ℕ) (P : Construction6.TruncWittPoly (PrimeFieldClosure p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ weightAtMost p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) 1 k,
      ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ
    (v : CoordinateFamily p Φ S) (u : η → (WittVector p S)ˣ), isWittFrameRealization 𝓜 p c T Θ v →
      ev (PrimeFieldClosure p) _ v P = leadingProduct (𝒞.homogeneousFactor b D v u f) R (𝒞.extendedCoordinates 𝓜.inv v u f)

def isGenericallyNonvanishing (P : Construction6.TruncWittPoly (PrimeFieldClosure p) n Φ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] T Θ (v : CoordinateFamily p Φ Ω),
  isWittFrameRealization 𝓜 p c T Θ v → Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T) →
      ev (PrimeFieldClosure p) _ v P ≠ 0

def boundedFrobeniusDecomposition (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Construction6.TruncWittPoly (PrimeFieldClosure p) n (Fin s)) (P : Fin m →
      Construction6.TruncWittPoly (PrimeFieldClosure p) n Φ)
    (h : MvPolynomial (Fin s) (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weightAtMost p _ _ 1 e ∧ IsSection2 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S), isWittFrameRealization 𝓜 p c T Θ v →
      ev (PrimeFieldClosure p) _ T (wittFrobeniusSubstitution p (fun _ : Fin s => n) _ h) = ∑ i,
          ev (PrimeFieldClosure p) _ T (A i) * ev (PrimeFieldClosure p) _ v (P i)
end AtPrime

def IsStandard (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ Unit)
    (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := satisfiesFrameIdentities 𝓜 I ∧ hasRootAndInverseRepresentatives 𝓜 I ∧ EffectiveChain.frameSpecializationBounded g 𝓜

variable (a : ℕ) (G : ℕ → ℕ)

def boundedRootPowerExpansion : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 :
    Construction6.FrameSpecialization γ s Φ Unit) I
  (n g : ℕ), IsStandard g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)), vanishesOnIdeal I c →
      ∀ P ∈ weightAtMost p
          (fun _ : Φ => n) (PrimeFieldClosure p) 1 g, ∃ A : Fin 𝓜.W.natDegree →
              Construction6.TruncWittPoly (PrimeFieldClosure p) n (Fin s),
          (∀ j, A j ∈ weightAtMost p _ _ 1 (G g)) ∧
              ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S),
        isWittFrameRealization 𝓜 p c T Θ v →
        (evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff
          0 ^ (E * p ^ (n - 1)) * ev (PrimeFieldClosure p) _ v P = ∑ j, ev (PrimeFieldClosure p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)

def genericVanishingTransfer : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ s Φ
    Unit) I,
  satisfiesFrameIdentities 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeFieldClosure p))
    (P : Construction6.TruncWittPoly (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η)), vanishesOnIdeal I c → 0 < n → (∀ (Ω :
        Type) [Field Ω]
      [Algebra (PrimeFieldClosure p) Ω] T Θ (v : CoordinateFamily p Φ Ω) (u : η → (WittVector p Ω)ˣ), isWittFrameRealization 𝓜 p c T Θ v →
      Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T) → ev (PrimeFieldClosure p) _
      (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S) (u : η → (WittVector p S)ˣ),
      isWittFrameRealization 𝓜 p c T Θ v → ev (PrimeFieldClosure p) _
          (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0

def finiteGenericRealizations : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ
    s Φ Unit) I
  (n g : ℕ), IsStandard g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)),
    vanishesOnIdeal I c → ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i))
        (_ : ∀ i, Algebra (PrimeFieldClosure p) (Ω i)) (T : ∀ i, CoordinateFamily p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, CoordinateFamily p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (PrimeFieldClosure p)),
      (∀ i, isWittFrameRealization 𝓜 p c (T i) (Θ i) (v i) ∧
        Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) (T i)) ∧ (Γ i).totalDegree ≤ 2 * g ∧ ∀ j,
        aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (PrimeFieldClosure p) Ω'] T' theta3 (v' : CoordinateFamily p Φ Ω'),
        isWittFrameRealization 𝓜 p c T' theta3 v' → Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[PrimeFieldClosure p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j

def uniformAuxiliaryExistence : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ)
    (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) I
  (𝒞 : LaurentFrameData Φ η ψ ζ) (n g k b : ℕ), IsStandard g 𝓜 I → 0 < n →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)), vanishesOnIdeal I c →
      genericAuxiliaryExistence 𝓜 𝒞 p n c k → ∃ P ∈ weightAtMost p (fun _ : Φ => n) (PrimeFieldClosure p) 1 (b * k + 2 * g : ℕ),
          isGenericallyNonvanishing 𝓜 p n c P ∧ IsSection2 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P

def boundedBaseMultiple : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ s Φ
    Unit) I
  (n g : ℕ), IsStandard g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)),
    vanishesOnIdeal I c → ∀ P ∈ weightAtMost p (fun _ : Φ => n) (PrimeFieldClosure p) 1 g, isGenericallyNonvanishing 𝓜 p n c P →
      ∃ N ∈ weightAtMost p (fun _ : Fin s => n) (PrimeFieldClosure p) 1 (G g),
        ∃ P' ∈ weightAtMost p (fun _ : Φ => n) (PrimeFieldClosure p) 1 (G g), N ≠ 0 ∧
          ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S),
              isWittFrameRealization 𝓜 p c T Θ v →
              ev (PrimeFieldClosure p) _ T N = ev (PrimeFieldClosure p) _ v P * ev (PrimeFieldClosure p) _ v P'

def boundedWittDifferentialOperators : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : Construction6.FrameSpecialization
    γ s Φ Unit) I
  (n t g : ℕ), IsStandard g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)), vanishesOnIdeal I c → ∃ Δ :
      (WittMultiIndex fun _ : Fin s => n) → Construction6.TruncWittPoly (PrimeFieldClosure p) n Φ →
          Construction6.TruncWittPoly (PrimeFieldClosure p) n Φ, ∀ J, indexWeight p 1 J ≤ t →
          (∀ (k : ℕ) P, P ∈ weightAtMost p _ _ 1 k → Δ J P ∈ weightAtMost p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : LaurentFrameData Φ η ψ ζ) (b E k : ℕ) P,
        IsSection2 𝓜 𝒞 p n c b E k P → IsSection2 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : Construction6.TruncWittPoly (PrimeFieldClosure p) n (Fin s)) P P',
          (∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S),
              isWittFrameRealization 𝓜 p c T Θ v →
              ev (PrimeFieldClosure p) _ T N = ev (PrimeFieldClosure p) _ v P * ev (PrimeFieldClosure p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S), isWittFrameRealization 𝓜 p c T Θ v →
          ev (PrimeFieldClosure p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
                ev (PrimeFieldClosure p) _ v (Δ q.1 P) * ev (PrimeFieldClosure p) _ v (Δ q.2 P')

def uniformFrobeniusDecomposition : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η]
    [Fintype ζ] (s : ℕ)
  (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) I (𝒞 : LaurentFrameData Φ η ψ ζ) (n g : ℕ), IsStandard g 𝓜 I → 0 < n → n +
      s ≤ a → ∃ D ≤
    G g, ∀ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (PrimeFieldClosure p),
      vanishesOnIdeal I c → genericAuxiliaryExistence 𝓜 𝒞 p n c g → boundedFrobeniusDecomposition 𝓜 𝒞 p n c b D (G (g + b))

def boundedMonicEquationConstruction : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (𝒞 : LaurentFrameData Φ η ψ ζ) (b D g : ℕ),
      EffectiveChain.frameSpecializationBounded g 𝓜 → 𝒞.IsBounded3 g →
      b + D ≤ g →
  ∃ 𝒜 : MonicEquationData γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), EffectiveChain.complexityBounded
      (G g) 𝒜 ∧
    (∀ I, satisfiesFrameIdentities 𝓜 I → 𝒜.hasSimpleRootsOffDenominator I) ∧ (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ)
      (c : γ → WittVector p (PrimeFieldClosure p)), boundedFrobeniusDecomposition 𝓜 𝒞 p n c b D e →
          HasHomogeneousWittIdentity 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ),
      WittPerturbations.IsFrameSolution 𝓜 c t ϑ v → let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      evalParamsAndVars c x 𝒜.D ≠ 0 ∧ evalAtRoot c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalAtRoot c x ϑ (𝒜.z f i) / evalParamsAndVars c x 𝒜.D = 𝒞.extendedCoordinates 𝓜.inv v u f
            i) ∧
        ∀ f, evalAtRoot c x ϑ (𝒜.β f) / evalParamsAndVars c x 𝒜.D = 𝒞.homogeneousFactor b D v u f

def laurentFrameHeightRelation : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) I (𝒞 : LaurentFrameData Φ η ψ ζ) (n g Q : ℕ), IsStandard g 𝓜 I → 𝒞.IsBounded3 g
      →
      0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, vanishesOnIdeal I c → genericAuxiliaryExistence 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) →
        vanishesOnIdeal I c →
    WittPerturbations.IsFrameSolution 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g *
        J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.chartCoordinate v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.chartCoordinate v u (f₁ w) i) ≤ 1) →
    J ≤ g * ArithBounds.negativeLocalLogSum (𝒞.evalBeta v u) f₀ f₁ → hasSmallHeightRelation (G g) (J / (Q + 1)) t

def rootExpansionFromForwardStep : Prop := ∀ a G G', ForwardStep a G G' → simpleRootWittWeightBound a G → boundedRootPowerExpansion a G'
def uniformAuxiliaryFromGenericModels : Prop := finiteGenericRealizations → genericVanishingTransfer → uniformAuxiliaryExistence
def baseMultipleFromRootExpansion : Prop := ∀ a G G', ForwardStep a G G' → boundedRootPowerExpansion a G → boundedBaseMultiple a G'
def operatorsFromWittPerturbations : Prop := WittPerturbations.WittHomogenization → ∀ a G G', ForwardStep a G G' →
    EffectiveChain.wittPerturbationFamily G →
    boundedWittDifferentialOperators G'
def decompositionFromBoundedOperators : Prop := uniformAuxiliaryExistence → ∀ a G G', ForwardStep a G G' → boundedRootPowerExpansion a G →
  boundedBaseMultiple a G → boundedWittDifferentialOperators G → wittDerivativeGenerationBound a G → uniformFrobeniusDecomposition a G'
def heightRelationFromDecomposition : Prop := ∀ a G G', ForwardStep a G G' → uniformFrobeniusDecomposition a G →
  boundedMonicEquationConstruction G → (heightAlgebraicityForDegrees a G fun _ => True) → laurentFrameHeightRelation a G'

end ArithBounds.ProjectiveEstimates.OrderedLevels
