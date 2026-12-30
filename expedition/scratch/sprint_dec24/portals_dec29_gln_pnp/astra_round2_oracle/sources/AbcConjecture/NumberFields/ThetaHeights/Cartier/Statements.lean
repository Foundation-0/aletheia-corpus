module
public import AbcConjecture.NumberFields.ThetaHeights.Cartier.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial KaehlerDifferential

def MonomialBasisTranscendental : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ → Function.Bijective (monomialExpansion p x)

def MonomialBasisSeparable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E L : Type) [Field E] [Field L] [Algebra E L] [CharP E p]
    [Algebra.IsSeparable E L] (g : ℕ) (x : Fin g → E),
    Function.Bijective (monomialExpansion p x) →
    Function.Bijective (monomialExpansion p fun j => algebraMap E L (x j))

def MonomialBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsSeparatingBasis k x →
    Function.Bijective (monomialExpansion p x)

def MonomialBasisOf : Prop := MonomialBasisTranscendental → MonomialBasisSeparable → MonomialBasis

def KaehlerBasisTranscendental : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    AlgebraicIndependent k x → IntermediateField.adjoin k (Set.range x) = ⊤ →
    LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def KaehlerBasisSeparable : Prop :=
  ∀ (k E L : Type) [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [Algebra.IsSeparable E L] (g : ℕ) (y : Fin g → E),
    LinearIndependent E (fun j => D k E (y j)) →
    Submodule.span E (Set.range fun j => D k E (y j)) = ⊤ →
    LinearIndependent L (fun j => D k L (algebraMap E L (y j))) ∧
      Submodule.span L (Set.range fun j => D k L (algebraMap E L (y j))) = ⊤

def KaehlerBasis : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    IsSeparatingBasis k x → LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def KaehlerBasisOf : Prop := KaehlerBasisTranscendental → KaehlerBasisSeparable → KaehlerBasis

def LogarithmicSum : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [CommRing k] [CommRing K] [Algebra k K] (f g : K), (f + g) ^ (p - 1) • D k K (f + g) =
      f ^ (p - 1) • D k K f + g ^ (p - 1) • D k K g +
        D k K (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : K) * f ^ i * g ^ (p - i))

def KernelDerivation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsSeparatingBasis k x →
    ∀ f : K, D k K f = 0 ↔ ∃ h : K, h ^ p = f

def KernelDerivationOf : Prop := MonomialBasis → KaehlerBasis → KernelDerivation

def CartierOperatorExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsSeparatingBasis k x →
    ∃ C : Ω[K⁄k] →+ Ω[K⁄k], IsCartierOperator k K p C ∧
      ∀ (j : Fin g) (a : Fin g → ℕ), (∀ i, a i < p) → ∀ c : K,
        C ((c ^ p * ∏ i, x i ^ a i) • D k K (x j)) =
          if a = Pi.single j (p - 1) then c • D k K (x j) else 0

def CartierOperatorExistsOf : Prop :=
  MonomialBasis → KaehlerBasis → LogarithmicSum → CartierOperatorExists

def JetComponentZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] (F : MvPolynomial σ (WittVector p k)),
    jetComponent p k F 0 = levelZero k (reduction p k F)

def JetComponentOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    pderiv (j, 1) (jetComponent p k F 1) = levelZero k (pderiv j (reduction p k F)) ^ p

def JetConnectionFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    jetConnection p k j (jetComponent p k F 1) =
      -(jetComponent p k F 0) ^ (p - 1) * pderiv (j, 0) (jetComponent p k F 0)

def JetSequence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    IsSmoothPresentation p k ξ G →
    Function.Injective (jetUnit p k ξ G) ∧
    LinearMap.range (jetUnit p k ξ G) = LinearMap.ker (jetSymbol p k ξ G) ∧
    Function.Surjective (jetSymbol p k ξ G) ∧
    Module.finrank K (FrobeniusForms p k ξ G) = Module.finrank K Ω[K⁄k] ∧
    ∃ φ : Ω[K⁄k] →+ FrobeniusForms p k ξ G, Function.Injective φ ∧
      (∀ (f : K) (ω : Ω[K⁄k]), φ (f • ω) = f ^ p • φ ω) ∧
      Submodule.span K (Set.range φ) = ⊤ ∧
      ∀ F : MvPolynomial σ (WittVector p k),
        jetSymbol p k ξ G (jetOf p k ξ G F) = φ (D k K (valueAt p k ξ F))

def JetSequenceOf : Prop := JetComponentOne → JetSequence

def JetCoordinates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    IsSmoothPresentation p k ξ G → ∀ (g : ℕ) (F' : Fin g → MvPolynomial σ (WittVector p k)),
    LinearIndependent K (fun j => D k K (valueAt p k ξ (F' j))) →
    Submodule.span K (Set.range fun j => D k K (valueAt p k ξ (F' j))) = ⊤ →
    LinearIndependent K
        (Fin.cons (jetUnit p k ξ G 1) (fun j => jetOf p k ξ G (F' j)) : Fin (g + 1) → _) ∧
      Submodule.span K (Set.range
        (Fin.cons (jetUnit p k ξ G 1) (fun j => jetOf p k ξ G (F' j)) : Fin (g + 1) → _)) = ⊤ ∧
      ∀ (F : MvPolynomial σ (WittVector p k)) (c : Fin g → K),
        D k K (valueAt p k ξ F) = ∑ j, c j • D k K (valueAt p k ξ (F' j)) →
        jetOf p k ξ G F - ∑ j, c j ^ p • jetOf p k ξ G (F' j) ∈ LinearMap.range (jetUnit p k ξ G)

def JetCoordinatesOf : Prop := JetSequence → JetCoordinates

def JetConnectionAt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)),
    jetConnectionAt p k ξ (jetVector p k ξ F) =
      (-(valueAt p k ξ F ^ (p - 1) • D k K (valueAt p k ξ F)), 0)

def JetConnectionAtOf : Prop :=
  JetComponentZero → JetComponentOne → JetConnectionFormula → JetConnectionAt

def CartierOfJets : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (C : Ω[K⁄k] →+ Ω[K⁄k]), IsCartierOperator k K p C →
    ∀ (ξ : σ → K) (n : ℕ) (u : Fin n → K) (V : Fin n → MvPolynomial σ (WittVector p k)),
      (jetConnectionAt p k ξ (∑ i, u i ^ p • jetVector p k ξ (V i))).2 = 0 ∧
      C (jetConnectionAt p k ξ (∑ i, u i ^ p • jetVector p k ξ (V i))).1 =
        -∑ i, u i • D k K (valueAt p k ξ (V i))

def CartierOfJetsOf : Prop := JetConnectionAt → CartierOfJets

def CartierBlock : Prop :=
  KernelDerivation ∧ CartierOperatorExists ∧ JetComponentZero ∧ JetComponentOne ∧
    JetConnectionFormula ∧ JetSequence ∧ JetCoordinates ∧ JetConnectionAt ∧ CartierOfJets

end AbcNumberFields.ThetaHeights
