module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

section Field

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def IsSeparatingBasis {ι : Type} (x : ι → K) : Prop :=
  IsTranscendenceBasis k x ∧ Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K


def monomialExpansion {R : Type} [CommRing R] (p : ℕ) {g : ℕ} (x : Fin g → R)
    (c : (Fin g → Fin p) → R) : R :=
  ∑ a, c a ^ p * ∏ j, x j ^ (a j : ℕ)

variable (p : ℕ) (K)

structure IsCartierOperator (C : Ω[K⁄k] →+ Ω[K⁄k]) : Prop where
  pow_smul : ∀ (f : K) (ω : Ω[K⁄k]), C (f ^ p • ω) = f • C ω
  map_exact : ∀ f : K, C (KaehlerDifferential.D k K f) = 0
  map_logarithmic : ∀ f : K,
    C (f ^ (p - 1) • KaehlerDifferential.D k K f) = KaehlerDifferential.D k K f

end Field

section Jets

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (σ : Type)

def universalJet (j : σ) : WittVector p (MvPolynomial (σ × Fin 2) k) :=
  WittVector.mk p fun n => if n = 0 then X (j, 0) else if n = 1 then X (j, 1) else 0

variable {σ}

def jetComponent (F : MvPolynomial σ (WittVector p k)) (n : ℕ) : MvPolynomial (σ × Fin 2) k :=
  (eval₂ (WittVector.map (C : k →+* MvPolynomial (σ × Fin 2) k)) (universalJet p k σ) F).coeff n

def jetConnection (j : σ) (P : MvPolynomial (σ × Fin 2) k) : MvPolynomial (σ × Fin 2) k :=
  pderiv (j, 0) P - X (j, 0) ^ (p - 1) * pderiv (j, 1) P

def levelZero (P : MvPolynomial σ k) : MvPolynomial (σ × Fin 2) k :=
  rename (fun j => (j, (0 : Fin 2))) P

def reduction (F : MvPolynomial σ (WittVector p k)) : MvPolynomial σ k :=
  map (WittVector.constantCoeff : WittVector p k →+* k) F

end Jets


section Module

variable (p : ℕ) [Fact p.Prime] (k : Type) {K σ κ : Type} [Field k] [Field K] [Algebra k K]

def levelZeroPoint (ξ : σ → K) : σ × Fin 2 → K := fun v => if v.2 = 0 then ξ v.1 else 0

def jetVector (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K × (σ → K) :=
  (aeval (levelZeroPoint ξ) (jetComponent p k F 1),
    fun j => aeval (levelZeroPoint ξ) (pderiv (j, 1) (jetComponent p k F 1)))

def jetRelations (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Submodule K (K × (σ → K)) :=
  Submodule.span K (Set.range fun i => jetVector p k ξ (G i))

abbrev JetModule (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (K × (σ → K)) ⧸ jetRelations p k ξ G

def jetUnit (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    K →ₗ[K] JetModule p k ξ G :=
  (jetRelations p k ξ G).mkQ ∘ₗ LinearMap.inl K K (σ → K)

def jetOf (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k))
    (F : MvPolynomial σ (WittVector p k)) : JetModule p k ξ G :=
  Submodule.Quotient.mk (jetVector p k ξ F)

abbrev FrobeniusForms (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (σ → K) ⧸ (jetRelations p k ξ G).map (LinearMap.snd K K (σ → K))

def jetSymbol (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    JetModule p k ξ G →ₗ[K] FrobeniusForms p k ξ G :=
  Submodule.mapQ _ _ (LinearMap.snd K K (σ → K)) (Submodule.le_comap_map _ _)

def jacobianRow (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : σ → K :=
  fun j => aeval ξ (pderiv j (reduction p k F))

def valueAt (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K :=
  aeval ξ (reduction p k F)

structure IsSmoothPresentation [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Prop where
  generates : IntermediateField.adjoin k (Set.range ξ) = ⊤
  vanish : ∀ i, valueAt p k ξ (G i) = 0
  independent : LinearIndependent K fun i => jacobianRow p k ξ (G i)
  relations : ∀ b : σ → K, ∑ j, b j • KaehlerDifferential.D k K (ξ j) = 0 ↔
    b ∈ Submodule.span K (Set.range fun i => jacobianRow p k ξ (G i))

variable [Fintype σ]

def jetConnectionAt (ξ : σ → K) (v : K × (σ → K)) : Ω[K⁄k] × (σ → Ω[K⁄k]) :=
  (KaehlerDifferential.D k K v.1 - ∑ j, (v.2 j * ξ j ^ (p - 1)) • KaehlerDifferential.D k K (ξ j),
    fun j => KaehlerDifferential.D k K (v.2 j))

end Module

end AbcNumberFields.ThetaHeights
