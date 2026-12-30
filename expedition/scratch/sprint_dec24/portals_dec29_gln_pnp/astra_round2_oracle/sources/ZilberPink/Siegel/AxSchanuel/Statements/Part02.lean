import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def K4a : Prop := ∀ (p : Type) [Fintype p] [DecidableEq p] (Λ : Submodule ℤ (p → ℤ)),
  ∃ (r : ℕ) (B : Matrix p (Fin r) ℤ), (∀ b, b ∈ Λ ↔ ∃ c, b = B *ᵥ c) ∧
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec ∧
    ∀ M M' : Matrix p p ℤ, M * M' = 1 → (∀ b ∈ Λ, M *ᵥ b ∈ Λ ∧ M' *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, M * B = B * C ∧ C.det ^ 2 = 1
structure Psh {g : ℕ} (φ : SymmetricCoordinateSpace g → ℝ) : Prop where
  an : AnalyticOnNhd ℝ φ (HS g)
  sub : ∀ (τ : ℂ → SymmetricCoordinateSpace g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ HS g → 0 ≤ lap (fun z => φ (τ z)) u
  grow : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ HS g, ∀ X : ℝ, 2 ≤ X → (∀ i j, |SiegelComplexStructureOfCoords v i j| ≤ X) → φ v ≤ C * Real.log X
def SiegelLogDetVariation : Prop := ∀ (g : ℕ) (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (R : HRep g p) (B : Matrix p r ℝ), Function.Injective B.mulVec →
    Psh (fun v => logGramDet (polM R.Hp (SiegelComplexStructureOfCoords v)) B) ∧
    ∀ (τ : ℂ → SymmetricCoordinateSpace g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ HS g →
      lap (fun z => logGramDet (polM R.Hp (SiegelComplexStructureOfCoords (τ z))) B) u = 0 →
      ∃ C : Matrix r r ℝ, R.dρ (entrywiseDirectionalDeriv ℝ (fun z => SiegelComplexStructureOfCoords (τ z)) u 1) * B = B * C
def SiegelLogDetVariationImplication : Prop := U1 → J3 → K1 → SiegelLogDetVariation
def K4c : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → ∀ (g' : ℕ) (X : Per S Γ g'), ∀ φ : SymmetricCoordinateSpace g' → ℝ, Psh φ →
    (∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v) → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f UpperHalfPlaneSet₃ →
    (∀ u ∈ UpperHalfPlaneSet₃, MvPolynomial.eval (f u) h ≠ 0) → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im →
      ∀ q, (f u, q) ∈ S → φ (X.pr q.1) ≤ C + C * Real.log u.im
def LogarithmicGrowthImplication : Prop := J2g → C2e → K3 → K4c
def K4d : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → S.Nonempty →
    ∀ (g' : ℕ) (X : Per S Γ g'), ∀ φ : SymmetricCoordinateSpace g' → ℝ, Psh φ →
    (∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v) →
    ∃ c : ℝ, ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c
def FibreMaximumConstantImplication : Prop := C2b → K2 → K4c → K4d
def K4e : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ →
    ∀ (g' : ℕ) (X : Per S Γ g'), ∀ (φ : SymmetricCoordinateSpace g' → ℝ) (c : ℝ), ContinuousOn φ (HS g') →
    (∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v) →
    (∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c) →
    ∃ w0 σ, AnalyticAt ℂ σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ φ (X.pr (σ w).1) = c
def K4f : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → IsPreconnected S →
    ∀ (g' : ℕ) (X : Per S Γ g'), ∀ L : Submodule ℝ (Mat g' ℝ),
    (∃ w0 σ, AnalyticAt ℂ σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧
      ∀ z : d → ℂ, entrywiseDirectionalDeriv ℝ (fun y => SiegelComplexStructureOfCoords (X.pr (σ y).1)) w z ∈ L) →
    ∀ p ∈ S, ∀ p' ∈ S, SiegelComplexStructureOfCoords (X.pr p.2.1) - SiegelComplexStructureOfCoords (X.pr p'.2.1) ∈ L
def ComplexStructureConstancyImplication : Prop := J3 → C2c → K4f
def K4 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : Per S Γ g'), ∀ (p : Type) [Fintype p] [DecidableEq p] (R : HRep g' p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ,
      R.dρ (SiegelComplexStructureOfCoords (X.pr q.2.1) - SiegelComplexStructureOfCoords (X.pr q'.2.1)) *ᵥ (fun i => (b i : ℝ)) ∈
        Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def K4_of : Prop := J3 → K4a → SiegelLogDetVariation → K4d → K4e → K4f → K4
def AdComb {g : ℕ} (Γ : Subgroup (Sp g)) (a : Mat g ℝ) : Prop :=
  ∃ (s : Finset (Sp g)) (c : Sp g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧
    ∀ b : Mat g ℝ, a * b - b * a = ∑ γ ∈ s, c γ • AdR ℝ γ b
def K5 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : Per S Γ g'), ∀ q ∈ S, ∀ q' ∈ S,
      AdComb X.π.range (SiegelComplexStructureOfCoords (X.pr q.2.1) - SiegelComplexStructureOfCoords (X.pr q'.2.1))
def K5_of : Prop := HAd → BlockDiagonalHodgeRep → K4 → K5

def MemRealSpanIffRationalDuals : Prop := ∀ (g : ℕ) (U : Set (Mat g ℚ)) (a : Mat g ℝ),
  a ∈ realSpan U ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, a.map l ∈ Submodule.span ℚ U
def A1b : Prop := ∀ (g : ℕ) (Γ : Subgroup (Sp g)) (a : Mat g ℝ) (l : ℝ →ₗ[ℚ] ℚ),
  (AdComb Γ a → AdSpan ℚ Γ (a.map l)) ∧ (InSymplecticLieAlgebra a → InSymplecticLieAlgebra (a.map l))
def A1c : Prop := ∀ (g : ℕ) (Γ : Subgroup (Sp g)),
  (∃ L : LieSubalgebra ℚ (Mat g ℚ), ∀ a, a ∈ L ↔ InSymplecticLieAlgebra a ∧ AdSpan ℚ Γ a) ∧
  ∀ a, AdSpan ℚ Γ a → AdSpan ℝ Γ a ∧ AdSpan ℂ Γ a
def A1d : Prop := ∀ (g : ℕ) (𝔫 : LieSubalgebra ℚ (Mat g ℚ)),
  (∀ a ∈ realSpan (𝔫 : Set (Mat g ℚ)), ∀ b ∈ realSpan (𝔫 : Set (Mat g ℚ)),
    a * b - b * a ∈ realSpan (𝔫 : Set (Mat g ℚ))) ∧
  ((∀ a ∈ 𝔫, InSymplecticLieAlgebra a) → ∀ a ∈ realSpan (𝔫 : Set (Mat g ℚ)), InSymplecticLieAlgebra a)
def MonodromyAlgebraOfParts : Prop := J1 → J3 → K5 → MemRealSpanIffRationalDuals → A1b → A1c → MonodromyAlgebraOfCovering
def A3 : Prop := ∀ (g : ℕ) (J : Mat g ℝ) (L : Submodule ℝ (Mat g ℝ)), IsCompatibleComplexStructure J → (∀ a ∈ L, InSymplecticLieAlgebra a) →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → Normal J L → L ⊓ pp J ≤ commutatorSpan (L : Set (Mat g ℝ))
def ProjectionTraceContinuousIntegral : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (s : Set X) (J : X → Mat g ℝ)
  (L : Submodule ℝ (Mat g ℝ)), IsPreconnected s → ContinuousOn J s →
    (∀ x ∈ s, J x * J x = -1 ∧ Normal (J x) L) → ∀ x ∈ s, ∀ y ∈ s,
      Module.finrank ℝ ↥(L ⊓ pp (J x)) = Module.finrank ℝ ↥(L ⊓ pp (J y))
def SiegelEvaluationKernelLemma : Prop := ∀ (g : ℕ), ∀ τ ∈ siegel g, ∀ (L : Submodule ℝ (Mat g ℝ)) (E : Submodule ℂ (Pt g)),
  L ≤ pp (SiegelComplexStructure τ) → (∀ a ∈ L, ev τ (a.map ofReal) ∈ E) → Module.finrank ℝ L ≤ 2 * Module.finrank ℂ E
def SiegelEvaluationKernelImplication : Prop := J1 → SiegelEvaluationKernelLemma
def A5 : Prop := ∀ (g : ℕ) (J : Mat g ℝ) (L : Submodule ℝ (Mat g ℝ)), J * J = -1 →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → Normal J L →
    Normal J ((L ⊓ pp J) ⊔ commutatorSpan ((L ⊓ pp J : Submodule ℝ _) : Set (Mat g ℝ))) ∧
    ∀ b ∈ L, Normal b ((L ⊓ pp J) ⊔ commutatorSpan ((L ⊓ pp J : Submodule ℝ _) : Set (Mat g ℝ)))
def TightIdealNormalised : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : Per S Γ g'), ∀ 𝔫, IsMon ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∀ p ∈ S, ∀ 𝔪 : LieSubalgebra ℚ (Mat g' ℚ),
      realSpan (𝔫 : Set (Mat g' ℚ)) ⊓ pp (SiegelComplexStructureOfCoords (X.pr p.2.1)) ≤ realSpan (𝔪 : Set (Mat g' ℚ)) → 𝔫 ≤ 𝔪
def TightIdealNormalisedOfParts : Prop := J1 → J3 → J4 → K4f → A1d → ProjectionTraceContinuousIntegral → A5 → TightIdealNormalised

theorem mon_of_parts (u1 : U1) (u2 : U2_of) (j1 : J1) (j2 : J2) (j2g : SymplecticActionOfMatrixCalculus) (j3 : J3_of) (j4 : ComplexStructureDerivativeImplication) (had : AdjointHodgeRepImplication)
    (hs : BlockDiagonalHodgeRep) (k1a : K1a) (k1 : K1_of) (k2a : K2a) (k2 : K2_of) (k3a : K3a) (k3 : ComplexStructureGrowthOfSchwarzPick) (c2o : C2o)
    (c2b : C2b_of) (c2c : C2c_of) (c2d : C2d_of) (c2e : C2e_of) (k4a : K4a) (k4b : SiegelLogDetVariationImplication) (k4c : LogarithmicGrowthImplication)
    (k4d : FibreMaximumConstantImplication) (k4e : K4e) (k4f : ComplexStructureConstancyImplication) (k4 : K4_of) (k5 : K5_of) (a1a : MemRealSpanIffRationalDuals) (a1b : A1b)
    (a1c : A1c) (mon : MonodromyAlgebraOfParts) : MonodromyAlgebraOfCovering :=
  have j3' := j3 u1 j1 j2
  mon j1 j3' (k5 (had u1 j1 j2 j3' (j4 u1 j1 j3')) hs
    (k4 j3' k4a (k4b u1 j3' (k1 u1 (u2 u1) k1a))
      (k4d (c2b c2o) (k2 k2a) (k4c (j2g u1) (c2e (j2g u1) (c2d (j2g u1))) (k3 k3a))) k4e
      (k4f j3' (c2c (j2g u1))))) a1a a1b a1c
end SiegelZilberPink.AxSchanuelOnArc
