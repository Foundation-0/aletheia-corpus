/- Reading edition
Defines separated finite point sets, thickened avoidance regions, chain relations between
analytic discs, block diagonal Siegel embeddings, Kronecker adjoint actions and graded
families used throughout the monodromy argument.
-/

import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def Control {m n R : Type} [Norm R] (B : ℝ) (A : Matrix m n R) : Prop := ∀ i j, ‖A i j‖ ≤ B
def Eqv (κ : ℝ) (τ τ' : CoordinateFamily g) : Prop := ∀ x : SymplecticIndex g → ℝ,
  x ⬝ᵥ extendModuli τ' *ᵥ x ≤ κ * (x ⬝ᵥ extendModuli τ *ᵥ x) ∧ x ⬝ᵥ extendModuli τ *ᵥ x ≤ κ * (x ⬝ᵥ extendModuli τ' *ᵥ x)

structure SubmoduleReindexing (g : ℕ) where
  c : ℂ
  R : ℝ
  β : ℂ → Point3 g
def SubmoduleReindexing.IsAnalyticDisc (a : SubmoduleReindexing g) : Prop :=
  0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) (heightSubmodule g)
def SubmoduleReindexing.map {g' : ℕ} (f : Point3 g → Point3 g') (a : SubmoduleReindexing g) : SubmoduleReindexing g' := ⟨a.c, a.R, f ∘ a.β⟩
def IntegralAdjoints (a b : SubmoduleReindexing g) : Prop := a.IsAnalyticDisc ∧ b.IsAnalyticDisc ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def RelChain {X : Type} (r : X → X → Prop) (k : ℕ) (a b : X) : Prop :=
  ∃ x : ℕ → X, x 0 = a ∧ x k = b ∧ ∀ i < k, r (x i) (x (i + 1))
def IsNearPair (P : Set ℂ) (s t : ℂ) : Prop := s ∉ P ∧ t ∉ P ∧ ‖s - t‖ ≤ min (infDist s P) (infDist t P) / 10
def squareThickening (P : Set ℂ) (ρ : ℝ) : Set ℂ := {t | ‖t‖ ≤ 2 / ρ ∧ ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖}
def IsWellSeparated (P : Set ℂ) (ρ : ℝ) : Prop := 0 < ρ ∧ ρ ≤ 1 ∧ (∀ p ∈ P, ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1 / ρ) ∧
  ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ρ ≤ ‖p - p'‖
section
variable {d Φ : Type}
def hPrimeCase (h : MvPolynomial d ℂ) (b o : d → ℂ) : Set ℂ := {t | MvPolynomial.eval (b + t • o) h = 0}
def valuation_condition_algebraic_iff (S : Set ((d → ℂ) × Φ)) (b o : d → ℂ) (A : Set ℂ) : Set (ℂ × Φ) :=
  {x | x.1 ∈ A ∧ (b + x.1 • o, x.2) ∈ S}
def IsMaximalFiber (h : MvPolynomial d ℂ) (b o : d → ℂ) : Prop := ∀ o', (hPrimeCase h b o').ncard ≤ (hPrimeCase h b o).ncard
def ApproximableFamily [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)) : Prop :=
  (∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0) ∧
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def IsHeightBounded3 (X : ℝ) (h : MvPolynomial d ℤ) : Prop :=
  (h.totalDegree : ℝ) ≤ X ∧ ∑ m ∈ h.support, |(h.coeff m : ℝ)| ≤ Real.exp X
def complexify2 (h : MvPolynomial d ℤ) : MvPolynomial d ℂ := MvPolynomial.map (Int.castRingHom ℂ) h
def IsSmallRationalPoint (Z : ℝ) (w : d → ℂ) : Prop := ∃ (q : ℕ) (a : d → ℤ), 0 < q ∧ (q : ℝ) ≤ Real.exp Z ∧
  ∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ w i = (a i : ℂ) / q
def upperRay (r : ℝ) (y : d → ℂ) (u : ℂ) : Option d → ℂ := fun i => i.elim (r * ex u) y
end
abbrev IsBasedInDomain {d e : Type} (S : Set (ParameterFiberPair g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ heightSubmodule g
def IsFiniteUpToGroup {d e : Type} (X : ℝ) (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)) : Prop :=
  ∀ w, ∃ T : Finset (StepFiber g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧
    ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, actFiber γ q ∈ T
def IsUpperRayLift {d e : Type} [Fintype e] (S : Set (ParameterFiberPair g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → StepFiber g e) : Prop :=
  AnalyticOnNhd ℂ β upperHalf ∧ ∀ u ∈ upperHalf, (upperRay r y u, β u) ∈ S
def HasTaggedMatrixLimit (β : ℂ → Point3 g) (b : Point3 g) : Prop := b ∈ heightSubmodule g ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def SourceCodeIndex (β : ℂ → Point3 g) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : SubFamily g, Control B (imagPartMatrix (act5 γ (β (y * I))))

def e2 (g : ℕ) : hNLeMul3 (g + g) ≃ hNLeMul3 g ⊕ hNLeMul3 g :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
def blockDiagPair {R : Type} [Zero R] (a : Bool → MatrixFamily g R) : MatrixFamily (g + g) R :=
  (fromBlocks (a false) 0 0 (a true)).submatrix (e2 g) (e2 g)
def blockDiagPoint (v : Bool → Point3 g) : Point3 (g + g) :=
  upperTriangularCoords ((fromBlocks (sym (v false)) 0 0 (sym (v true))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
def copyIndex (j : Bool) (i : Fin g) : Fin (g + g) := finSumFinEquiv (cond j (Sum.inr i) (Sum.inl i))
def blockComponent3 (j : Bool) (v : Point3 (g + g)) : Point3 g := upperTriangularCoords ((sym v).submatrix (copyIndex j) (copyIndex j))
def IsBlockDiagonalFamily {d e : Type} (S : Set (ParameterFiberPair (g + g) d e)) (Γ : Subgroup (SubFamily (g + g))) (ρ : Bool → Γ →* SubFamily g) : Prop :=
  (∀ p ∈ S, ∃ v, p.2.1 = blockDiagPoint v) ∧ ∀ γ : Γ, γ.1.1 = blockDiagPair fun j => (ρ j γ).1

def adjointKron (γ : SubFamily g) : TensorMatrix g ℤ := kroneckerMap (· * ·) γ.1 (γ⁻¹).1ᵀ
def adTensor {R : Type} [CommRing R] (a : MatrixFamily g R) : TensorMatrix g R :=
  kroneckerMap (· * ·) a 1 - kroneckerMap (· * ·) 1 aᵀ
def toReal2 (y : TensorMatrix g ℤ) : TensorMatrix g ℝ := y.map (Int.cast : ℤ → ℝ)
def realSpan3 (Λ : Set (TensorMatrix g ℤ)) : Submodule ℝ (TensorMatrix g ℝ) := Submodule.span ℝ (toReal2 '' Λ)
def DomainSizeBound {R : Type} [CommRing R] (a b : MatrixFamily g R) : Module.End R (TensorMatrix g R) :=
  LinearMap.mulLeft R (adTensor a) - LinearMap.mulRight R (adTensor b)
def Stab (D : Module.End ℝ (TensorMatrix g ℝ)) (Λ : Set (TensorMatrix g ℤ)) : Prop := ∀ y ∈ realSpan3 Λ, D y ∈ realSpan3 Λ
def placeDividesInt {m n : Type} (l : ℕ) (y : Matrix m n ℤ) : Prop := ∀ a b, (l : ℤ) ∣ y a b

structure StructuralData {G : Type} [Group G] (ρ : Bool → G →* SubFamily g) (𝒯 : Set (Bool → CoordinateFamily g)) : Prop where
  mem : ∀ τ ∈ 𝒯, ∀ j, τ j ∈ siegelProof g
  diagonal_equalizer_stable : ∀ γ, ∀ τ ∈ 𝒯, (fun j => act2 (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, CongruentMod 4 (ρ j γ).1 1
  key : ∀ i j (Λ : Set (TensorMatrix g ℤ)), (∀ γ, ∀ y ∈ Λ, adjointKron (ρ j γ) * y * adjointKron (ρ i γ)⁻¹ ∈ Λ) →
    ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (DomainSizeBound (hcLe2 (τ j) - hcLe2 (τ' j)) (hcLe2 (τ i) - hcLe2 (τ' i))) Λ
  split : ∀ j, ∃ Z : MatrixFamily g ℝ, (∀ γ, conjAction3 ℝ (ρ j γ) Z = Z) ∧ ∀ U : Submodule ℝ (MatrixFamily g ℝ),
    (∀ γ, ∀ x ∈ U, conjAction3 ℝ (ρ j γ) x ∈ U) → ∀ τ ∈ 𝒯, IsCommutatorStable (hcLe2 (τ j) - Z) U
def conjHom {G : Type} [Group G] (α : SubFamily g) (ρ : G →* SubFamily g) : G →* SubFamily g := (MulAut.conj α).toMonoidHom.comp ρ
def IsShortProduct {G : Type} [Group G] (A : Set G) (k : ℕ) (γ : G) : Prop :=
  ∃ L : List G, L.length ≤ k ∧ (∀ a ∈ L, a ∈ A) ∧ L.prod = γ
def IsSpanQuotient {G : Type} [Group G] (K c : ℕ) (lam : G → Prop) : Prop :=
  ∃ w : Fin K → G, ∀ γ, {j | lam (γ * w j)}.ncard ≤ c
def IsSubalgebraAdmissible (𝔥 : Lie g) (τ : CoordinateFamily g) : Prop := IsAdmissibleExtension 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ partner τ
def Small2 (τ : CoordinateFamily g) (Y : ℝ) : Prop :=
  ∃ (𝔫 : Lie g) (N : ℕ), 𝔫 ≠ ⊥ ∧ IsMinimalLie 𝔫 τ ∧ 𝔫 ≤ partner τ ∧ PrimePowerOrbitLocalSpec (𝔫 : Set (MatrixFamily g ℚ)) N ∧ (N : ℝ) ≤ Y
def HasSubalgebraBound {d e : Type} (c₀ : ℕ) (X : ℝ) (S : Set (ParameterFiberPair (g + g) d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, IsSmallRationalPoint Z p.1 →
  (∃ (𝔥 : Lie g) (N : ℕ), IsSubalgebraAdmissible 𝔥 (sym (blockComponent3 false p.2.1)) ∧ PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
  ∃ α : SubFamily g, Control (Real.exp ((X + Z) ^ c₀)) (imagPartMatrix (act5 α (blockComponent3 false p.2.1)))

structure ParabolicData {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (ParameterFiberPair (g + g) (Option d) e))
    (Γ : Subgroup (SubFamily (g + g))) (ρ : Bool → Γ →* SubFamily g) (X r : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → StepFiber (g + g) e) (remaining_condition : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ upperHalf, MvPolynomial.eval (upperRay r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  monoElt : ∀ i, IsUpperRayLift S r y (β i)
  all : ∀ β', IsUpperRayLift S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ upperHalf, β' u = actFiber γ (β i u)
  existsUnique_lift2 : ∀ u ∈ upperHalf, ∀ q, (upperRay r y u, q) ∈ S → ∃ β', IsUpperRayLift S r y β' ∧ β' u = q
  remaining_condition : ∀ i, 0 < remaining_condition i ∧ (remaining_condition i : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β i (u + remaining_condition i) = actFiber (T i).1 (β i u)
  wittVariables : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ IsInfinitesimallySymplectic ((ρ j (T i)).1 - 1)
  lim : ∀ i j, ρ j (T i) = 1 → ∃ b, HasTaggedMatrixLimit (fun u => blockComponent3 j (β i u).1) b
  nonvanishing_short_word : ∀ i j, SourceCodeIndex (fun u => blockComponent3 j (β i u).1) → ρ j (T i) = 1

def FinitenessStatement2 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair (g + g) (Option d) e)) (Γ : Subgroup (SubFamily (g + g)))
  (ρ : Bool → Γ →* SubFamily g), 2 ≤ X → IsHeightBounded3 X h → MvPolynomial.X none ∣ h → IsEquivariantSheetCover (complexify2 h) S Γ → IsBasedInDomain S → IsConnected S →
  IsBlockDiagonalFamily S Γ ρ → (∀ γ ∈ Γ, CongruentMod 4 γ.1 1) → IsFiniteUpToGroup X S Γ → HasSubalgebraBound c₀ X S →
  ∃ r y n β remaining_condition T, ParabolicData (complexify2 h) S Γ ρ X r y n β remaining_condition T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : TensorMatrix g ℤ) (K : ℕ) (κ : Fin n → SubFamily g),
      IsSubalgebraAdmissible 𝔥 (sym (blockComponent3 false s.2.1)) → IsCellProjection 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      Small2 (sym (blockComponent3 false s.2.1)) (X ^ c) ∨ ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∀ i,
          ((∃ b, HasTaggedMatrixLimit (fun u => blockComponent3 false (β i u).1) b ∧ HasTaggedMatrixLimit (fun u => blockComponent3 true (β i u).1) (act5 (κ i) b)) →
            blockComponent3 true s.2.1 ≠ act5 (κ i) (blockComponent3 false s.2.1) → ∀ v' : TensorMatrix g ℤ, IsSpanQuotient K c fun γ : Γ =>
              placeDividesInt l (adjointKron (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * adjointKron (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → IsSpanQuotient K c fun γ : Γ =>
            placeDividesInt l (adTensor ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * adTensor ((ρ false (γ * T i * γ⁻¹)).1 - 1)))
end Siegel2.uniformHeightOrSubspace
