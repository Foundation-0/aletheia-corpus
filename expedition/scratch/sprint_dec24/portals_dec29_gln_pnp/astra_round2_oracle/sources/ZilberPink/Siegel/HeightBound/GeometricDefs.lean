import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.AxSchanuel.Statements.Part02
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def Bd {m n R : Type} [Norm R] (B : ℝ) (A : Matrix m n R) : Prop := ∀ i j, ‖A i j‖ ≤ B
def Eqv (κ : ℝ) (τ τ' : Pt g) : Prop := ∀ x : SymplecticIndex g → ℝ,
  x ⬝ᵥ qf τ' *ᵥ x ≤ κ * (x ⬝ᵥ qf τ *ᵥ x) ∧ x ⬝ᵥ qf τ *ᵥ x ≤ κ * (x ⬝ᵥ qf τ' *ᵥ x)

structure El (g : ℕ) where
  c : ℂ
  R : ℝ
  β : ℂ → SymmetricCoordinateSpace g
def El.ok (a : El g) : Prop :=
  0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) (HS g)
def El.map {g' : ℕ} (f : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g') (a : El g) : El g' := ⟨a.c, a.R, f ∘ a.β⟩
def Adj (a b : El g) : Prop := a.ok ∧ b.ok ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def Steps {X : Type} (r : X → X → Prop) (k : ℕ) (a b : X) : Prop :=
  ∃ x : ℕ → X, x 0 = a ∧ x k = b ∧ ∀ i < k, r (x i) (x (i + 1))
def IsShortStepOff (P : Set ℂ) (s t : ℂ) : Prop := s ∉ P ∧ t ∉ P ∧ ‖s - t‖ ≤ min (infDist s P) (infDist t P) / 10
def thick (P : Set ℂ) (ρ : ℝ) : Set ℂ := {t | ‖t‖ ≤ 2 / ρ ∧ ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖}
def IsSeparatedBounded (P : Set ℂ) (ρ : ℝ) : Prop := 0 < ρ ∧ ρ ≤ 1 ∧ (∀ p ∈ P, ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1 / ρ) ∧
  ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ρ ≤ ‖p - p'‖
section
variable {d Φ : Type}
def zer (h : MvPolynomial d ℂ) (b o : d → ℂ) : Set ℂ := {t | MvPolynomial.eval (b + t • o) h = 0}
def partOverLine (S : Set ((d → ℂ) × Φ)) (b o : d → ℂ) (A : Set ℂ) : Set (ℂ × Φ) :=
  {x | x.1 ∈ A ∧ (b + x.1 • o, x.2) ∈ S}
def Most (h : MvPolynomial d ℂ) (b o : d → ℂ) : Prop := ∀ o', (zer h b o').ncard ≤ (zer h b o).ncard
def Cv [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)) : Prop :=
  (∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0) ∧
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def Size (X : ℝ) (h : MvPolynomial d ℤ) : Prop :=
  (h.totalDegree : ℝ) ≤ X ∧ ∑ m ∈ h.support, |(h.coeff m : ℝ)| ≤ Real.exp X
def intPolynomialToComplex (h : MvPolynomial d ℤ) : MvPolynomial d ℂ := MvPolynomial.map (Int.castRingHom ℂ) h
def RatPt (Z : ℝ) (w : d → ℂ) : Prop := ∃ (q : ℕ) (a : d → ℤ), 0 < q ∧ (q : ℝ) ≤ Real.exp Z ∧
  ∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ w i = (a i : ℂ) / q
def ray (r : ℝ) (y : d → ℂ) (u : ℂ) : Option d → ℂ := fun i => i.elim (r * ex u) y
end
abbrev InSiegelHalfSpace {d e : Type} (S : Set (Tot g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ HS g
def FibreOrbitsLe {d e : Type} (X : ℝ) (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)) : Prop :=
  ∀ w, ∃ T : Finset (Fib g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧
    ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, actF γ q ∈ T
def Branch {d e : Type} [Fintype e] (S : Set (Tot g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → Fib g e) : Prop :=
  AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ ∧ ∀ u ∈ UpperHalfPlaneSet₃, (ray r y u, β u) ∈ S
def Lim (β : ℂ → SymmetricCoordinateSpace g) (b : SymmetricCoordinateSpace g) : Prop := b ∈ HS g ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def Rec (β : ℂ → SymmetricCoordinateSpace g) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : Sp g, Bd B (SiegelComplexStructureOfCoords (actV γ (β (y * I))))

def e2 (g : ℕ) : NN (g + g) ≃ NN g ⊕ NN g :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
def doublingMatrix {R : Type} [Zero R] (a : Bool → Mat g R) : Mat (g + g) R :=
  (fromBlocks (a false) 0 0 (a true)).submatrix (e2 g) (e2 g)
def doublingVector (v : Bool → SymmetricCoordinateSpace g) : SymmetricCoordinateSpace (g + g) :=
  upperTriangleCoords ((fromBlocks (sym (v false)) 0 0 (sym (v true))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
def emb (j : Bool) (i : Fin g) : Fin (g + g) := finSumFinEquiv (cond j (Sum.inr i) (Sum.inl i))
def prV (j : Bool) (v : SymmetricCoordinateSpace (g + g)) : SymmetricCoordinateSpace g := upperTriangleCoords ((sym v).submatrix (emb j) (emb j))
def Blk {d e : Type} (S : Set (Tot (g + g) d e)) (Γ : Subgroup (Sp (g + g))) (ρ : Bool → Γ →* Sp g) : Prop :=
  (∀ p ∈ S, ∃ v, p.2.1 = doublingVector v) ∧ ∀ γ : Γ, γ.1.1 = doublingMatrix fun j => (ρ j γ).1

def AdjointTensor (γ : Sp g) : MatrixTensorSquare₂ g ℤ := kroneckerMap (· * ·) γ.1 (γ⁻¹).1ᵀ
def adT {R : Type} [CommRing R] (a : Mat g R) : MatrixTensorSquare₂ g R :=
  kroneckerMap (· * ·) a 1 - kroneckerMap (· * ·) 1 aᵀ
def tR (y : MatrixTensorSquare₂ g ℤ) : MatrixTensorSquare₂ g ℝ := y.map (Int.cast : ℤ → ℝ)
def realSpanTensor (Λ : Set (MatrixTensorSquare₂ g ℤ)) : Submodule ℝ (MatrixTensorSquare₂ g ℝ) := Submodule.span ℝ (tR '' Λ)
def AdTensorDifference {R : Type} [CommRing R] (a b : Mat g R) : Module.End R (MatrixTensorSquare₂ g R) :=
  LinearMap.mulLeft R (adT a) - LinearMap.mulRight R (adT b)
def Stab (D : Module.End ℝ (MatrixTensorSquare₂ g ℝ)) (Λ : Set (MatrixTensorSquare₂ g ℤ)) : Prop := ∀ y ∈ realSpanTensor Λ, D y ∈ realSpanTensor Λ
def DvdEntries {m n : Type} (l : ℕ) (y : Matrix m n ℤ) : Prop := ∀ a b, (l : ℤ) ∣ y a b

structure Fam {G : Type} [Group G] (ρ : Bool → G →* Sp g) (𝒯 : Set (Bool → Pt g)) : Prop where
  mem : ∀ τ ∈ 𝒯, ∀ j, τ j ∈ siegel g
  stab : ∀ γ, ∀ τ ∈ 𝒯, (fun j => act (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, Cong 4 (ρ j γ).1 1
  key : ∀ i j (Λ : Set (MatrixTensorSquare₂ g ℤ)), (∀ γ, ∀ y ∈ Λ, AdjointTensor (ρ j γ) * y * AdjointTensor (ρ i γ)⁻¹ ∈ Λ) →
    ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (AdTensorDifference (cx (τ j) - cx (τ' j)) (cx (τ i) - cx (τ' i))) Λ
  split : ∀ j, ∃ Z : Mat g ℝ, (∀ γ, AdR ℝ (ρ j γ) Z = Z) ∧ ∀ U : Submodule ℝ (Mat g ℝ),
    (∀ γ, ∀ x ∈ U, AdR ℝ (ρ j γ) x ∈ U) → ∀ τ ∈ 𝒯, Normal (cx (τ j) - Z) U
def conjugateHom₂ {G : Type} [Group G] (α : Sp g) (ρ : G →* Sp g) : G →* Sp g := (MulAut.conj α).toMonoidHom.comp ρ
def Word {G : Type} [Group G] (A : Set G) (k : ℕ) (γ : G) : Prop :=
  ∃ L : List G, L.length ≤ k ∧ (∀ a ∈ L, a ∈ A) ∧ L.prod = γ
def Frac {G : Type} [Group G] (K c : ℕ) (lam : G → Prop) : Prop :=
  ∃ w : Fin K → G, ∀ γ, {j | lam (γ * w j)}.ncard ≤ c
def Adm' (𝔥 : Lie g) (τ : Pt g) : Prop := Adm 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ mt τ
def Small (τ : Pt g) (Y : ℝ) : Prop :=
  ∃ (𝔫 : Lie g) (N : ℕ), 𝔫 ≠ ⊥ ∧ Tight 𝔫 τ ∧ 𝔫 ≤ mt τ ∧ Den (𝔫 : Set (Mat g ℚ)) N ∧ (N : ℝ) ≤ Y
def Ari {d e : Type} (c₀ : ℕ) (X : ℝ) (S : Set (Tot (g + g) d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, RatPt Z p.1 →
  (∃ (𝔥 : Lie g) (N : ℕ), Adm' 𝔥 (sym (prV false p.2.1)) ∧ Den (𝔥 : Set (Mat g ℚ)) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
  ∃ α : Sp g, Bd (Real.exp ((X + Z) ^ c₀)) (SiegelComplexStructureOfCoords (actV α (prV false p.2.1)))

structure PunctureBranches {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (Tot (g + g) (Option d) e))
    (Γ : Subgroup (Sp (g + g))) (ρ : Bool → Γ →* Sp g) (X r : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → Fib (g + g) e) (per : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ UpperHalfPlaneSet₃, MvPolynomial.eval (ray r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  br : ∀ i, Branch S r y (β i)
  all : ∀ β', Branch S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ UpperHalfPlaneSet₃, β' u = actF γ (β i u)
  thr : ∀ u ∈ UpperHalfPlaneSet₃, ∀ q, (ray r y u, q) ∈ S → ∃ β', Branch S r y β' ∧ β' u = q
  per : ∀ i, 0 < per i ∧ (per i : ℝ) ≤ X ∧ ∀ u ∈ UpperHalfPlaneSet₃, β i (u + per i) = actF (T i).1 (β i u)
  uni : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ IsSymplecticLie ((ρ j (T i)).1 - 1)
  lim : ∀ i j, ρ j (T i) = 1 → ∃ b, Lim (fun u => prV j (β i u).1) b
  esc : ∀ i j, Rec (fun u => prV j (β i u).1) → ρ j (T i) = 1

def SmallIdealOrFewTranslates : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (Tot (g + g) (Option d) e)) (Γ : Subgroup (Sp (g + g)))
  (ρ : Bool → Γ →* Sp g), 2 ≤ X → Size X h → MvPolynomial.X none ∣ h → IsCov (intPolynomialToComplex h) S Γ → InSiegelHalfSpace S → IsConnected S →
  Blk S Γ ρ → (∀ γ ∈ Γ, Cong 4 γ.1 1) → FibreOrbitsLe X S Γ → Ari c₀ X S →
  ∃ r y n β per T, PunctureBranches (intPolynomialToComplex h) S Γ ρ X r y n β per T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : MatrixTensorSquare₂ g ℤ) (K : ℕ) (κ : Fin n → Sp g),
      Adm' 𝔥 (sym (prV false s.2.1)) → IsProj 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      Small (sym (prV false s.2.1)) (X ^ c) ∨ ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → ∀ i,
          ((∃ b, Lim (fun u => prV false (β i u).1) b ∧ Lim (fun u => prV true (β i u).1) (actV (κ i) b)) →
            prV true s.2.1 ≠ actV (κ i) (prV false s.2.1) → ∀ v' : MatrixTensorSquare₂ g ℤ, Frac K c fun γ : Γ =>
              DvdEntries l (AdjointTensor (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * AdjointTensor (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → Frac K c fun γ : Γ =>
            DvdEntries l (adT ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * adT ((ρ false (γ * T i * γ⁻¹)).1 - 1)))
end SiegelZilberPink.SiegelHeightBound
