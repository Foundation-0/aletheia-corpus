import ZilberPink.Siegel.HeightBound.PunctureStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def LinearModFour {G V : Type} [Group G] [AddCommGroup V] (y : G → V) : Prop :=
  ∀ γ, ∃ M : V →+ V, ∀ δ, y (γ * δ) = y δ + 4 • M (y δ)
def cq {p : Type} (x : p → ℤ) : p → ℚ := fun i => x i

def EscapeFromSubvariety : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (m : ℕ) (P : MvPolynomial p ℚ),
  Submonoid.closure A = ⊤ → LinearModFour y → P.totalDegree ≤ m → (∃ γ, eval (cq (y γ)) P ≠ 0) →
    ∃ γ, Word A ((m + 1) ^ Fintype.card p) γ ∧ eval (cq (y γ)) P ≠ 0
def OrbitIrreducibility : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] (y : G → V) (Φ : Finset (V →+ ℤ)), LinearModFour y →
  (∀ φ ∈ Φ, ∃ γ, φ (y γ) ≠ 0) → ∃ γ, ∀ φ ∈ Φ, φ (y γ) ≠ 0
def OrbitGeneralPosition : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (K : ℕ),
  Submonoid.closure A = ⊤ → LinearModFour y → ∃ w : Fin K → G,
    (∀ j, Word A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧ ∀ s : Finset (Fin K),
      Fintype.card p ≤ s.card → ∀ γ, cq (y γ) ∈ Submodule.span ℚ ((fun j => cq (y (w j))) '' s)
def OrbitGeneralPositionOfParts : Prop := EscapeFromSubvariety → OrbitIrreducibility → OrbitGeneralPosition
def GramLeftInverseBound : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, cq z ∈ Submodule.span ℚ (cq '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def GeneralPositionModPrime : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → MatrixTensorSquare₂ g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → LinearModFour y → 2 ≤ B → (∀ k γ, Word A k γ → Bd (B ^ (k + 1)) (y γ)) →
  ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → ∀ φ : MatrixTensorSquare₂ g ℤ →+ MatrixTensorSquare₂ g ℤ,
    (∀ γ, DvdEntries l (φ (y γ))) ∨ Frac K c fun γ => DvdEntries l (φ (y γ))
def GeneralPositionModPrimeOfParts : Prop := OrbitGeneralPosition → GramLeftInverseBound → GeneralPositionModPrime
def AdjointTensorIdentities : Prop := ∀ g, (∀ γ δ : Sp g, AdjointTensor (γ * δ) = AdjointTensor γ * AdjointTensor δ) ∧ AdjointTensor (1 : Sp g) = 1 ∧
  (∀ γ : Sp g, Cong 4 γ.1 1 → DvdEntries 4 (AdjointTensor γ - 1)) ∧ (∀ x : Mat g ℤ, tR (adT x) = adT (toR (toQ x))) ∧
  (∀ x : Mat g ℝ, (adT x).map ofReal = adT (toC x)) ∧
  ∀ (R : Type) [CommRing R], (∀ (y z : MatrixTensorSquare₂ g R) A, app (y * z) A = app y (app z A)) ∧
    (∀ y z : MatrixTensorSquare₂ g R, (∀ A, app y A = app z A) → y = z) ∧ (∀ x A : Mat g R, app (adT x) A = x * A - A * x) ∧
    (∀ (γ : Sp g) (A : Mat g R), app ((AdjointTensor γ).map (Int.cast : ℤ → R)) A = AdR R γ A ∧
      (AdjointTensor γ).map (Int.cast : ℤ → R) * adT A = adT (AdR R γ A) * (AdjointTensor γ).map (Int.cast : ℤ → R)) ∧
    (∃ φ : Mat g R →ₗ[R] MatrixTensorSquare₂ g R, ∀ x, φ x = adT x) ∧
    (∀ x y : Mat g R, adT (x * y - y * x) = adT x * adT y - adT y * adT x) ∧
    ∀ a : Mat g R, a * a = -1 → AdTensorDifference a a * (AdTensorDifference a a ^ 2 + 4) * (AdTensorDifference a a ^ 2 + 16) = 0
def OrbitSpanShortBasis : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* Sp g) (A : Set G) (y : MatrixTensorSquare₂ g ℤ) (B : ℝ), 2 ≤ B →
  Bd B y → (∀ a ∈ A, Bd B (σ a).1 ∧ Bd B (σ a)⁻¹.1 ∧ Bd B (σ' a).1 ∧ Bd B (σ' a)⁻¹.1) →
  (∀ k γ, Word A k γ → Bd ((B ^ c) ^ (k + 1)) (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹) ∧ Bd ((B ^ c) ^ (k + 1)) (AdjointTensor (σ γ)) ∧
    Bd ((B ^ c) ^ (k + 1)) (AdjointTensor (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, Word A c (w i)) ∧
    LinearIndependent ℝ (fun i => tR (AdjointTensor (σ (w i)) * y * AdjointTensor (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      tR (AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹) ∈ realSpanTensor (Set.range fun i => AdjointTensor (σ (w i)) * y * AdjointTensor (σ' (w i))⁻¹)
def WordSpanOfParts : Prop := AdjointTensorIdentities → OrbitSpanShortBasis
def CongruentFormsTraceBound : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (θ φ : Module.End ℝ V)
  (n : ℕ) (x : Fin n → V) (N : ℝ) (G A : Matrix (Fin n) (Fin n) ℝ), (∀ u w, Q u (θ w) = Q w (θ u)) →
  (∀ u, u ≠ 0 → 0 < Q u (θ u)) → θ * φ = φ * θ → (∀ u, Q (φ u) (θ (φ u)) ≤ N * Q u (θ u)) → LinearIndependent ℝ x →
  (∀ i, θ (x i) ∈ Submodule.span ℝ (Set.range x)) → (∀ i j, G i j = Q (x i) (x j) ∧ A i j = Q (φ (x i)) (φ (x j))) →
  (∀ i, φ (x i) = 0) ∨ ((G.adjugate * A).trace ≠ 0 ∧ |(G.adjugate * A).trace| ≤ n * N * |G.det|)
def SymplecticTensorSquare (g : ℕ) (R : Type) [CommRing R] : MatrixTensorSquare₂ g R := kroneckerMap (· * ·) (J (Fin g) R) (J (Fin g) R)
def bT {R : Type} [CommRing R] (y z : MatrixTensorSquare₂ g R) : R := (y * SymplecticTensorSquare g R * zᵀ * SymplecticTensorSquare g R).trace
def thT (a : Mat g ℝ) : Module.End ℝ (MatrixTensorSquare₂ g ℝ) := 1 + (1 / 24 : ℝ) • (AdTensorDifference a a ^ 2 * (AdTensorDifference a a ^ 2 + 16))
def TensorPosDefForm : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ siegel g, ∃ H : MatrixTensorSquare₂ g ℝ, H.PosDef ∧
  (∀ y z, bT y (thT (cx τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, Bd B (cx τ) → Bd (B ^ 2) H ∧ Bd (B ^ 2) H⁻¹) ∧
  ∀ A B : Mat g ℝ, (fun p : SymplecticIndex g × SymplecticIndex g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * cx τ * B * cx τ * J (Fin g) ℝ).trace
def TensorPosDefFormOfParts : Prop := L1 → AdjointTensorIdentities → TensorPosDefForm
def TensorProjectorBound : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, Nor 𝔩 τ → IsProj 𝔩 N v → AdTensorDifference (cx τ) (cx τ) (tR v) = 0 ∧
  (∀ y, bT (y * tR v - tR v * y) (thT (cx τ) (y * tR v - tR v * y)) ≤ 4 * N ^ 2 * bT y (thT (cx τ) y)) ∧
  (∀ B, 1 ≤ B → Bd B (cx τ) → Bd (C * N * B ^ 4) v) ∧ (∀ x, AdTensorDifference x x (tR v) = 0 → x ∈ rs 𝔩.normalizer) ∧
  ∀ (α : Sp g) 𝔩', IsConjugateLieAlgebra (toQ α.1) 𝔩 𝔩' → IsProj 𝔩' N (AdjointTensor α * v * AdjointTensor α⁻¹)
def TensorProjectorBoundOfParts : Prop := L1 → L3 → L4 → L5 → AdjointTensorIdentities → TensorPosDefForm → TensorProjectorBound
def TensorCommutatorBound : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → MatrixTensorSquare₂ g ℤ) (B : ℝ), Nor 𝔩 τ → IsProj 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, Bd B (x i)) → LinearIndependent ℝ (fun i => tR (x i)) →
  Stab (AdTensorDifference (cx τ) (cx τ)) (Set.range x) → (∀ y ∈ realSpanTensor (Set.range x), y * tR v = tR v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, DvdEntries l (x i * v - v * x i)) → l ∣ m
def TensorCommutatorBoundOfParts : Prop := CongruentFormsTraceBound → TensorPosDefForm → TensorProjectorBound → TensorCommutatorBound
def CommutingComplexStructuresLimit : Prop := ∀ g, (∀ τ ∈ siegel g, ∀ τ' ∈ siegel g, cx τ * cx τ' = cx τ' * cx τ → τ = τ') ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯, Fam ρ 𝒯 → Fam ρ (closure 𝒯 ∩ {τ | ∀ j, τ j ∈ siegel g}) ∧
    ∀ i j (Λ : Set (MatrixTensorSquare₂ g ℤ)), (∀ γ, ∀ y ∈ Λ, AdjointTensor (ρ j γ) * y * AdjointTensor (ρ i γ)⁻¹ ∈ Λ) → ∀ τ ∈ 𝒯, ∀ y ∈ Λ,
      AdTensorDifference (cx (τ j)) (cx (τ i)) (tR y) ∈ realSpanTensor Λ → ∀ γ, AdTensorDifference (cx (τ j)) (cx (τ i)) (tR (AdjointTensor (ρ j γ) * y * AdjointTensor (ρ i γ)⁻¹)) ∈ realSpanTensor Λ
def CommutingStructuresOfParts : Prop := L1 → L2 → AdjointTensorIdentities → CommutingComplexStructuresLimit
def Core {G : Type} [Group G] (σ : G →* Sp g) (𝔥 : Lie g) (τ : Pt g) : Prop :=
  ∃ x : Mat g ℝ, IsSymplecticLie x ∧ (∀ γ, AdR ℝ (σ γ) x ∈ rs 𝔥.normalizer) ∧ x * cx τ ≠ cx τ * x
def GeneratorsBounded {G : Type} [Group G] (σ : G →* Sp g) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, Bd B (σ a).1 ∧ Bd B (σ a)⁻¹.1
def R1 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, Fam ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, GeneratorsBounded (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, Nor 𝔥 (s false) →
  IsProj 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : MatrixTensorSquare₂ g ℤ), (∀ γ, DvdEntries l (AdjointTensor (ρ true γ * (ρ false γ)⁻¹) * v - v' * AdjointTensor (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def R1_of : Prop := L1 → AdjointTensorIdentities → OrbitSpanShortBasis → TensorProjectorBound → TensorCommutatorBound → CommutingComplexStructuresLimit → R1
def R2 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  Fam ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → GeneratorsBounded (ρ false) A B → Bd B (adT ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → IsSymplecticLie ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, Nor 𝔥 (s false) →
  IsProj 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, DvdEntries l (adT ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * adT ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def R2_of : Prop := L1 → AdjointTensorIdentities → OrbitSpanShortBasis → TensorProjectorBound → TensorCommutatorBound → R2
def NormaliserIdealBound : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 𝔥 𝔥' (N : ℕ), Fam ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, Adm' 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → Adm' 𝔥' (τ false) → Den (𝔥' : Set (Mat g ℚ)) N →
  Nor 𝔥' (s false) → Small (s false) ((N + 2) ^ c)
def NormaliserIdealBoundOfParts : Prop := L1 → L2 → L3 → L4 → L5 → L9 → TightHullExists → SpecialDomainsAdmissible → LieTransportOfStructure → IdealDenominatorBound → NormaliserIdealBound
end SiegelZilberPink.SiegelHeightBound
