/- Reading edition
Defines bounded stage indices, associated tower coordinates and Witt polynomial
identities, proves finiteness of bounded stages, and formulates reduction and local height
estimates.
-/

import P.ExplicitBounds.W.WittVectorAuxiliaryPolynomialSetup
import P.ExplicitBounds.W.WittRelationsAndHeightCriteria

section

noncomputable section

namespace ArithBounds.PeriodBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module _root_.StatementData Height

structure TowerIndex (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev TowerConstants2 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace TowerIndex

variable {γ Φ B : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B) (κ : TowerIndex Φ B s)

def expTower {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstants2 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def evalFrameMonomial (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.twistedBlock κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def IsAdmissible5 (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨
  (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨ (κ.ε = 1 ∧ κ.N = W))

def CoordDual (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s =>
        n) (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : TowerConstants2 Φ s => n) :
    Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S) (Θ : WittVector p S)
    (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ),
    let c' := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)
    IsUnit (evalParamsAndVars c' T 𝓜.dl) → evalAtRoot c' T Θ 𝓜.W = 0 →
    (∀ f, evalParamsAndVars c' T 𝓜.dl * v f = evalAtRoot c' T Θ (𝓜.el f)) →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ T Q =
      (κ.evalFrameMonomial 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _
          (κ.expTower 𝓜 v u) R

theorem finite_bounded_stage_indices (Φ B : Type) [Finite Φ] [Finite B] (s l c W A : ℕ) :
    {κ : TowerIndex Φ B s | κ.IsAdmissible5 l c W A}.Finite := by
  let g : TowerIndex Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp_all [g]
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine (Set.finite_univ.prod <| Set.finite_univ.prod <| Set.finite_univ.prod <|
    (Set.Finite.pi' fun _ => Set.finite_Icc (-(A : ℤ)) A).prod <|
      (Set.finite_Iic 1).prod (Set.finite_Iic W)).subset ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨trivial, trivial, trivial, fun i => abs_le.mp ?_, ?_, ?_⟩
  · exact Int.abs_eq_natAbs (κ.e i) ▸ Int.ofNat_le.mpr (he i)
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end TowerIndex

def IsUniversalProjectiveLineAction {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜]
    (𝓜 : Construction6.FrameSpecialization γ s Φ B) (c : γ → Λ)
    (M : Construction6.ProjectiveLineAction Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.scaledJacobian β = M.gen (𝓜.twistedBlock β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (evalParamsAndVars (τ ∘ c) T 𝓜.dl) → evalAtRoot (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, evalParamsAndVars (τ ∘ c) T 𝓜.dl * v f = evalAtRoot (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def HasCommonBoundedCoordinateDual {γ Φ B : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (𝒞 : Set (TowerIndex Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p),
    vanishesOnIdeal I c →
    ∃ Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ weightAtMost p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ weightAtMost p _ _ 1 k ∧ κ.CoordDual 𝓜 l D p n c Q R

def WittCoordinateDualLifting : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)), satisfiesFrameIdentities 𝓜 I → ∀ (p : ℕ) [Fact p.Prime]
  (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), vanishesOnIdeal I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) 𝒜] (g ρ : ℕ)
    (M : Construction6.ProjectiveLineAction (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) 𝒜 s g ρ Φ B),
        IsUniversalProjectiveLineAction 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s => m + 1) (κ : TowerIndex Φ B s),
    M.HasWeightedReduction p (PrimeCoordinates.PrimeFieldClosure p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e
      κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ weightAtMost p _ _ 1 (D + k : ℕ) ∧ κ.CoordDual 𝓜 l D p (m + 1) c Q R

def AuxiliaryLocalSumLowerBound : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : Construction6.FrameSpecialization γ s Φ B) (l D c W A : ℕ),
  0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
  (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → TowerIndex Φ B s)
      (b' : FinitePlace F → TowerIndex Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).IsAdmissible5 l c W A ∧ ∀ i, w ((a' w).expTower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).IsAdmissible5 l c W A ∧ ∀ i, w ((b' w).expTower 𝓜 v u i) ≤ 1) ∧
      l * ArithmeticCore.V.localHeightSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b -
          (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        negativeLocalLogSum (fun κ : TowerIndex Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a' b'

end ArithBounds.PeriodBounds
