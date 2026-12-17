/- Reading edition
Defines common unit translates for approach functions, reduction data describing residue
disc relations, a linear separation property of theta coordinates, and an atlas structure
with finite étale Hecke extensions.
-/

import P.PureShimura.R.ReductionModPFrameworkForThetaCoordinates
import P.PureShimura.C.ChevalleyGroupStructureStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix MvPolynomial

variable {p : ℕ} (v : Place2 p) {D : Datum2} (C : D.ThetaFamilyData)
def commonUnitTranslate (r m M : ℕ) (c : Vec2 D.n ℝ) (U : RationalSubspace D.n) : Prop := ∀ i f f', Control v C M i f → Control v C M i f' → (U = ⊤ → f' = f) →
  (∃ y ∈ D.subspaceSlice U c, LocalAlgebraicChart v C i y ∧ v.V.valuation (f y) = 1) → (∃ y ∈ D.subspaceSlice U c, LocalAlgebraicChart v C i y ∧ v.V.valuation (f' y) = 1) →
  ∃ j α, IsBoundedIsogeny D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧
    LocalAlgebraicChart v C i (translateWitt α c) ∧ v.V.valuation (f (translateWitt α c) * f' (translateWitt α c)) = 1
structure ReductionSplitData (r m : ℕ) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) (δ : SquareMatrix D.n ℚ) : Prop extends DiagonalFrameData v C r m c 𝔱 δ where
  level2 : ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ isAdaptedTripleBlock c 𝔱 U → commonUnitTranslate v C r m (3 * M) c U
  red : ∀ y y', SubFamily v C 3 0 y y' ↔ ∃ i, LocalAlgebraicChart v C i y ∧ LocalAlgebraicChart v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1
def thetaLinearSeparation : Prop := ∃ (l : Matrix (Fin (complexDimension2 D.L D.y₀ - 2)) (Fin (C.r 3)) ℂ) (ε : ℝ), 0 < ε ∧
  ∀ y ∈ D.X, ε ≤ H.thetaMonomialSum D (C.θ 3) (C.𝒯 3) y ∨ ε * ‖C.θ 3 y‖ ≤ ‖l *ᵥ C.θ 3 y‖
def schemeThetaSeparation (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → thetaLinearSeparation (S.C D)
def Stab (j : ℕ) (𝓗 : Set (SquareMatrix D.n ℚ)) : Prop := ∀ β ∈ 𝓗, IsBoundedIsogeny D D (p ^ j) β ∧ Eqv p 3 β 1 ∧ ∀ (σ : ℂ ≃+* ℂ) β' y y' y'' u u'',
  (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → C.GaloisCompatibleData σ y y' u → C.GaloisCompatibleData σ (translateWitt β y) y'' u'' → IsRationallyIntertwined u u'' β β' → β' ∈ 𝓗
variable [Fact p.Prime] (s : GradedPairingData) {l : ℕ} (H : Transfer4.WeightedLieData s.N l)
structure HeckeAtlasData (δ : SquareMatrix D.n ℚ) (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M))
    (Φ : ∀ {M} (a : GaussianRayAgreement v C s M), (a.R →+* a.R) → SquareMatrix s.N a.R) : Prop extends FrobeniusAtlasData v C s δ 𝒜 Φ where
  coordStepRel_spec : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, ThetaRatioCoordinates a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B)
    (On2 : (B →+* v.V) → Vec2 D.n ℝ → SquareMatrix D.n ℚ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
      (∀ x y E, a.On2 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ On2 x' y β) ∧
      (∀ x' y E, a.On2 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', On2 x' y β' ↔ ∃ γ ∈ D.level2 3, β' = queryKey γ.1 * β) ∧
      (∀ x' y β, On2 x' y β → ∀ l, (x' (g l) : ℂ) * (D.idx5 (ratMatrixToComplex β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (translateWitt β y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, inSomeLocalChart v C y → ∃ a ∈ 𝓕, ∃ x E, a.On2 x y E
  hFrob3 : ∀ (e : ℕ) i y, 0 < e → LocalAlgebraicChart v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.On2 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, ThetaRatioCoordinates a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  inner_frame_apply_eq_matrix_sum : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.On2 x y E → b.On2 x' y' E' →
    ∃ g ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  consequence_of_common_and_shared : thetaLinearSeparation C → ∃ π : Matrix (Fin (s.m + 1)) (Fin (C.r 3)) ℤ, (∀ y ∈ D.X, ∃ k, (¬ inSomeLocalChart v C y → k.1 + 3 ≤ s.m) ∧
          ∀ j, v.V.valuation (C.θ 3 y j) ≤ v.V.valuation ((π.map (Int.cast : ℤ → ℂ) *ᵥ C.θ 3 y) k)) ∧
    ∃ a ∈ 𝒜 3, ∃ i f, ThetaRatioCoordinates a i f ∧ IsUnit ((π.map (Int.cast : ℤ → a.R) *ᵥ f) 0) ∧
      ∀ k, a.t k * (π.map (Int.cast : ℤ → a.R) *ᵥ f) 0 = (π.map (Int.cast : ℤ → a.R) *ᵥ f) k.succ
def AdmitsGradedScheme (S : Scheme2) : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ FiniteGrowthAlgebra.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : Place2 p, (∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, ReductionSplitData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, HeckeAtlasData v (S.C D) s H δ 𝒜 Φ))

end PureShimura2.normProduct
