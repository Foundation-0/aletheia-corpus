/- Reading edition
Defines renaming-away conditions and Hecke-type sets of rational matrices, then states
that adic charts with proportional coordinate ratios admit a common refinement over a
principal congruence subgroup.
-/

import P.PureShimura.C.ChartMeetAndFiniteEtaleExtensions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : Place2 p) {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {M : ℕ}
def PreservesIntegralityOnKernel (D : Datum2) (α : SquareMatrix D.n ℚ) : Prop := ∀ x : Vec2 D.n ℂ, (∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0) → ((∀ i, x i ∈ v.V) ↔ ∀ i, (ratMatrixToComplex α *ᵥ x) i ∈ v.V)
def SchemeClass (D : Datum2) (M j : ℕ) (o : Prop) (α₀ : SquareMatrix D.n ℚ) : Set (SquareMatrix D.n ℚ) := {α | IsBoundedIsogeny D D (p ^ j) α ∧ Eqv p M α α₀ ∧ (o → PreservesIntegralityOnKernel v D α)}
variable {v} (a a' : GaussianRayAgreement v C s M)
structure BoxTagIndex (𝓗 : Set (SquareMatrix D.n ℚ)) (B : Type) [CommRing B] (ι : a.R →+* B) (ι' : a'.R →+* B) (ω : B) (ζ : v.V) (e : ℕ)
    (c : SquareMatrix s.N B) : Prop where
  fin : (ι.range ⊔ ι'.range).subtype.Finite ∧ ∃ q : ℕ, q.Coprime p ∧ ω ^ q = 1 ∧ ζ ^ q = 1
  periodPoints2 : ∀ x x' (Γ : SquareMatrix s.N ℂ), (∃ z : B →+* v.V, z ω = ζ ∧ z.comp ι = x ∧ z.comp ι' = x' ∧ Γ = c.map fun b => (z b : ℂ)) ↔
    ∃ α ∈ 𝓗, ∃ y E E', a.On2 x y E ∧ a'.On2 x' (translateWitt α y) E' ∧ (p : ℂ) ^ e • (E' * ratMatrixToComplex α) = Γ * E
  lie : isWeightTriangular c ∧ isScaledLieCompatible s ((p : B) ^ e) c
  shiftDerivation : ∀ i, ∃ (k : ℕ) (d : Derivation ℤ B B), (∀ f, d (ι f) = p ^ k * ι (a.d i f)) ∧
    (∀ f, d (ι' f) = ∑ j, ι' (a'.d j f) * d (ι' (a'.t j))) ∧ c.map d + c * ad s.L B ((p : B) ^ k • fun r => ι (a.A i r)) =
      ad s.L B (∑ j, d (ι' (a'.t j)) • fun r => ι' (a'.A j r)) * c
  alg : ∀ b, (b ∈ Set.range (ι' ∘ a'.t) ∨ ∃ i j, b = c i j) → (∃ P : Polynomial a.R, P ≠ 0 ∧ P.eval₂ ι b = 0) ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : B →+* F), IsAlgebraic (z.comp ι).range (z b)
  rowSchedule : ∀ i f, ThetaRatioCoordinates a' i f → ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (z : B →+* K), (∀ r, z (ι r) ∈ O) →
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (ι' (f l)) ≠ 0 ∧ ∀ l', z (ι' (f l')) / z (ι' (f l)) ∈ O
def HasBoxTagIndices (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ a' ∈ 𝒜 (3 * M), ∀ j o α₀,
  ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ e c, BoxTagIndex a a' (SchemeClass v D (3 * M) j o α₀) B ι ι' ω ζ e c
def constantsFactorThroughSubring {A : Type} [CommRing A] {W₀ : Subring v.V} (j : W₀ →+* A) (ξ : a.R →+* A) : Prop :=
  ∃ x y E, a.On2 x y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w : W₀, w.1 = x c ∧ ξ c = j w
def hasCommonRefinementOfProportional (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ b ∈ 𝒜 (3 * M), ∀ i f i' f', ThetaRatioCoordinates a i f →
  ThetaRatioCoordinates b i' f' → ∀ (A : Type) [CommRing A] (W₀ : Subring v.V) (j : W₀ →+* A) ξ baseHom2, IsAdicComplete (Ideal.span {(p : A)}) A →
    IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ c ∈ 𝒜 (3 * M), ∀ x y E r, c.On2 x y E → (∀ i, c.d i r = 0) → x r ∈ W₀) →
    constantsFactorThroughSubring a j ξ → constantsFactorThroughSubring b j baseHom2 → (∀ l l', ξ (f l) * baseHom2 (f' l') = ξ (f l') * baseHom2 (f' l)) → ∃ γ ∈ D.level2 3, ∃ c ∈ 𝒜 (3 * M),
      ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' (queryKey γ.1) ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = baseHom2 ∧ constantsFactorThroughSubring c j ζ

end PureShimura2.normProduct
