/- Reading edition
Defines conditions giving finite étale extensions of adic charts with
congruence-compatible conjugation matrices, a structure adding common refinements of
charts, and the corresponding existence statement under polynomial splitting.
-/

import P.PureShimura.R.ReductionAndHeckeAtlasData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : Place2 p} {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {M : ℕ} (a : GaussianRayAgreement v C s M) (b : GaussianRayAgreement v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (On2 : (B →+* v.V) → Vec2 D.n ℝ → SquareMatrix D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def LocalPowers (k e : ℕ) (i : Fin (C.r 3)) (𝓗 : Set (SquareMatrix D.n ℚ)) : Prop :=
  ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
    (∀ x y E, a.On2 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ On2 x' y β) ∧
    (∀ x' y E, a.On2 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', On2 x' y β' ↔ ∃ γ ∈ D.level2 3, β' = queryKey γ.1 * β) ∧
    (∀ x' y β, On2 x' y β → ∀ l, (x' (g l) : ℂ) * (D.idx5 (ratMatrixToComplex β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (translateWitt β y) l) ∧
    ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
def EntrywiseCongrMod (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → SquareMatrix s.N b.R),
  (∀ x' ψ y β E E', On2 x' y β → a.On2 (x'.comp ι) y E → b.On2 ψ (translateWitt β y) E' →
    ((p : ℂ) ^ e) • (E' * ratMatrixToComplex β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → isWeightTriangular c ∧ isScaledLieCompatible s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
variable (v C s) {l : ℕ} (H : Transfer4.WeightedLieData s.N l)
structure ChartMeetExtensionData (δ : SquareMatrix D.n ℚ) (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M))
    (Φ : ∀ {M} (a : GaussianRayAgreement v C s M), (a.R →+* a.R) → SquareMatrix s.N a.R) : Prop extends HeckeAtlasData v C s H δ 𝒜 Φ where
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.On2 x y E → b.On2 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.On2 x'' y E''
  existsBaseChange : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, ThetaRatioCoordinates a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ On2 e g, LocalPowers a ι On2 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', ThetaRatioCoordinates b i' f' → EntrywiseCongrMod a b ι On2 g i' f'
def splitPrimeChartMeetStatement (S : Scheme2) : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ FiniteGrowthAlgebra.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : Place2 p, (∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, ReductionSplitData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, ChartMeetExtensionData v (S.C D) s H δ 𝒜 Φ))

end PureShimura2.normProduct
