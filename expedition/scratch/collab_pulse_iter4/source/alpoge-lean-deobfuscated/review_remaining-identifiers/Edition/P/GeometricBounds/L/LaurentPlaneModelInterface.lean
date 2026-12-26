/- Reading edition
States the interface for curves given as Laurent-series subalgebras of ℂ⸨X⸩ with a genus
gap, covering normalization, polynomial bases, plane equations, discriminants and fibers,
plus the implications that chain these facts together.
-/

import P.GeometricBounds.A.AnalyticFiltrationModelsAndTowerData
import P.GeometricBounds.D.DegenerationToMonodromyTower
import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

section
variable {k d : ℕ}

def residualTerm {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : BelowDiagonalPairs k → R) (φ f : S) : S :=
  f ^ k - φ ^ (k + 1) + ∑ p : BelowDiagonalPairs k, c p • (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ))

def HasGapCount (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) : Prop :=
  (∀ y ∈ A, y.order ≤ 0) ∧ {j : ℕ | ∀ y ∈ A, y.order ≠ -j}.encard = γ

def IsNormalization (A B : Subalgebra ℂ ℂ⸨X⸩) : Prop := ∀ y, y ∈ B ↔ IsIntegral A y ∧ ∃ a ∈ A, a ≠ 0 ∧ a * y ∈ A

variable {A : Subalgebra ℂ ℂ⸨X⸩}

def IsPolyBasis (φ : A) (b : Fin k → A) : Prop := ∀ y, ∃! q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a

def algHomFiber (φ : A) (T : ℂ) : Set (A →ₐ[ℂ] ℂ) := {x | x φ = T}

def traceGramDet (φ : A) (h : Fin k → A) (T : ℂ) : ℂ := (Matrix.of fun a a' => ∑ᶠ x ∈ algHomFiber φ T, x (h a) * x (h a')).det

def DetectsGeometricGoodReduction (k : ℕ) (φ : A) (D : ℂ[X]) : Prop := ∃ (b : Fin k → A) (c : ℂ), IsPolyBasis φ b ∧ c ≠ 0 ∧
  ∀ᶠ T in cofinite, traceGramDet φ b T = c * D.eval T

def IsPlaneModel2 (φ f : A) (u : WeightedPlaneAndMonicCoefficients k d) : Prop :=
  IsMonicPole k φ.1 ∧ IsMonicPole (k + 1) f.1 ∧ residualTerm u.1 φ f = 0 ∧ DetectsGeometricGoodReduction k φ (monicPolyOfCoeffs u.2)

def shift {R : Type} [CommRing R] {g : ℕ} (C : SaturatedFiltration R g) (k : ℕ) (a : Fin k → R) : R⸨X⸩ := C.f k + ∑ j, a j • C.f j

end

def StandardFiltrationSpan : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] (C : SaturatedFiltration R g), C.IsStandard →
  (∀ y, y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f)) ∧
  (∀ y ∈ C.ring, ∀ m : ℕ, (∀ n < -(m : ℤ), y.coeff n = 0) → y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) ∧
  (∀ (j : ℕ) (n : ℤ), n < -(j : ℤ) → n ≤ -(2 * g : ℕ) → (C.f j).coeff n = 0) ∧
  (∀ k ≥ 2 * g, ∀ y, (y ∈ C.ring ∧ IsMonicPole k y) ↔ ∃ a, y = shift C k a) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).IsStandard ∧ ∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring

def GenusGapProperties : Prop := (∀ (g : ℕ) (C : SaturatedFiltration ℂ g), C.IsStandard → HasGapCount C.ring g) ∧ ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ),
  HasGapCount A γ → (∀ j ≥ 2 * γ, ∃ y ∈ A, IsMonicPole j y) ∧
  (γ = 0 → ∃ T, IsMonicPole 1 T ∧ A = Algebra.adjoin ℂ {T}) ∧
  (∀ A' ≤ A, ∀ δ : ℕ, Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ →
    HasGapCount A' (γ + δ) ∧ ∀ y ∈ A, ∃ y' ∈ A', ∀ n : ℤ, n ≤ -(2 * (γ + δ) : ℕ) → (y - y').coeff n = 0) ∧
  ∃ B γ', IsNormalization A B ∧ A ≤ B ∧ HasGapCount B γ' ∧ IsIntegrallyClosed B ∧ (IsIntegrallyClosed A ↔ B = A)

def PlaneEquationFacts : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), HasGapCount A γ → 0 < k → IsMonicPole k φ.1 →
  IsMonicPole (k + 1) f.1 → (∃ b : Fin k → A, IsPolyBasis φ b) ∧ (∃! c : BelowDiagonalPairs k → ℂ, residualTerm c φ f = 0) ∧
  (∀ T, (algHomFiber φ T).Finite) ∧ ∀ (d : ℕ) (u : WeightedPlaneAndMonicCoefficients k d), residualTerm u.1 φ f = 0 → (∀ᶠ T in cofinite, (u.F T).Separable) ∧
    ∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k ∧ ((u.F T).Separable → BijOn (fun x => x f) (algHomFiber φ T) ((u.F T).rootSet ℂ))

def DiscriminantFacts : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), HasGapCount A γ → 0 < k → IsMonicPole k φ.1 →
  IsMonicPole (k + 1) f.1 → (∃! D : ℂ[X], D.Monic ∧ DetectsGeometricGoodReduction k φ D) ∧
  (∀ (b h : Fin k → A) (M : Matrix (Fin k) (Fin k) ℂ[X]) (T : ℂ), (∀ a, h a = ∑ a', aeval φ (M a a') * b a') →
    traceGramDet φ h T = M.det.eval T ^ 2 * traceGramDet φ b T) ∧
  (∀ D (b : Fin k → A), DetectsGeometricGoodReduction k φ D → IsPolyBasis φ b → ∃ c ≠ (0 : ℂ), ∀ T, (algHomFiber φ T).ncard = k → traceGramDet φ b T = c * D.eval T) ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ' : ℕ) (i : A ≤ B) (D D' : ℂ[X]), HasGapCount B γ' → D.Monic → D'.Monic → DetectsGeometricGoodReduction k φ D →
    DetectsGeometricGoodReduction k (Subalgebra.inclusion i φ) D' → ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧
      ∀ y ∈ B, aeval φ.1 η * y ∈ A

def NormPolynomialExists : Prop := ∀ (g k : ℕ) (R : Type) [CommRing R] (C : SaturatedFiltration R g) (φ : R⸨X⸩), C.IsStandard → 0 < k → φ ∈ C.ring →
  IsMonicPole k φ → ∃ χ : R[X], χ.Monic ∧ (∀ y ∈ C.ring, ∃ q : Fin k → R[X],
    aeval φ χ * y = ∑ a, aeval φ (q a) * C.f (2 * g + a)) ∧ ∀ (ρ : R →+* ℂ) (φ' : (C.map ρ).ring)
      (b : Fin k → (C.map ρ).ring) (M : Matrix (Fin k) (Fin k) ℂ[X]), φ'.1 = φ.map ρ → IsPolyBasis φ' b →
      (∀ a : Fin k, (C.map ρ).f (2 * g + a) = ∑ a', aeval φ'.1 (M a a') * (b a').1) →
        (χ.map ρ).natDegree = g ∧ ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * χ.map ρ

def GramDetPolynomialExists : Prop := ∀ k m : ℕ, 0 < k → ∃ c ≠ (0 : ℤ), ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ f : A) (h : Fin k → A),
  HasGapCount A γ → IsMonicPole k φ.1 → IsMonicPole (k + 1) f.1 → (∀ a : Fin k, IsMonicPole (m + a) (h a).1) → ∃ D : ℂ[X], D.Monic ∧
    D.natDegree + 1 = 2 * m + k ∧ ∀ T, (algHomFiber φ T).ncard = k → traceGramDet φ h T = c * D.eval T

def UniformPlanePresentation : Prop := ∀ g k d : ℕ, 0 < k → d + 1 = 2 * g + k → ∃ c ≠ (0 : ℤ), ∀ (R : Type) [CommRing R] (C : SaturatedFiltration R g)
  (φ f : R⸨X⸩), C.IsStandard → φ ∈ C.ring → f ∈ C.ring → IsMonicPole k φ → IsMonicPole (k + 1) f → ∃ (e : BelowDiagonalPairs k → R) (D : R[X]),
    ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring), φ'.1 = φ.map ρ → f'.1 = f.map ρ → ∃ u : WeightedPlaneAndMonicCoefficients k d, IsPlaneModel2 φ' f' u ∧
      u.1 = ρ ∘ e ∧ D.map ρ = Polynomial.C (c : ℂ) * monicPolyOfCoeffs u.2

def GramInterpolationFormula : Prop := ∀ g k d : ℕ, 0 < k → ∃ c ≠ (0 : ℂ), ∀ (R : Type) [CommRing R] (C : SaturatedFiltration R g) (φ f : R⸨X⸩)
  (h : Fin k → R⸨X⸩), C.IsStandard → φ ∈ C.ring → f ∈ C.ring → IsMonicPole k φ → IsMonicPole (k + 1) f → (∀ a, h a ∈ C.ring) →
  ∃ (I E : R[X]) (P : Fin k → Fin k → R[X]), ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring) (h' : Fin k → (C.map ρ).ring)
    (u : WeightedPlaneAndMonicCoefficients k d), φ'.1 = φ.map ρ → f'.1 = f.map ρ → (∀ a, (h' a).1 = (h a).map ρ) → IsPlaneModel2 φ' f' u → ∀ T,
      (u.F T).Separable → traceGramDet φ' h' T = (monicPolyOfCoeffs u.2).eval T * (c * I.eval₂ ρ T) ^ 2 ∧ E.eval₂ ρ T ≠ 0 ∧
        ∀ x ∈ algHomFiber φ' T, ∀ a, E.eval₂ ρ T * x (h' a) = ∑ i, (P a i).eval₂ ρ T * x f' ^ (i : ℕ)

def WeightedCopyFamily : Prop := ∀ (g : ℕ) (P : Type) [Nonempty P] (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → SaturatedFiltration ℂ g),
  (∀ p, (C p).IsStandard ∧ (C p).order_nonpos_and_gap_encard_eq = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → ∃ C₀ : SaturatedFiltration S g, C₀.IsStandard ∧
    ∀ p, C₀.map ((Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom) = C p

def FamilyPresentationRegular : Prop := ∀ (g k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → SaturatedFiltration ℂ g)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (C p).IsStandard ∧ (C p).order_nonpos_and_gap_encard_eq = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ u : P → WeightedPlaneAndMonicCoefficients k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
    (fun p => (monicPolyOfCoeffs (u p).2).discr) ∈ S ∧ ∀ p (φ f : (C p).ring), φ.1 = shift (C p) k (a p) →
      f.1 = shift (C p) (k + 1) (a' p) → ∀ v, IsPlaneModel2 φ f v ↔ v = u p

def ScalingCompatible : Prop := ∀ (k d : ℕ) (κ : ℂ) (u : WeightedPlaneAndMonicCoefficients k d), κ ≠ 0 → 0 < k →
  ((monicPolyOfCoeffs (u.scale_transfer_props κ).2).Separable ↔ (monicPolyOfCoeffs u.2).Separable) ∧ ((u.scale_transfer_props κ).MatchedGenerated ↔ u.MatchedGenerated) ∧
  ∀ (A A' : Subalgebra ℂ ℂ⸨X⸩) (Φ : A ≃ₐ[ℂ] A') (φ f : A) (φ' f' : A'), IsMonicPole k φ.1 → IsMonicPole (k + 1) f.1 →
    Φ φ = κ ^ k • φ' → Φ f = κ ^ (k + 1) • f' → IsPlaneModel2 φ' f' u → IsPlaneModel2 φ f (u.scale_transfer_props κ)

def planeCurvePropagation {k d : ℕ} (u : WeightedPlaneAndMonicCoefficients k d) (Δ : MvPolynomial (Fin 1) ℂ) : BranchedDomain (ℂ × ℂ) 1 := ⟨u.separableRootLocus univ, fun z _ => z.1, Δ⟩

def RegularFunctionsOnCurve : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : WeightedPlaneAndMonicCoefficients k d), HasGapCount B γ → 0 < k →
  IsMonicPole k φ.1 → IsMonicPole (k + 1) f.1 → residualTerm u.1 φ f = 0 → IsIntegrallyClosed B →
  ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), (planeCurvePropagation u Δ).IsFiniteCover ∧ (planeCurvePropagation u Δ).indexWeight = k ∧
    (∀ z ∈ u.separableRootLocus univ, x z φ = z.1 ∧ x z f = z.2) ∧ (∀ y, (∀ z ∈ u.separableRootLocus univ, x z y = 0) → y = 0) ∧
    ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.separableRootLocus univ, h z = x z y) ↔
      (planeCurvePropagation u Δ).IsRegularFunction h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.separableRootLocus (ball β r), ‖h z‖ ≤ M

def LocalBranchSeparation : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : WeightedPlaneAndMonicCoefficients k d) (D : ℂ[X]) (β : ℂ), HasGapCount B γ →
  0 < k → IsMonicPole k φ.1 → IsMonicPole (k + 1) f.1 → residualTerm u.1 φ f = 0 → IsIntegrallyClosed B → DetectsGeometricGoodReduction k φ D →
  u.HasLocalBranchCount β (algHomFiber φ β).ncard ∧ D.rootMultiplicity β + (algHomFiber φ β).ncard = k ∧ ∀ x ∈ algHomFiber φ β, ∀ x' ∈ algHomFiber φ β, x ≠ x' →
    ∀ (h : Fin k → B), ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.separableRootLocus (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.separableRootLocus (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - x (h a)‖ < ε ∧ ‖w' (h a) - x' (h a)‖ < ε

def MatchedIffNormal : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : A) (u : WeightedPlaneAndMonicCoefficients k d), HasGapCount A γ → 0 < k →
  IsPlaneModel2 φ f u → (u.MatchedGenerated ↔ IsIntegrallyClosed A) ∧ ((monicPolyOfCoeffs u.2).Separable → u.Good) ∧
    (IsIntegrallyClosed A → (∀ β, k ≤ (algHomFiber φ β).ncard + 1) → u.Good)

def TranscendenceAvoidance : Prop := ∀ (ι V : Type) [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V) (K₀ : Subfield ℂ)
  (K₁ : IntermediateField K₀ ℂ) (W : Set V) (s : Finset ι) (i₀ : ι) (a : s → ℂ) (c : ℕ), AlgebraicIndependent K₀ a →
  (∀ w ∈ W, ∀ i, e.repr w i ∈ K₁) → Algebra.trdeg K₀ K₁ < c → c ≤ Module.rank ℂ (V ⧸ Submodule.span ℂ W) →
  Submodule.span ℂ W ⊔ Submodule.span ℂ (e '' s) = ⊤ → e i₀ + ∑ i : s, a i • e i ∉ Submodule.span ℂ W

def DegenerateFiberShape : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A) (β : ℂ), IsPolyBasis φ b →
  IsIntegrallyClosed A → (∀ x x' : A →ₐ[ℂ] ℂ, Module.rank ℂ (A ⧸ RingHom.ker x ^ 3) = 3 ∧
    Module.rank ℂ (A ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = 4) ∧ ((algHomFiber φ β).ncard + 1 < k → ∃ x x' : A →ₐ[ℂ] ℂ,
      φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 3 ∨ φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2)

def MildFiberParameterExists : Prop := ∀ (g k : ℕ) (C : SaturatedFiltration ℂ g), C.IsStandard → IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k →
  ∃ φ : C.ring, IsMonicPole k φ.1 ∧ ∀ β, k ≤ (algHomFiber φ β).ncard + 1

def ConductorPowerContainment : Prop := ∀ (g : ℕ) (A : Subalgebra ℂ ℂ[X]), Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g →
  {t : ℂ | ∀ y : ℂ[X], (∀ z, y * z ∈ A) → y.eval t = 0}.Subsingleton → ∃ t : ℂ, ∀ j ≥ 2 * g, (X - C t) ^ j ∈ A

def conductorSupport (A B : Subalgebra ℂ ℂ⸨X⸩) : Set (A →ₐ[ℂ] ℂ) := {x | ∀ y : A, (∀ z ∈ B, y.1 * z ∈ A) → x y = 0}

def IsVanishingSet : Prop := ∀ (g k : ℕ) (C : SaturatedFiltration ℂ g) (B : Subalgebra ℂ ℂ⸨X⸩), C.IsStandard → IsNormalization C.ring B →
  2 * g + 2 ≤ k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
    φ.1 = shift C k a → InjOn (fun x => x φ) (conductorSupport C.ring B)

def IsRegularFamily {g k d : ℕ} (C : ℂ → SaturatedFiltration ℂ g) (a : Fin k → ℂ) (u : ℂ → WeightedPlaneAndMonicCoefficients k d) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq ∧
    (C s).IsStandard ∧ ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → IsPlaneModel2 φ f (u s)

def LocalBasisExtension : Prop := ∀ (g k d : ℕ) (C : ℂ → SaturatedFiltration ℂ g) (a : Fin k → ℂ) (u : ℂ → WeightedPlaneAndMonicCoefficients k d) (β : ℂ) (φ f : (C 0).ring),
  0 < k → 2 * g ≤ k → IsRegularFamily C a u → φ.1 = shift (C 0) k a → f.1 = (C 0).f (k + 1) →
  ∃ (b : ℂ × ℂ × ℂ → Fin k → ℂ) (h : Fin k → (C 0).ring), WeightedPlaneAndMonicCoefficients.IsFrame2 u β b ∧
    ∀ w : (C 0).ring →ₐ[ℂ] ℂ, ((u 0).F (w φ)).Separable → ∀ i, b (0, w φ, w f) i = w (h i)

def MonomialLiftOfResiduePowers : Prop := ∀ (g k d : ℕ) (C : ℂ → SaturatedFiltration ℂ g) (a : Fin k → ℂ) (u : ℂ → WeightedPlaneAndMonicCoefficients k d) (B : Subalgebra ℂ ℂ⸨X⸩), 0 < k →
  2 * g ≤ k → d + 1 = 2 * g + k → IsRegularFamily C a u → IsNormalization (C 0).ring B →
  (∀ φ : (C 0).ring, φ.1 = shift (C 0) k a → InjOn (fun x => x φ) (conductorSupport (C 0).ring B)) → WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u → (C 0).errorSubspace

def RescaledLimitPresentation : Prop := ∀ (g k d N : ℕ) (e : ℤ) (C C' : ℂ → SaturatedFiltration ℂ g) (a : Fin k → ℂ) (y : ℂ → WeightedPlaneAndMonicCoefficients k d),
  2 * g + 2 ≤ k → d + 1 = 2 * g + k → importedIsModel C N e C' → ¬ (C' 0).errorSubspace → (∀ s, (C s).IsStandard ∧ (y s).Good ∧
    ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → IsPlaneModel2 φ f (y s)) →
  ∃ u, WeightedPlaneAndMonicCoefficients.importedIsModel y N (-e) u ∧ ¬ WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u ∧ ((u 0).MatchedGenerated ↔ IsIntegrallyClosed (C' 0).ring)

def IntegralGenericShiftExists : Prop := ∀ (g k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : SaturatedFiltration R g),
  C.IsStandard → C.IsGeometricallyNormal → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → ∃ (a : Fin k → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ)
    (φ f : (C.map ρ).ring) (u : WeightedPlaneAndMonicCoefficients k d), ρ h ≠ 0 → φ.1 = shift (C.map ρ) k (fun j => a j) → IsPlaneModel2 φ f u → u.Good

structure FieldArithmeticInputs : Prop where
  separationBound2 : Count2.AdaptedBasisExists
  finiteness5 : Count2.RootSumDeterminantAsymptotic

def StandardToGenusGap : Prop := StandardFiltrationSpan → GenusGapProperties

def GenusGapToDiscriminant : Prop := GenusGapProperties → PlaneEquationFacts → DiscriminantFacts

def NormPolynomialImplication : Prop := StandardFiltrationSpan → NormPolynomialExists

def PlaneToWeightedLeading : Prop := PlaneEquationFacts → DiscriminantFacts → GramDetPolynomialExists

def UniformPresentationStep : Prop := StandardFiltrationSpan → GenusGapProperties → PlaneEquationFacts → DiscriminantFacts → NormPolynomialExists → GramDetPolynomialExists → UniformPlanePresentation

def GramInterpolationStep : Prop := StandardFiltrationSpan → GenusGapProperties → PlaneEquationFacts → DiscriminantFacts → NormPolynomialExists → GramDetPolynomialExists → GramInterpolationFormula

def WeightedFamilyStep : Prop := StandardFiltrationSpan → WeightedCopyFamily

def FamilyPresentationStep : Prop := StandardFiltrationSpan → GenusGapProperties → PlaneEquationFacts → DiscriminantFacts → UniformPlanePresentation → WeightedCopyFamily → FamilyPresentationRegular

def RegularFunctionStep : Prop := BoxEstimates → PlaneEquationFacts → RegularFunctionsOnCurve

def LocalBranchStep : Prop := BoxEstimates → FieldArithmeticInputs → BranchCountFromCuspCharts → PlaneEquationFacts → DiscriminantFacts → RegularFunctionsOnCurve → LocalBranchSeparation

def NormalityStep : Prop := GenusGapProperties → DiscriminantFacts → LocalBranchSeparation → MatchedIffNormal

def MildParameterStep : Prop := StandardFiltrationSpan → GenusGapProperties → PlaneEquationFacts → TranscendenceAvoidance → DegenerateFiberShape → MildFiberParameterExists

def StepBoundImplication : Prop := StandardFiltrationSpan → GenusGapProperties → PlaneEquationFacts → DiscriminantFacts → IsVanishingSet

def BasisLiftImplication : Prop := StandardFiltrationSpan → GenusGapProperties → PlaneEquationFacts → DiscriminantFacts → GramInterpolationFormula → WeightedCopyFamily → LocalBasisExtension

def MonomialLiftImplication : Prop := StandardFiltrationSpan → GenusGapProperties → DiscriminantFacts → LocalBranchSeparation → ConductorPowerContainment → LocalBasisExtension → MonomialLiftOfResiduePowers

def RescaledLimitStep : Prop := StandardFiltrationSpan → GenusGapProperties → FamilyPresentationRegular → ScalingCompatible → MatchedIffNormal → IsVanishingSet → MonomialLiftOfResiduePowers → RescaledLimitPresentation

def IntegralShiftStep : Prop := StandardFiltrationSpan → GenusGapProperties → DiscriminantFacts → UniformPlanePresentation → FamilyPresentationRegular → MatchedIffNormal →
    MildFiberParameterExists → IntegralGenericShiftExists

def TowerStep : Prop := StandardFiltrationSpan → GenusGapProperties → FamilyPresentationRegular → RescaledLimitPresentation → IntegralGenericShiftExists → MonodromyTowerExists →
    TowerFromMarkedModelGrowth

structure PlaneModelPresentationSteps : Prop where
  coordinateData3 : StandardFiltrationSpan
  equationData : PlaneEquationFacts
  selection5 : ScalingCompatible
  avoid : TranscendenceAvoidance
  degenerate : DegenerateFiberShape
  coordinateSetup : ConductorPowerContainment
  coordinates3 : StandardToGenusGap
  equations2 : GenusGapToDiscriminant
  lattice : NormPolynomialImplication
  leading : PlaneToWeightedLeading
  leadingTerms : UniformPresentationStep
  leadingCoefficients : GramInterpolationStep
  family : WeightedFamilyStep
  familySpan : FamilyPresentationStep
  latticeData2 : RegularFunctionStep
  coordinateEquations : LocalBranchStep
  coordinateRelations : NormalityStep
  nondegeneracy : MildParameterStep
  frameData6 : StepBoundImplication
  frames : BasisLiftImplication
  exists_dualising_not_nodal : MonomialLiftImplication
  spanCompatibility : RescaledLimitStep
  equationCompatibility : IntegralShiftStep
  tower_existence : TowerStep

theorem PlaneModelPresentationSteps.top (s : PlaneModelPresentationSteps) (l : BoxEstimates) (e : FieldArithmeticInputs) (b : BranchCountFromCuspCharts) (t : MonodromyTowerExists) :
    TowerFromMarkedModelGrowth := by
  have coordinates3 := s.coordinates3 s.coordinateData3
  have equations2 := s.equations2 coordinates3 s.equationData
  have lattice := s.lattice s.coordinateData3
  have leading := s.leading s.equationData equations2
  have leadingTerms := s.leadingTerms s.coordinateData3 coordinates3 s.equationData equations2 lattice leading
  have leadingCoefficients := s.leadingCoefficients s.coordinateData3 coordinates3 s.equationData equations2 lattice leading
  have family := s.family s.coordinateData3
  have familySpan := s.familySpan s.coordinateData3 coordinates3 s.equationData equations2 leadingTerms family
  have latticeData2 := s.latticeData2 l s.equationData
  have coordinateEquations := s.coordinateEquations l e b s.equationData equations2 latticeData2
  have coordinateRelations := s.coordinateRelations coordinates3 equations2 coordinateEquations
  have nondegeneracy := s.nondegeneracy s.coordinateData3 coordinates3 s.equationData s.avoid s.degenerate
  have frameData6 := s.frameData6 s.coordinateData3 coordinates3 s.equationData equations2
  have frames := s.frames s.coordinateData3 coordinates3 s.equationData equations2 leadingCoefficients family
  have exists_dualising_not_nodal := s.exists_dualising_not_nodal s.coordinateData3 coordinates3 equations2 coordinateEquations s.coordinateSetup frames
  have spanCompatibility := s.spanCompatibility s.coordinateData3 coordinates3 familySpan s.selection5 coordinateRelations frameData6 exists_dualising_not_nodal
  have equationCompatibility := s.equationCompatibility s.coordinateData3 coordinates3 equations2 leadingTerms familySpan coordinateRelations nondegeneracy
  have tower_existence := s.tower_existence s.coordinateData3 coordinates3 familySpan spanCompatibility equationCompatibility t
  exact tower_existence

end ArithmeticCore.MilnorWood2.LaurentBasics
