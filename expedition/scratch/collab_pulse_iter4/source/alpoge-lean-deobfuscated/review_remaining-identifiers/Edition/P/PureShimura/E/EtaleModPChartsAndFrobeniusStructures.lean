/- Reading edition
Defines p-complete charts with coordinates étale mod p, weight diagonals and lattices, and
states lifting, density, derivation-basis, Laurent-series and Frobenius-structure
hypotheses used as inputs to the reduction.
-/

import P.PureShimura.F.FrobeniusLiftsAndPowerSeriesStrips

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix MvPowerSeries LatticeModel
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open Ideal (span)

section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
abbrev pIdeal (A : Type) [CommRing A] : Ideal A := span {(p : A)}
def isEtaleModP (η : R →+* S) : Prop := ∃ f : R ⧸ pIdeal p R →+* S ⧸ pIdeal p S, f.Etale ∧ f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp η
def IsPadicHenselRing (W : Type) [CommRing W] : Prop := p.Prime ∧ TorsionApproximation p W ∧ (pIdeal p W).IsMaximal ∧
  ∀ f : Polynomial W, f.Monic → 0 < f.degree → ∃ a, (p : W) ∣ f.eval a
def IsFrobeniusLiftExtension (φ : R →+* R) (φ' : S →+* S) (i : R →+* S) : Prop :=
  TorsionApproximation p S ∧ (pIdeal p S).IsMaximal ∧ Lift p φ' ∧ φ'.comp i = i.comp φ ∧ isEtaleModP p i
structure degreeFactor2 (W : Type) [CommRing W] (m : ℕ) where
  S : Type
  [ring : CommRing S]
  j : W →+* S
  t : Fin m → S
  pad : TorsionApproximation p S
  intervalProjection2 : isEtaleModP p (MvPolynomial.eval₂Hom j t)
attribute [instance] degreeFactor2.ring
variable {p} {m : ℕ} (U V : degreeFactor2 p W m)
def harm (π : U.S →+* V.S) : Prop := π.comp U.j = V.j ∧ ∀ i, π (U.t i) = V.t i
def degreeFactor2.coefficientSpace : Set (U.S →+* W) := {z | z.comp U.j = RingHom.id W}
def degreeFactor2.Lower2 (𝒪 : Set (U.S →+* W)) : Prop := ∀ f, (∀ z ∈ U.coefficientSpace, z ∈ 𝒪 → (p : W) ∣ z f) → (p : U.S) ∣ f
abbrev degreeFactor2.Db : Prop := (pIdeal p U.S).IsPrime
def degreeFactor2.ExponentVector (z : U.S →+* W) (θ : U.S →+* FormalCoordinateData m W) : Prop :=
  θ.comp U.j = C ∧ constantCoeff.comp θ = z ∧ ∀ i, θ (U.t i) = C (z (U.t i)) + X i
variable {U V}
def PowerOfTwoConstraints (π : U.S →+* V.S) (z : U.S →+* W) (s : Set V.S) : Prop := ∃ (B Q : Type) (_ : CommRing B) (_ : CommRing Q) (θ : U.S →+* B)
  (r : B →+* FormalCoordinateData m W) (β : B →+* Q) (F : V.S →+* Q), U.ExponentVector z (r.comp θ) ∧ IsSaturated2 p β ∧ IsRegular (p : Q) ∧ F.comp π = β.comp θ ∧
    ∀ u ∈ s, F u ∈ β.range
end
def ForAllCharts (Q : ∀ (p : ℕ) {W : Type} [CommRing W] {m : ℕ}, degreeFactor2 p W m → Prop) : Prop :=
  ∀ p (W : Type) [CommRing W] m (U : degreeFactor2 p W m), IsPadicHenselRing p W → Q p U
def forAllEtaleModPMaps (Q : ∀ (_ : ℕ) {R S : Type} [CommRing R] [CommRing S], (R →+* S) → ∀ (A : Type) [CommRing A], Prop) : Prop :=
  ∀ (p : ℕ) (R S A : Type) [CommRing R] [CommRing S] [CommRing A] (η : R →+* S), p.Prime → TorsionApproximation p S → isEtaleModP p η → Q p η A

def liftingProperty : Prop := forAllEtaleModPMaps fun p R S _ _ η B _ => ∀ I : Ideal B, IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (y : S →+* B ⧸ I),
  y.comp η = (Ideal.Quotient.mk I).comp x → ∃! y' : S →+* B, (Ideal.Quotient.mk I).comp y' = y ∧ y'.comp η = x
def liftExists4 : Prop := ∀ (p : ℕ) (A T : Type) [CommRing A] [CommRing T] (f : A ⧸ pIdeal p A →+* T), IsRegular (p : A) → f.Etale →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (q : B →+* T), TorsionApproximation p B ∧ Function.Surjective q ∧ RingHom.ker q = pIdeal p B ∧
    q.comp i = f.comp (Ideal.Quotient.mk _)
def AdmissibleExtension : Prop := forAllEtaleModPMaps fun p R S _ _ η A _ => ∀ x : R →+* A, IsRegular (p : A) → ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
  (y : S →+* B), TorsionApproximation p B ∧ isEtaleModP p i ∧ y.comp η = i.comp x ∧ ∀ (T : Type) [CommRing T] (u : A →+* T) (v : S →+* T),
    IsAdicComplete (pIdeal p T) T → v.comp η = u.comp x → ∃! w : B →+* T, w.comp i = u ∧ w.comp y = v
def EtaleDiagonalIdempotent : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S), f.Etale → ∃ (n : ℕ) (a b : Fin n → S), ∑ l, a l * b l = 1 ∧
  ∀ (T : Type) [CommRing T] (x y : S →+* T), x.comp f = y.comp f → ∀ s, (∑ l, x (a l) * y (b l)) * (x s - y s) = 0
def ThetaTruncationEstimates : Prop := ForAllCharts fun p W _ m U => IsNoetherianRing U.S ∧ (pIdeal p U.S).IsRadical ∧
  (∀ 𝔪 : Ideal U.S, 𝔪.IsMaximal → ∃ z ∈ U.coefficientSpace, 𝔪 = (pIdeal p W).comap z) ∧ U.Lower2 Set.univ ∧
  (∀ h, ∃ (V : degreeFactor2 p W m) (π : U.S →+* V.S), harm U V π ∧ IsUnit (π h) ∧ (∀ b, ∃ a k, (p : V.S) ∣ π h ^ k * b - π a) ∧
    (∀ a, (p : V.S) ∣ π a → ∃ k, (p : U.S) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (pIdeal p T) T → IsUnit (u h) → ∃! w : V.S →+* T, w.comp π = u) ∧
  ∃ (n : ℕ) (ε : Fin n → U.S), CompleteOrthogonalIdempotents ε ∧ ∀ i, (span {(p : U.S), 1 - ε i}).IsPrime
def NormalizedThetaEstimates : Prop := ForAllCharts fun p _ _ _ U => ∀ z ∈ U.coefficientSpace, (∃! θ, U.ExponentVector z θ) ∧ ∀ θ, U.ExponentVector z θ → ∀ r h,
  θ r ∈ span {(p : FormalCoordinateData _ _), θ h} → ∃ s, IsUnit (z s) ∧ s * r ∈ span {(p : U.S), h}
def ChartDerivationBasis : Prop := ForAllCharts fun p _ _ m U => (∀ V π, harm U V π → isEtaleModP p π) ∧ ∃ d : Fin m → right2 U.S,
  (∀ i, (∀ w, d i (U.j w) = 0) ∧ ∀ l, d i (U.t l) = if i = l then 1 else 0) ∧
  (∀ (T : Type) [CommRing T] (u : U.S →+* T) (δ : right2 T), IsHausdorff (pIdeal p T) T → ∀ f, δ (u f) = ∑ i, u (d i f) * δ (u (U.t i))) ∧
  ∀ τ : Fin m → U.S, IsUnit (of fun i l => d i (τ l)).det → isEtaleModP p (MvPolynomial.eval₂Hom U.j τ)
def ChartSectionDensityFacts : Prop := ForAllCharts fun p W _ _ U => (∀ 𝒪, U.Lower2 𝒪 → ∀ (i : ℕ) f, (∀ z ∈ U.coefficientSpace, z ∈ 𝒪 → (p : W) ^ i ∣ z f) → (p : U.S) ^ i ∣ f) ∧
  ∀ V π, harm U V π → (∀ 𝒪, U.Lower2 𝒪 → V.Lower2 {z | z.comp π ∈ 𝒪}) ∧ (∀ 𝒪, V.Db → U.Lower2 ((·.comp π) '' 𝒪) → V.Lower2 𝒪) ∧
    (U.Db → Nontrivial V.S → IsSaturated2 p π ∧ ∃ h, ¬ (p : U.S) ∣ h ∧ ∀ z ∈ U.coefficientSpace, IsUnit (z h) → ∃ z' : V.S →+* W, z'.comp π = z) ∧
    ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ Q'.comap π = P
def RootAdjunctionStatement : Prop := ForAllCharts fun p W _ m U => U.Db → ∀ P : Polynomial U.S, P ≠ 0 → ∃ (h : U.S) (V : degreeFactor2 p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ harm U V π ∧ ∀ z ∈ U.coefficientSpace, IsUnit (z h) → ∀ θ u, U.ExponentVector z θ → P.eval₂ θ u = 0 →
    ∃ θ' : V.S →+* FormalCoordinateData m W, θ'.comp π = θ ∧ θ' y = u
def FieldEnlargementBound : Prop := ForAllCharts fun p W _ _ U => ∀ V π u, harm U V π → U.Db → Nontrivial V.S →
  ((∀ z ∈ V.coefficientSpace, ∀ z' : V.S →+* W, z.comp π = z'.comp π → (p : W) ∣ z u - z' u) → ∀ z ∈ U.coefficientSpace, PowerOfTwoConstraints π z {u} →
    ∃ s r, IsUnit (z s) ∧ (p : V.S) ∣ π s * u - π r) ∧
  ((∀ z ∈ V.coefficientSpace, ∀ z' : V.S →+* W, z.comp π = z'.comp π → z u = z' u) → (∀ z ∈ U.coefficientSpace, PowerOfTwoConstraints π z {u}) → u ∈ π.range)
def SubgroupClosureAndRationality : Prop := ForAllCharts fun p W _ m U => ∀ (κ O : Type) [CommRing O] (y : U.S →+* O) (w : κ → O) (𝒪 : Set ((Fin m → W) × (κ → W))) (i : ℕ),
  (pIdeal p O).IsMaximal → (∀ f : MvPolynomial (Fin m ⊕ κ) W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ MvPolynomial.eval (Sum.elim o.1 o.2) f) →
    (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y ∘ U.t) w)) → ∀ F : MvPolynomial κ U.S,
      (∀ o ∈ 𝒪, ∀ z ∈ U.coefficientSpace, z ∘ U.t = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) → (p : O) ^ i ∣ F.eval₂ y w
def FrobeniusLiftStatement2 : Prop := (forAllEtaleModPMaps fun p R S _ _ η O _ => ∀ φ (x : R →+* O) (Q : Ideal S), IsFrobeniusLiftExtension p φ φ (RingHom.id O) → Q.IsPrime →
    Q.comap η = (pIdeal p O).comap x → ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T) (y : S →+* T), IsFrobeniusLiftExtension p φ ψ i ∧
      y.comp η = i.comp x ∧ Q = (pIdeal p T).comap y) ∧
  ∀ (p : ℕ) (O S : Type) [CommRing O] [CommRing S] φ ψ (i : O →+* S) u, p.Prime → IsFrobeniusLiftExtension p φ φ (RingHom.id O) → IsFrobeniusLiftExtension p φ ψ i →
    (∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T), IsFrobeniusLiftExtension p ψ χ γ → IsFrobeniusLiftExtension p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u) → u ∈ i.range
abbrev hOrderAux (k : Type) [Field k] := algebraMap (PowerSeries k) (LaurentSeries k)
def LaurentSeriesExtensionTrivial : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (LaurentSeries k) K]
  [FiniteDimensional (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K], ∃ ρ : K ≃+* LaurentSeries k,
    (∀ c, ρ (algebraMap _ K (hOrderAux k (.C c))) = hOrderAux k (.C c)) ∧
    ∀ u, ρ u ∈ (hOrderAux k).range ↔ ((algebraMap _ K).comp (hOrderAux k)).IsIntegralElem u
def ChartPowerSeriesExpansion : Prop := ForAllStripData fun {p} e r _ => ∀ m (U V : degreeFactor2 p e.W m) π, harm U V π → U.Db → Nontrivial V.S → ∀ z ∈ U.coefficientSpace,
  ∃ (f : U.S →+* FormalCoordinateData 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f

section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieData n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
def isFiberwiseGroupValued (g : SquareMatrix n A) : Prop := isAutomorphismMatrix H.L g ∧ ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring F)
abbrev tailComplementSum (k : ℕ) : SquareMatrix n A → SquareMatrix n A → Prop := FiniteGrowthAlgebra.EntrywiseCongrMod (span {(p : A) ^ k})
def frobeniusFixedGroup : Set (SquareMatrix n W) := {g | g ∈ FiniteGrowthAlgebra.G H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) ⊤ ∧ g.map σ = g}
def diagScale (N : ℕ) (ν : Fin l → ℤ) (A : Type) [CommRing A] : SquareMatrix n A := diagonal fun i => (p : A) ^ (2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat
def PeriodData (N : ℕ) : Set (SquareMatrix n W) := {x | ∃ ν, ∃ g ∈ frobeniusFixedGroup H μ σ, (∀ i, |H.wt i ⬝ᵥ ν| ≤ N) ∧ x = diagScale p H μ N ν W * g}
def RestIndex (π : SquareMatrix n A) (i : Fin n) : Prop := π * π = π ∧ (∀ y, Commute π (ad H.L A y)) ∧ π *ᵥ Pi.single i 1 = Pi.single i 1
def IsKernelWeight (π : SquareMatrix n A) (i : Fin n) (ν : Fin l → ℤ) : Prop := H.wt i ⬝ᵥ ν = 0 ∧ ∀ j, π *ᵥ Pi.single j 1 = 0 → H.wt j ⬝ᵥ ν = 0
def IteratedContraction (k : ℕ) (G : SquareMatrix n A) : Prop := ∃ u, isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u ∧ tailComplementSum p k u 1 ∧ G = hCofWeight p H μ A * u
structure LiftingInputData (k : ℕ) (a : LocalAlgebraicChart n m R) (U : degreeFactor2 p W m) where
  x : R →+* U.S
  c : LocalAlgebraicChart n m U.S
  e : SquareMatrix n U.S
  guardedPhi : ∀ i, x (a.t i) = U.t i ∧ c.t i = U.t i
  ok : c.withinBounds p H μ ⊤ ∧ c.φ.comp U.j = U.j.comp σ ∧ IteratedContraction p H μ k c.G
  fr : isFiberwiseGroupValued H e ∧ isWeightTriangular H μ e ∧ (∀ d, isGaugeCompatible H a c d x (RingHom.id _) e) ∧ ∃ G, IsLiftCompatible p H a c.φ x G ∧ Intertwining2 c.φ G c.G e
variable {p H μ σ} {k : ℕ} {a : LocalAlgebraicChart n m R} {U J : degreeFactor2 p W m}
structure IsUniversalChartMap (I : LiftingInputData p H μ σ k a J) (π : U.S →+* J.S) (x : R →+* U.S) : Prop where
  hm : harm U J π ∧ I.x = π.comp x ∧ π.Finite ∧ IsSaturated2 p π
  un : ∀ (A : Type) [CommRing A] φ (y : U.S →+* A) G G' ε, TorsionApproximation p A → Lift p φ → IsLiftCompatible p H a φ (y.comp x) G → isFiberwiseGroupValued H ε → isWeightTriangular H μ ε →
    IteratedContraction p H μ k G' → Intertwining2 φ G G' ε → ∃! z : J.S →+* A, z.comp π = y ∧ tailComplementSum p k (I.e.map z) ε
  tr : ∀ (A : Type) [CommRing A] (z z' : J.S →+* A), TorsionApproximation p A → (pIdeal p A).IsPrime → z.comp π = z'.comp π →
    ∃ g ∈ frobeniusFixedGroup H μ σ, tailComplementSum p k (I.e.map z') (g.map (z.comp J.j) * I.e.map z)
def LiftingInputData.IsChartMorphism (I : LiftingInputData p H μ σ k a U) (I' : LiftingInputData p H μ σ k a J) (π : U.S →+* J.S) : Prop := harm U J π ∧ I'.x = π.comp I.x ∧
  I'.e = I.e.map π ∧ I'.c.φ.comp π = π.comp I.c.φ ∧ I'.c.G = I.c.G.map π ∧ ∀ i, I'.c.A i = π ∘ I.c.A i
end
def forAllChartLiftData (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : WeightedLieData n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → LocalAlgebraicChart n m R →
    degreeFactor2 p W m → Prop) : Prop := forAllBoundedCharts fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : degreeFactor2 p W m), IsPadicHenselRing p W → Lift p σ → Q p H μ σ a U
def GroupMembershipDescent : Prop := ForAllLargePrimes fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : SquareMatrix _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  isAutomorphismMatrix H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring F) → isFiberwiseGroupValued H g
def LiftingAlongPowers : Prop := ForAllLargePrimes fun p _ _ H _ Λ _ => ∀ (A : Type) [CommRing A] (g : SquareMatrix _ A) (k : ℕ), TorsionApproximation p A → 0 < k →
  isLatticeAutomorphism H Λ (g.map (Ideal.Quotient.mk (span {(p : A) ^ k}))) → ∃ g', isLatticeAutomorphism H Λ g' ∧ tailComplementSum p k g' g
def FrobeniusStructureExistence : Prop := forAllChartLiftData fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (weightOneMinor H μ (a.G.map x)) →
    ∃ I : LiftingInputData p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : LiftingInputData p H μ σ k a U), (∀ V π, harm U V π → ∃ I', I.IsChartMorphism I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, TorsionApproximation p A → Lift p φ → IsLiftCompatible p H a φ (z.comp I.x) G → (isWeightTriangular H μ G ↔ z.comp I.c.φ = φ.comp z)
def FrobeniusLiftStatement : Prop := ForAllLargePrimes fun p n _ H μ _ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) (u : SquareMatrix n A) (k : ℕ), TorsionApproximation p A → Lift p φ →
  isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u → isFiberwiseGroupValued H u → ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : SquareMatrix n B), TorsionApproximation p B ∧ isEtaleModP p i ∧
    i.Finite ∧ (∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap i = P) ∧ Lift p ψ ∧
    ψ.comp i = i.comp φ ∧ isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) h ∧ tailComplementSum p k (h.map ψ * u.map i) h ∧ ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε,
      TorsionApproximation p T → Lift p χ → χ.comp y = y.comp φ → isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) ε → tailComplementSum p k (ε.map χ * u.map y) ε →
        ∃! z : B →+* T, z.comp i = y ∧ tailComplementSum p k (h.map z) ε
def LevelRaisingCoverExists : Prop := forAllChartLiftData fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : LiftingInputData p H μ σ 0 a U) k,
  (∀ u : SquareMatrix n U.S, I₀.c.G = hCofWeight p H μ U.S * u → isFiberwiseGroupValued H u) →
  ∃ (J : degreeFactor2 p W m) (I : LiftingInputData p H μ σ k a J) (π : U.S →+* J.S), IsUniversalChartMap I π I₀.x
def FrobeniusNormalFormBounds : Prop := forAllChartLiftData fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : LiftingInputData p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, TorsionApproximation p A →
  Lift p φ → IsLiftCompatible p H I.c φ z G → (∃ Z u, ActiveKeysBounded H μ ⊤ Z ∧ isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u ∧ tailComplementSum p k u 1 ∧ G = hCofWeight p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ PeriodData p H μ σ N, ∃ G', HasIndexFactorization p H μ ⊤ G' ∧ Intertwining2 φ G G' (x.map (z.comp U.j))
def GaugeTransportCompatibility : Prop := forAllBoundedCharts fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : LocalAlgebraicChart _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.withinBounds p H μ Λ' → (∀ i, isGaugeCompatible H a a' (a.d i) (RingHom.id R) η Γ) → IsLiftCompatible p H a' a.φ η G' → Intertwining2 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    TorsionApproximation p A → Lift p φ → IsLiftCompatible p H a φ z G₁ → IsLiftCompatible p H a' φ (z.comp η) G₂ → Intertwining2 φ G₁ G₂ (Γ.map z)
def FormalRigidityStatement : Prop := forAllBoundedCharts fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : LocalAlgebraicChart n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → SquareMatrix n (MvPowerSeries ι A)) Γ', TorsionApproximation p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, isWeightTriangular H μ (Γ s) ∧ ∀ d : right2 (MvPowerSeries ι A), (∀ c, d (C c) = 0) → isGaugeCompatible H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def UnitOrbitFiniteness : Prop := ForAllPrimes fun {p} e _ => ∀ N, (∀ Γ : SquareMatrix e.s.N e.W, Upper p e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) N Γ → tailComplementSum p (2 * N + 1) (Γ.map e.frobeniusOnValuationRing) Γ →
    ∃ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∃ g, isAutomorphismMatrix e.H.L g ∧ Γ * hCofWeight p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (SquareMatrix e.s.N e.W), ↑s ⊆ PeriodData p e.H e.μ e.frobeniusOnValuationRing N ∧ ∀ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∃! x', x' ∈ s ∧
    ∃ g : SquareMatrix e.s.N e.W, IsUnit g ∧ x = g * x'
def FrobHodgeFrameDivisibility : Prop := ForAllPrimes fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, IsFrobeniusLiftExtension p φ φ (RingHom.id O) →
  ActiveKeysBounded e.H e.μ ⊤ Z → isLatticeAutomorphism e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) u → tailComplementSum p (4 * N + 1) u 1 → IsUnit (weightOneMinor e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (hCofWeight p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∃ g, isAutomorphismMatrix e.H.L g ∧
    frobTwist φ (hCofWeight p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def logDisc : Prop := ForAllStripData fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : LocalAlgebraicChart _ m R) (a' : LocalAlgebraicChart _ m R') (U V : degreeFactor2 p e.W m) N
  (I : LiftingInputData p e.H e.μ e.frobeniusOnValuationRing (4 * N + 1) a U) (I' : LiftingInputData p e.H e.μ e.frobeniusOnValuationRing (4 * N + 1) a V) π, ∀ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* FormalCoordinateData 1 e.W) (F : V.S →+* r.O), a.withinBounds p e.H e.μ ⊤ → a'.withinBounds p e.H e.μ ⊤ → I.IsChartMorphism I' π →
    isAutomorphismMatrix e.H.L g → isWeightTriangular e.H e.μ g → (∀ d, isGaugeCompatible e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → IsLiftCompatible p e.H a' I'.c.φ y G' →
    Intertwining2 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → FixesLowVectors r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      PowerOfTwoConstraints π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
def SubmonoidGenerationCriterion : Prop := ForAllPrimes fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (SquareMatrix e.s.N e.W)), ↑S ⊆ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing →
  (∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, tailComplementSum p k g 1 ∨ g ∈ FiniteGrowthAlgebra.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    RestIndex e.H π i ∧ (∀ ν (u : e.Wˣ), IsKernelWeight e.H π i ν → e.frobeniusOnValuationRing u = u → tailComplementSum p 1 (h * e.H.scale2 ν u) (e.H.scale2 ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing
def CanonicalCoordinateExistence : Prop := ForAllLargePrimes fun p _ _ H μ Λ _ => ∀ (W : Type) [CommRing W] (σ : W →+* W) m (c : LocalAlgebraicChart _ m (FormalCoordinateData m W)), TorsionApproximation p W → c.withinBounds p H μ Λ →
  (∀ i, c.t i = X i ∧ constantCoeff (c.φ (X i)) = 0 ∧ ∀ w, c.d i (C w) = 0) → c.φ.comp C = C.comp σ → c.G = hCofWeight p H μ _ →
  (∀ i, ActiveKeysBounded H μ Λ (c.A i)) ∧ ∀ b, ∃! q, constantCoeff q = 1 ∧ c.φ q = q ^ p ∧ ∀ i, c.d i q = q * c.A i b

end PureShimura2.FrobeniusChartsAndTransfer
