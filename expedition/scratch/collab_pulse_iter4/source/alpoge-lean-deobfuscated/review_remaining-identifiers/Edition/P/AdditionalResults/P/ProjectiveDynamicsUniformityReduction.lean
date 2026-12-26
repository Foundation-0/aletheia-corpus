/- Reading edition
Defines valuation estimates, ultrafilter constructions, and projective height conditions,
then combines the stated intermediate results to deduce uniformity.
-/

import P.AdditionalResults.U.UniformProjectivePreperiodicBound
import P.AdditionalResults.L.LogWronskianPlaceMassBounds
import P.AdditionalResults.Q.QuotientSystemsOrbitDescent
set_option autoImplicit false

namespace DerivationHeights
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground ENNReal Matrix
noncomputable section
abbrev FinSuccPolynomial (M : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin (M + 1)) R
def map_mem2 {M : ℕ} {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (F : Fin (M + 1) → FinSuccPolynomial M R) (x : Fin (M + 1) → L) :
    Fin (M + 1) → L := fun j => aeval x (F j)

section
variable (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
def LogJacobianApprox (O : ValuationSubring L) (u : Fin (n + 1) → L) : Prop := Over k O ∧ u 0 ≠ 0 ∧ O.valuation (u 0) < 1 ∧
  ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun i => u i.succ) P) = 1
structure DualTranscendenceBasis (D : Fin n → Derivation k L L) (y : Fin n → L) : Prop where
  tb : IsTranscendenceBasis k y
  dual : ∀ a b, D a (y b) = if a = b then 1 else 0
variable {k}
def weightedSimplex (D : Fin (n + 1) → Derivation k L L) (g : L) (A : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∀ O u, LogJacobianApprox k O u → O.valuation g ^ A < O.valuation (logJacobianDet2 D u) ^ A * w O
end
def ForAllDualDerivations (P : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (n : ℕ), (Fin (n + 1) → Derivation k L L) → (Fin (n + 1) → L) → Prop) :
    Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] n D y, DualTranscendenceBasis k D y → P k L n D y
def ExistsAlgebraicApproximation : Prop := ForAllDualDerivations fun k L _ _ _ n D y => ∀ (g : L) (A l : ℕ) (s : Fin l → L), 0 < A → weightedSimplex D g A (maxValuation2 · s) →
  ∀ O : ValuationSubring L, Over k O → O ≠ ⊤ → ∃ z : Fin (n + 1) → L,
    (∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) ∧ O.valuation (g * ∏ j, z j) ^ A < maxValuation2 O s
def LocalLogApproximationAndSeparation : Prop := ForAllDualDerivations fun k L _ _ _ n D y => ∀ (E : IntermediateField k L) (A r l l' l'' : ℕ) (g : Fin r → L) (s : Fin l → L)
  (s' : Fin l' → L) (b : Fin l'' → L), (∀ i, y i ∈ E) → (∀ i, g i ∈ E) → (∀ i, s i ∈ E) → (∀ i, s' i ∈ E) → (∀ i, b i ∈ E) → 0 < A →
  s ≠ 0 → (∀ i, weightedSimplex D (g i) A (maxValuation2 · s)) → (∀ O : ValuationSubring L, Over k O → (∀ i, b i ∈ O) → maxValuation2 O s = maxValuation2 O s' ^ A) →
  ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, logJacobianDet2 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, Over k O → ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧
      maxValuation2 O g ^ A ≤ O.valuation (logJacobianDet2 D u) ^ A * (maxValuation2 O s * max 1 (maxValuation2 O b) ^ A)

structure StructuralData (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  reg : ∀ a : Ω, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k Ω)
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (FinSuccPolynomial M Ω)
  hom : Hom I
  interp : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (FinSuccPolynomial M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → FinSuccPolynomial M Ω
  mapFilt : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  right_base_of_compatible_forms : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ defectIdeal Ω x → maxValuation2 O (map_mem2 F x) = maxValuation2 O x ^ δ
structure IncidenceData {M : ℕ} {Ω : Type} [Field Ω] (I : Ideal (FinSuccPolynomial M Ω)) where
  e : ℕ
  r : Fin 2 → ℕ
  P : ∀ a, Fin (r a) → FinSuccPolynomial M Ω
  hom : ∀ a j, (P a j).IsHomogeneous (e + 1 + a)
  ind : ∀ a, LinearIndependent Ω fun j => Ideal.Quotient.mk I (P a j)
  mul : Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk I (P 1 j)) =
    Submodule.span Ω (Set.range fun p : Fin (M + 1) × Fin (r 0) => Ideal.Quotient.mk I (X p.1 * P 0 p.2))
  ne : 0 < r 0
def toTensor2 {M m r : ℕ} {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (P : Fin r → FinSuccPolynomial M Ω) (x : Fin m → Fin (M + 1) → L)
    (J : Fin m → Fin r) : L := ∏ i, aeval (x i) (P (J i))
def AlgIndependent {M : ℕ} {Ω L ι : Type} [Field Ω] [Field L] [Algebra Ω L] (I : Ideal (FinSuccPolynomial M Ω)) (κ : ℕ) (x : ι → Fin (M + 1) → L) : Prop :=
  (∀ i, I ≤ defectIdeal Ω (x i) ∧ ∃ j, x i j = 1) ∧ ∀ s : Finset ι, translateWitt Ω {a | ∃ i ∈ s, ∃ j, a = x i j} = (s.card * κ : ℕ)
def HomogeneousReductionInterpolation : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : StructuralData ℚ Ω), ∃ (A : IncidenceData Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), DualTranscendenceBasis ℚ D y → AlgIndependent Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      weightedSimplex D (η * (C.map (algebraMap Ω L) *ᵥ toTensor2 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (maxValuation2 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, maxValuation2 O ((map_mem2 Φ.F)^[ν] (x i)) ^ w a

instance (σ : InfiniteDepthScaling) : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap Qbar σ.Q).injective
structure FrameReduction (σ : InfiniteDepthScaling) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → FinSuccPolynomial M Qbar
  fHomogeneous : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → FinSuccPolynomial M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (FinSuccPolynomial M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ defectIdeal σ.Q x → map_mem2 F x = 0 → x = 0
variable {σ : InfiniteDepthScaling}
def firstRadius (a : σ.Q) : Prop := ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep a i = q
def FrameReduction.P (D : FrameReduction σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ defectIdeal σ.Q x ∧ (∀ j, firstRadius (x j)) ∧
  ∀ᶠ i in σ.U, ∃ (m n : ℕ) (c : Qbar), m < n ∧ (map_mem2 (D.f i))^[n] (fun j => σ.rep (x j) i) = c • (map_mem2 (D.f i))^[m] (fun j => σ.rep (x j) i)}
structure DenseDynamicalData (σ : InfiniteDepthScaling) extends FrameReduction σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (FinSuccPolynomial M σ.Q ⧸ I) = (κ + 1 : ℕ)
  diagonal_equalizer_stable : ∀ x ∈ toFrameReduction.P, ∃ c : σ.Q, c • map_mem2 F x ∈ toFrameReduction.P
  dense : ∀ (G : FinSuccPolynomial M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toFrameReduction.P, eval x G ≠ 0
def DenseDynamicalData.IsLinearlyNormal2 (D : DenseDynamicalData σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  defectIdeal σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ maxValuation2 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
def sectionDefect {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] (E : IntermediateField k Q) (I : Ideal (FinSuccPolynomial M Q)) (F : Fin (M + 1) → FinSuccPolynomial M Q) :
    Prop := (∀ j α, (F j).coeff α ∈ E) ∧ (I.comap (MvPolynomial.map (algebraMap E Q))).map (MvPolynomial.map (algebraMap E Q)) = I
structure TaggedIndex (σ : InfiniteDepthScaling) extends DenseDynamicalData σ where
  linearlyNormal_preserved : toDenseDynamicalData.IsLinearlyNormal2
  frame : 1 ∈ toFrameReduction.P ∧ ∀ j, Pi.single j 1 ∈ toFrameReduction.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toFrameReduction.P ∧ y i 0 = 1
  one : σ.indicatorWeight y.uncurry = 1
  coefficientDescent_holds : sectionDefect (adjoin ℚ (Set.range y.uncurry)) I F
abbrev TaggedIndex.E (D : TaggedIndex σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev TaggedIndex.J (D : TaggedIndex σ) : Ideal (FinSuccPolynomial D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def AdaptedPolynomialBasis : Prop := ¬ Uniform3 → ∃ σ, Nonempty (DenseDynamicalData σ)
def GaloisEquivThetaRatios : Prop := ∀ σ, DenseDynamicalData σ → ∃ D : DenseDynamicalData σ, D.IsLinearlyNormal2
def ValuationCancellation : Prop := ∀ σ (D : FrameReduction σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → firstRadius c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, sectionDefect E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → FinSuccPolynomial D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def CountableSaturation : Prop := ∀ (σ : InfiniteDepthScaling) (T : Type) (c : ℕ → σ.I → T → Prop), (∀ n, ∀ᶠ i in σ.U, ∃ t, ∀ m ≤ n, c m i t) →
  ∃ t : σ.I → T, ∀ n, ∀ᶠ i in σ.U, c n i (t i)
def CoefficientDescent : Prop := ∀ (k Q : Type) [Field k] [Field Q] [IsAlgClosed Q] [Algebra k Q] (E : IntermediateField k Q) M δ (I : Ideal (FinSuccPolynomial M Q))
  (F : Fin (M + 1) → FinSuccPolynomial M Q) (Y : Set (Fin (M + 1) → Q)), I.IsPrime → Hom I → (∀ j, (F j).IsHomogeneous δ) →
  (∀ x : Fin (M + 1) → Q, I ≤ defectIdeal Q x → map_mem2 F x = 0 → x = 0) → (∀ (G : FinSuccPolynomial M Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ Y, eval x G ≠ 0) →
  (∀ x ∈ Y, I ≤ defectIdeal Q x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * map_mem2 F x j ∈ E) →
  ∃ (c : Q) (F' : Fin (M + 1) → FinSuccPolynomial M Q), c ≠ 0 ∧ (∀ j, (F' j).IsHomogeneous δ ∧ F' j - C c * F j ∈ I) ∧ sectionDefect E I F'
def AnalyticFrameCoordinates : Prop := ∀ σ (D : DenseDynamicalData σ), D.IsLinearlyNormal2 → ∃ σ', Nonempty (TaggedIndex σ')
def ResidueBox : Prop := ∀ σ (D : TaggedIndex σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.indicatorWeight x ≤ C
def FiniteHeightLogJacobianCondition : Prop := ∀ (σ : InfiniteDepthScaling) (T : Set σ.Q), (∀ a ∈ T, firstRadius a ∧ σ.indicatorWeight ![1, a] ≠ ⊤) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
  (e : L →+* σ.Q) n (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), DualTranscendenceBasis ℚ D y → (∀ i, e (y i) ∈ T) →
  (∀ u ∈ U, logJacobianDet2 D u ≠ 0 ∧ ∀ i, e (u i) ∈ T) → σ.HasUltraPlaceBound (fun u : U => e (logJacobianDet2 D u.1)) (fun u i => e (u.1 i)) 0
def UniformTensorHeightBound : Prop := ∀ σ (D : TaggedIndex σ), ∃ (A : IncidenceData D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → AlgIndependent D.J D.κ x → σ.indicatorWeight (C *ᵥ toTensor2 (A.P a) x) ≤ C₀
def special_conjugation_invariance : Prop := ValuationCancellation → ResidueBox → FiniteHeightLogJacobianCondition → LocalLogApproximationAndSeparation → HomogeneousReductionInterpolation → UniformTensorHeightBound
def ImportedArithmeticInput : Prop := ∀ (σ : InfiniteDepthScaling) (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) σ.Q) (w : Fin m → Fin 2 × Fin r → Fin r → σ.Q)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ≥0∞), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  (∀ i : Fin m → Fin 2 × Fin r, σ.indicatorWeight (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, σ.indicatorWeight ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * Θ
def IsKeyConsistent : Prop := ∀ σ (D : TaggedIndex σ), ∃ (A : IncidenceData D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : FinSuccPolynomial D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, map_mem2 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.indicatorWeight (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def DenseVanishingFromTensorBounds : Prop := ValuationCancellation → CountableSaturation → ImportedArithmeticInput → UniformTensorHeightBound → IsKeyConsistent
def LieEnvelopeDimensionCondition : Prop := ValuationCancellation → CoefficientDescent → ResidueBox → IsKeyConsistent → ∀ σ, IsEmpty (TaggedIndex σ)

theorem uniform_of_explicit_tower_bounds (red : AdaptedPolynomialBasis) (norm2 : GaloisEquivThetaRatios) (boundedProjectorRealization_holds : ValuationCancellation) (sat : CountableSaturation) (coefficientDescent_holds : CoefficientDescent) (left_supplement_of_base : AnalyticFrameCoordinates) (hb : ResidueBox) (degree5 : FiniteHeightLogJacobianCondition) (loc : LocalLogApproximationAndSeparation) (matrix_height_statement : HomogeneousReductionInterpolation)
    (dyadic_theta_dependence_of_components : special_conjugation_invariance) (det : ImportedArithmeticInput) (cr : DenseVanishingFromTensorBounds) (en : LieEnvelopeDimensionCondition) : Uniform3 := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := norm2 σ D
  obtain ⟨σ, ⟨G⟩⟩ := left_supplement_of_base σ D c
  exact (en boundedProjectorRealization_holds coefficientDescent_holds hb (cr boundedProjectorRealization_holds sat det (dyadic_theta_dependence_of_components boundedProjectorRealization_holds hb degree5 loc matrix_height_statement)) σ).false G

end
end DerivationHeights
