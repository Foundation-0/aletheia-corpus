/- Reading edition
Defines multihomogeneous alternating forms, their linear group action, coefficient
derivations, slice polynomials and good reduction, stating the algebraic laws, determinant
representations, invariance and generic descent properties as propositions.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements
import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.H.HypersurfaceMetricProofFramework

noncomputable section

open MvPolynomial NumberField Topology SmoothHypersurfaces2
open Filter hiding map

namespace ProjectiveVarieties2

abbrev CoordIndex (s N : ℕ) : Type := Fin (s + 1) × Fin N

abbrev MultiForm (s N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (CoordIndex s N) A

abbrev multiDegreeIndex (s N d : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin s × Fin N)) (s * d))

def multiDegreeSupport (s N d : ℕ) : Finset (CoordIndex s N →₀ ℕ) :=
  (Finset.finsuppAntidiag Finset.univ ((s + 1) * d)).filter fun α => ∀ l, ∑ i, α (l, i) = d

section Defs
variable {s N p : ℕ} {A : Type} [CommRing A]

def linearSubst4 (g : Matrix (Fin N) (Fin N) A) (F : MultiForm s N A) : MultiForm s N A := aeval (fun q => ∑ j, C (g q.2 j) * X (q.1, j)) F

def matrixAction2 (Y : Matrix (Fin N) (Fin N) A) (F : MultiForm s N A) : MultiForm s N A :=
  ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) F)

def derivCoeffs2 {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : MultiForm s N A) : MultiForm s N A :=
  ∑ α ∈ F.support, monomial α (D (F.coeff α))

def coeffEval (F : MultiForm s N A) : MvPolynomial (CoordIndex s N →₀ ℕ) ℤ →+* A := eval₂Hom (Int.castRingHom A) fun α => F.coeff α

def jacobianCoeffMatrix (I : Fin N × Fin N → CoordIndex s N →₀ ℕ) (F : MultiForm s N A) : Matrix (Fin N × Fin N) (Fin N × Fin N) A :=
  Matrix.of fun q r => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)

def IsMultihomogeneous (d : ℕ) (F : MultiForm s N A) : Prop := F.support ⊆ multiDegreeSupport s N d

def components3 (d : ℕ) (F : MultiForm s N A) : multiDegreeIndex s N d → Poly2 N A := fun β =>
  (eval₂ (C.comp C) (fun q : CoordIndex s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F :
    MvPolynomial (Fin s × Fin N) (Poly2 N A)).coeff β.1

def determinantForm (G : Fin (s + 1) → Poly2 N A) : MultiForm s N A := (Matrix.of fun j l => rename (fun i => (l, i)) (G j)).det

def defectIdeal (d : ℕ) (F : MultiForm s N A) : Ideal (Poly2 N A) := hom_isSaturated (gen (components3 d F))

def ofCoeffs2 {d : ℕ} (x : multiDegreeSupport s N d → A) : MultiForm s N A := ∑ α : multiDegreeSupport s N d, monomial α.1 (x α)

variable {K L : Type} [Field K] [Field L]

structure IsNiceForm (n d a b : ℕ) (F : MultiForm s N L) : Prop where
  pos : 0 < d
  ne : F ≠ 0
  isMultihomogeneous_action : IsMultihomogeneous d F
  alt : ∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) F = Equiv.Perm.sign π • F
  rank : Module.finrank L (Submodule.span L (Set.range (components3 d F))) ≤ s + 1
  nice : IsNiceSystem n d a b (components3 d F)
  trans : ∃ I, (jacobianCoeffMatrix I F).det ≠ 0

def GoodReduction3 (c d : ℕ) (O : ValuationSubring L) (F : MultiForm s N L) : Prop :=
  ∃ F₀ : MultiForm s N O, map O.subtype F₀ = F ∧ MinorsNonvanishing c (components3 d F₀) ∧ ∃ I, IsUnit (jacobianCoeffMatrix I F₀).det

def PotentialGoodReduction (c d : ℕ) (O : ValuationSubring K) (F : MultiForm s N K) : Prop :=
  ∃ (F' : MultiForm s N K) (g : GL (Fin N) (AlgebraicClosure K)), GoodReduction3 c d O F' ∧
    map (algebraMap K (AlgebraicClosure K)) F' = linearSubst4 g.val (map (algebraMap K (AlgebraicClosure K)) F)

def NormalizedFrame (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) (F : MultiForm s N L) (g : GL (Fin N) L)
    (I : Fin N × Fin N → CoordIndex s N →₀ ℕ) : Prop := (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) ∧
  (∀ q, (linearSubst4 g.val F).coeff (I q) ∈ (algebraMap k L).range) ∧ O.valuation (jacobianCoeffMatrix I (linearSubst4 g.val F)).det = 1

def IsAdmissibleWeight {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) :
    Prop := (∀ φ, 0 < W φ) ∧ ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ)
  (V : (Fin p → ℂ) → Matrix (Fin p) (Fin p) ℂ), IsOpen U → (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) →
  (∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (Pi.single j 1) = ∑ i, V y j i * Φ y (δ i a)) →
    ContinuousOn (fun y => W (Φ y)) U ∧ ∀ y ∈ U, ∃ c > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ v,
      HasLogSupport (fun t => W (Φ (y' + t • v))) 0 (c * ‖v‖ ^ 2)

def derivationPairing {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : MultiplicationOperatorModel N (multiDegreeIndex s N d)) (F : MultiForm s N A)
    (φ : A →ₐ[k] ℂ) (D : Derivation k A A) : EllTwo :=
  θ (quarterMin (φ : A →+* ℂ) (components3 d F)) (quarterMin (φ : A →+* ℂ) (components3 d (derivCoeffs2 D F)))

def derivativeGramDet {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : MultiplicationOperatorModel N (multiDegreeIndex s N d))
    (δ : Fin p → Derivation k A A) (F : MultiForm s N A) (φ : A →ₐ[k] ℂ) : ℝ := gramDet fun i => derivationPairing d θ F φ (δ i)

def BoundedSizeAfterExtension (c M : ℕ) [NumberField K] (F : MultiForm s N K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
    ∀ α, Size2 (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((linearSubst4 g.val (map (algebraMap K L) F)).coeff α)

end Defs

structure InvariantCertificate (s N c d : ℕ) where
  t : ℕ
  φ : Fin t → MvPolynomial (CoordIndex s N →₀ ℕ) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : MultiForm s N L), IsMultihomogeneous d F →
    (GoodReduction3 c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ l, O.valuation (coeffEval F (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (F : MultiForm s N ℂ) (R : ℝ), IsMultihomogeneous d F → 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    ∀ x ∈ vanishingLocus2 (components3 d F), ‖x‖ = 1 → ∃ (ι : Fin c → multiDegreeIndex s N d) (κ : Fin c → Fin N),
      ‖coeffEval F (φ l)‖ ≤ B * R ^ e * ‖eval x (jacobianMinor (components3 d F) ι κ)‖

def EliminationExists : Prop := ∀ s N c d, Nonempty (InvariantCertificate s N c d)

def ActionLaws : Prop := ∀ (s N : ℕ) (A : Type) [CommRing A] (F : MultiForm s N A), linearSubst4 1 F = F ∧
  (∀ g h, linearSubst4 h (linearSubst4 g F) = linearSubst4 (g * h) F) ∧ (∀ (a : A) g, linearSubst4 g (C a * F) = C a * linearSubst4 g F) ∧
  (∀ d, IsMultihomogeneous d F → (∀ g, IsMultihomogeneous d (linearSubst4 g F)) ∧ (∀ (a : A) g, linearSubst4 (a • g) F = C (a ^ ((s + 1) * d)) * linearSubst4 g F) ∧
    matrixAction2 1 F = C (((s + 1) * d : ℕ) : A) * F ∧ ofCoeffs2 (fun α : multiDegreeSupport s N d => F.coeff α.1) = F) ∧
  (∀ d (x : multiDegreeSupport s N d → A), IsMultihomogeneous d (ofCoeffs2 x) ∧ ∀ α, (ofCoeffs2 x).coeff α.1 = x α) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), (∀ g, map f (linearSubst4 g F) = linearSubst4 (g.map f) (map f F)) ∧
    (∀ Y, map f (matrixAction2 Y F) = matrixAction2 (Y.map f) (map f F)) ∧ (∀ I, jacobianCoeffMatrix I (map f F) = (jacobianCoeffMatrix I F).map f) ∧
    (∀ φ, coeffEval (map f F) φ = f (coeffEval F φ)) ∧ ∀ d, IsMultihomogeneous d F → IsMultihomogeneous d (map f F)) ∧
  (∀ Y I q, (matrixAction2 Y F).coeff (I q) = ∑ r, jacobianCoeffMatrix I F q r * Y r.1 r.2) ∧
  (∀ (g : GL (Fin N) A) Y, matrixAction2 Y (linearSubst4 g.val F) = linearSubst4 g.val (matrixAction2 (g.val * Y * (g⁻¹).val) F)) ∧
  (∀ (S : Subring A) (g : Matrix (Fin N) (Fin N) A), (∀ α, F.coeff α ∈ S) → (∀ i j, g i j ∈ S) →
    ∀ α, (linearSubst4 g F).coeff α ∈ S) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A), (∀ α, (derivCoeffs2 D F).coeff α = D (F.coeff α)) ∧
    (∀ d, IsMultihomogeneous d F → IsMultihomogeneous d (derivCoeffs2 D F)) ∧ (∀ g : Matrix (Fin N) (Fin N) A, derivCoeffs2 D (linearSubst4 g F) =
      linearSubst4 g (derivCoeffs2 D F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * linearSubst4 g (pderiv (l, i) F))) ∧
    ∀ g : GL (Fin N) A, derivCoeffs2 D (linearSubst4 g.val F) = linearSubst4 g.val (derivCoeffs2 D F) + matrixAction2 ((g⁻¹).val * g.val.map D) (linearSubst4 g.val F)

def SlicePolynomialLaws : Prop := ∀ (s N d : ℕ), (∃ e : multiDegreeIndex s N d → (Fin N →₀ ℕ) → CoordIndex s N →₀ ℕ,
    (∀ γ ∈ multiDegreeSupport s N d, ∃ β α, e β α = γ) ∧
    ∀ (A : Type) [CommRing A] (F : MultiForm s N A) β α, (components3 d F β).coeff α = F.coeff (e β α)) ∧
  ∀ (A : Type) [CommRing A] (F : MultiForm s N A), IsMultihomogeneous d F → (∀ β, (components3 d F β).IsHomogeneous d) ∧
    (∀ g : GL (Fin N) A, Submodule.span A (Set.range (components3 d (linearSubst4 g.val F))) =
      Submodule.span A (Set.range fun β => subst g.val (components3 d F β))) ∧
    ∀ Y β, components3 d (matrixAction2 Y F) β - act2 Y (components3 d F β) ∈ Submodule.span A (Set.range (components3 d F))

def DeterminantFormLaws : Prop := ∀ (s N d : ℕ) (A : Type) [CommRing A] (G : Fin (s + 1) → Poly2 N A), (∀ j, (G j).IsHomogeneous d) →
  IsMultihomogeneous d (determinantForm G) ∧ (∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) (determinantForm G) = Equiv.Perm.sign π • determinantForm G) ∧
  (∀ β, components3 d (determinantForm G) β ∈ Submodule.span A (Set.range G)) ∧
  (∀ α j, (determinantForm G).coeff α • G j ∈ Submodule.span A (Set.range (components3 d (determinantForm G)))) ∧
  (∀ α : Fin (s + 1) → Fin N →₀ ℕ, ∃ γ, (determinantForm G).coeff γ = (Matrix.of fun j l => (G j).coeff (α l)).det) ∧
  (∀ M : Matrix (Fin (s + 1)) (Fin (s + 1)) A, determinantForm (fun j => ∑ i, M j i • G i) = C M.det * determinantForm G) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), map f (determinantForm G) = determinantForm (quarterMin f G)) ∧
  (∀ Y, matrixAction2 Y (determinantForm G) = ∑ j, determinantForm (Function.update G j (act2 Y (G j)))) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A),
    derivCoeffs2 D (determinantForm G) = ∑ j, determinantForm (Function.update G j (coeffDerivation2 D (G j)))

def DeterminantRepresentation : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : MultiForm s N L), IsNiceForm n d a b F →
  ∃ G : Fin (s + 1) → Poly2 N L, F = determinantForm G ∧ ∀ f, f ∈ Submodule.span L (Set.range G) ↔ f ∈ defectIdeal d F ∧ f.IsHomogeneous d

def NiceFormInvariance : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : MultiForm s N K),
  (IsNiceForm n d a b F → (∀ g : GL (Fin N) K, IsNiceForm n d a b (linearSubst4 g.val F) ∧ defectIdeal d (linearSubst4 g.val F) = move g (defectIdeal d F)) ∧
    (∀ u : Kˣ, IsNiceForm n d a b (C (u : K) * F) ∧ defectIdeal d (C (u : K) * F) = defectIdeal d F) ∧ GoodReduction3 (N - (n + 1)) d ⊤ F) ∧
  ∀ (L : Type) [Field L] (φ : K →+* L), IsNiceForm n d a b (map φ F) ↔ IsNiceForm n d a b F

def NiceFormGenericDescent : Prop := ∀ (s N n d a b : ℕ) (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] (F : MultiForm s N A), IsMultihomogeneous d F →
    HoldsGenerically A fun _ _ φ => IsNiceForm n d a b (map φ F) → IsNiceForm n d a b (map (algebraMap A E) F)

def GoodReductionGLInvariant : Prop := ∀ (s N c d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MultiForm s N L) (g : GL (Fin N) L),
  IsMultihomogeneous d F → (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → GoodReduction3 c d O F → GoodReduction3 c d O (linearSubst4 g.val F)

def DerivationIsMatrixAction : Prop := ∀ (s N n d a b : ℕ) (k E : Type) [Field k] [Field E] [CharZero E] [Algebra k E] (F : MultiForm s N E)
  (D : Derivation k E E), IsNiceForm n d a b F → IsLocalRepresentative (components3 d F) (components3 d (derivCoeffs2 D F)) → ∃ Y, derivCoeffs2 D F = matrixAction2 Y F

def NormalizedFrameExists : Prop := ∀ (s N c d : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (F : MultiForm s N L), Over k O → GoodReduction3 c d O F → ∃ g I, NormalizedFrame k O F g I

def FrameDerivationRigidity : Prop := ∀ (s N : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (F : MultiForm s N L) (g : GL (Fin N) L) (I : Fin N × Fin N → CoordIndex s N →₀ ℕ), NormalizedFrame k O F g I →
  (∀ α, F.coeff α ∈ O) → (∀ α, ∃ c : (CoordIndex s N →₀ ℕ) → L, (∀ β, c β ∈ O) ∧ ∀ D : Derivation k L L,
      D ((linearSubst4 g.val F).coeff α) = ∑ β ∈ F.support, c β * D (F.coeff β)) ∧
    (∀ D : Derivation k L L, derivCoeffs2 D F = 0 → ∀ i j, D (g.val i j) = 0) ∧
    ∀ (D : Derivation k L L) Y, derivCoeffs2 D (linearSubst4 g.val F) = matrixAction2 Y (linearSubst4 g.val F) → derivCoeffs2 D (linearSubst4 g.val F) = 0

def Base : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : MultiForm s N K),
  GoodReduction3 c d ⊤ (map (algebraMap K (AlgebraicClosure K)) F) →
  ∃ (p : ℕ) (τ : Fin p → K) (g : GL (Fin N) (AlgebraicClosure K)) (I : Fin N × Fin N → CoordIndex s N →₀ ℕ),
    AlgebraicIndependent k τ ∧ NormalizedFrame k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) g I ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ a, D (algebraMap K _ (τ a)) = 0) ↔
        derivCoeffs2 D (linearSubst4 g.val (map (algebraMap K (AlgebraicClosure K)) F)) = 0

def FiniteLogReductionCharts : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : MultiForm s N K)
  (𝒯 : Set (Set K)), IsMultihomogeneous d F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → PotentialGoodReduction c d O F) →
    ∃ (q : ℕ) (g : Fin q → GL (Fin N) (AlgebraicClosure K)),
      (∀ j, ∃ I, NormalizedFrame k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) (g j) I) ∧
      ∀ O : ValuationSubring (AlgebraicClosure K), Over k O → (∃ T ∈ 𝒯, T ⊆ O.comap (algebraMap K _)) → ∃ j,
        GoodReduction3 c d O (linearSubst4 (g j).val (map (algebraMap K (AlgebraicClosure K)) F)) ∧
        ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O.comap (algebraMap K _)).valuation (z i) = 1) ∧
          ∀ α, ∃ c : Fin q' → AlgebraicClosure K, (∀ i, c i ∈ O) ∧
            ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
              D ((linearSubst4 (g j).val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α) =
                ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

end ProjectiveVarieties2
