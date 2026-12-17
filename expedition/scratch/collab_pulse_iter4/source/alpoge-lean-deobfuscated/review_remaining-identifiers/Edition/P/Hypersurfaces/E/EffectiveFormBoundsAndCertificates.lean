/- Reading edition
Defines bounded polynomial expressions, Jacobian certificates, elimination identities, and
the arithmetic and computability hypotheses used to derive effective bounds for forms.
-/

import P.Hypersurfaces.E.EffectiveHeightAndOrbitStatements
import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module
open Filter hiding map

namespace SmoothHypersurfaces2.Vojta

section Interpolation4
variable {ι κ L : Type} [Fintype ι] [Field L] {p c : ℕ}

def wordPolynomial {b : ℕ} (a : (Fin b → Option ι) → ℤ) : MvPolynomial ι ℤ := ∑ w, C (a w) * ∏ j, (w j).elim 1 X

def HasBoundedWordRepresentation (b : ℕ) (P : MvPolynomial ι ℤ) : Prop := ∃ a : (Fin b → Option ι) → ℤ, (∀ w, (a w).natAbs ≤ b) ∧ P = wordPolynomial a

def Val (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ P, HasBoundedWordRepresentation b P ∧ aeval y P = t

def HasBoundedRationalExpression (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ s, s ≠ 0 ∧ Val b y s ∧ Val b y (s * t)

def HasBoundedAlgebraicRelation (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ a : Fin b → L, a ≠ 0 ∧ (∀ k, Val b y (a k)) ∧ ∑ k, a k * t ^ (k : ℕ) = 0

def GridBoundary (E : ℕ) (τ : ι → L) : Prop := ∀ P, HasBoundedWordRepresentation E P → aeval τ P = 0 → P = 0

def HasBoundedImplicitDerivative (b : ℕ) (τ : ι → L) (u : L) (v : ι → L) : Prop := ∃ R : MvPolynomial (Option ι) ℤ, HasBoundedWordRepresentation b R ∧
  aeval (fun o : Option ι => o.elim u τ) R = 0 ∧ aeval (fun o : Option ι => o.elim u τ) (pderiv none R) ≠ 0 ∧
    ∀ a, aeval (fun o : Option ι => o.elim u τ) (pderiv (some a) R) +
      v a * aeval (fun o : Option ι => o.elim u τ) (pderiv none R) = 0

def RestrictsWithDiagonal (b : ℕ) (y : ι → L) (h h' : Fin c → κ → L) : Prop := ∀ k : Fin c → κ, ∃ N ≤ b, 0 < N ∧ ∃ Q : Fin c → L,
  (∀ j, Val b (Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j))) (Q j)) ∧ (N : L) = ∑ j, h j (k j) * Q j

def base_scale_input (u : Fin p → L) (v : Fin p → Fin p → L) : L := (Matrix.of fun a i => v a i / u i).det

def scaledAndReciprocalFamily (s : L) (τ u : Fin p → L) (ξ : L) : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p) → L :=
  Sum.elim (fun i => s / i.elim 1 τ) fun o => o.elim ξ⁻¹ (Sum.elim u fun i => (u i)⁻¹)

def HasBoundedJacobianData (E b : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ c ≤ b, ∃ m ≤ b, ∃ (u : Fin c → Fin p → L)
  (v : Fin c → Fin p → Fin p → L) (ξ : Fin c → L) (f : L), GridBoundary E τ ∧ f ≠ 0 ∧ HasBoundedRationalExpression b y f ∧ (∀ a, τ a ≠ 0 ∧ HasBoundedRationalExpression b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ base_scale_input (u j) (v j) ≠ 0 ∧ HasBoundedRationalExpression b y (ξ j) ∧ ∀ i, HasBoundedRationalExpression b y (u j i) ∧ HasBoundedImplicitDerivative b τ (u j i) fun a => v j a i) ∧
  RestrictsWithDiagonal b (fun _ : Unit => (0 : L)) (fun j (i : Option (Fin p)) => base_scale_input (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  RestrictsWithDiagonal b y (fun j => scaledAndReciprocalFamily ((base_scale_input (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

def HasBoundedFormRepresentation {n : ℕ} (E b : ℕ) (F : MvPolynomial (Fin n) L) (y : ι → L) : Prop := ∃ p ≤ b, ∃ τ : Fin p → L,
  HasBoundedJacobianData E b y τ ∧ ∃ g g' : Matrix (Fin n) (Fin n) L, g * g' = 1 ∧ (∀ i j, HasBoundedAlgebraicRelation b y (g i j)) ∧
    ∀ α, HasBoundedAlgebraicRelation b τ ((subst g F).coeff α)

end Interpolation4

abbrev FormCertificateIndex (n d N : ℕ) : Type := (Fin d → Fin n) ⊕ (Fin n × Fin n) × (Fin N → Option (Fin n))

section
variable {n d N : ℕ} {A : Type} [CommRing A]

def formOfCoefficients (y : FormCertificateIndex n d N → A) : MvPolynomial (Fin n) A := ∑ w : Fin d → Fin n, C (y (.inl w)) * ∏ j, X (w j)

def jacobianMultiplier (y : FormCertificateIndex n d N → A) (i j : Fin n) : MvPolynomial (Fin n) A :=
  ∑ w : Fin N → Option (Fin n), C (y (.inr ((i, j), w))) * ∏ k, (w k).elim 1 X

def HasJacobianPowerIdentity (y : FormCertificateIndex n d N → A) : Prop := ∀ i, X i ^ N = ∑ j, jacobianMultiplier y i j * pderiv j (formOfCoefficients y)
end

def HasComputableWitness (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, P σ (c σ)

def ArithmeticComputability2 : Prop := ∀ f g : ℕ → ℕ, (Primrec f → Primrec g → (Primrec fun σ => f σ + g σ) ∧ (Primrec fun σ => f σ * g σ) ∧
    (Primrec fun σ => f σ ^ g σ) ∧ Primrec fun σ => (f σ).factorial) ∧ (Computable f → Computable g →
  (Computable fun σ => f σ + g σ) ∧ (Computable fun σ => f σ * g σ) ∧ (Computable fun σ => f σ ^ g σ) ∧
    Computable fun σ => (f σ).factorial)

def WordPolynomialBounds : Prop := ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι ℤ) (b : ℕ),
  (P.totalDegree ≤ b → (∀ α, (P.coeff α).natAbs ≤ b) → HasBoundedWordRepresentation b P) ∧ (∀ᶠ b' in atTop, HasBoundedWordRepresentation b' P) ∧ (HasBoundedWordRepresentation b P →
    (∀ b', b ≤ b' → HasBoundedWordRepresentation b' P) ∧ P.totalDegree ≤ b ∧ ∑ α ∈ P.support, (P.coeff α).natAbs ≤ b * (Fintype.card ι + 1) ^ b)

def Sized2 : Prop := ∀ (ι L : Type) [Fintype ι] [Field L] [CharZero L] (y : ι → L) (t : L),
  (t ∈ IntermediateField.adjoin ℚ (Set.range y) → ∀ᶠ b in atTop, HasBoundedRationalExpression b y t) ∧
  (IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) t → (∀ᶠ b in atTop, HasBoundedAlgebraicRelation b y t) ∧
    ∀ [DecidableEq ι] (D : ι → Derivation ℚ L L), (∀ a i, D a (y i) = if a = i then 1 else 0) →
      ∀ᶠ b in atTop, HasBoundedImplicitDerivative b y t fun a => D a t)

def HeightTransfer2 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E b p : ℕ) (y : ι → K),
  (∀ t, HasBoundedAlgebraicRelation b (φ ∘ y) (φ t) ↔ HasBoundedAlgebraicRelation b y t) ∧ ∀ τ' : Fin p → L, HasBoundedJacobianData E b (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ HasBoundedJacobianData E b y τ

def DiagonalAbsoluteValueBounds : Prop := ∀ (ι κ L : Type) [Fintype ι] [Field L] [CharZero L] (b c : ℕ) (y : ι → L) (h h' : Fin c → κ → L)
  (w : AbsoluteValue L ℝ), RestrictsWithDiagonal b y h h' → (∀ i, w (y i) ≤ 1) →
  (IsNonarchimedean w → ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k)) ∧
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → ∃ j, ∀ k, w (h' j k) ≤ 1 →
      1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k))

def DiagonalRestrictionOfValuations : Prop := ∀ (ι κ L : Type) [Fintype ι] [Finite κ] [Field L] [CharZero L] (c : ℕ) (y : ι → L)
  (h h' : Fin c → κ → L), (∀ O : ValuationSubring L, Over ℚ O → (∀ i, y i ∈ O) →
    ∃ j, ∀ k, h' j k ∈ O → 1 ≤ O.valuation (h j k)) → ∀ᶠ b in atTop, RestrictsWithDiagonal b y h h'

def CellDecomposition : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K) (f : K),
  AlgebraicIndependent ℚ τ → (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * one2 τ i * ρ ^ m ∈ O) →
  ∃ (c : ℕ) (u : Fin c → Fin p → K) (ξ : Fin c → K) (D : Fin c → Fin p → Derivation ℚ K K),
    (∀ j, ξ j ≠ 0 ∧ base_scale_input (u j) (fun a i => D j a (u j i)) ≠ 0 ∧ (∀ a i, D j a (τ i) = if a = i then 1 else 0) ∧
      ∀ i, u j i ∈ IntermediateField.adjoin ℚ (Set.range τ)) ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ j, ξ j ∈ O ∧
      (∀ i, f * one2 τ i / (base_scale_input (u j) (fun a i => D j a (u j i)) * ξ j) ^ m ∈ O) ∧
        ((∀ i, y i ∈ O) → O.valuation (ξ j) < 1 ∨ ∀ i, O.valuation (u j i) = 1)

def JacobianDataOfFrames : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (f : K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * one2 τ i * ρ ^ m ∈ O) →
      ∀ᶠ b in atTop, ∀ E, HasBoundedJacobianData E b y τ

def JacobianEncodingProperties : Prop := ∀ (n d N : ℕ) (A : Type) [CommRing A], (∀ y : FormCertificateIndex n d N → A, (formOfCoefficients y).IsHomogeneous d ∧
    (HasJacobianPowerIdentity y → IsSmoothForm2 (formOfCoefficients y)) ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), formOfCoefficients (φ ∘ y) = map φ (formOfCoefficients y) ∧
      (HasJacobianPowerIdentity y → HasJacobianPowerIdentity (φ ∘ y)) ∧ (Function.Injective φ → HasJacobianPowerIdentity (φ ∘ y) → HasJacobianPowerIdentity y)) ∧
  ∀ (F : MvPolynomial (Fin n) A) (G : Fin n → Fin n → MvPolynomial (Fin n) A), F.IsHomogeneous d →
    (∀ i j, (G i j).totalDegree ≤ N) → ∃ y : FormCertificateIndex n d N → A, formOfCoefficients y = F ∧ jacobianMultiplier y = G

def HasEventualBound : Prop := ∀ (n d N : ℕ) (y : FormCertificateIndex n d N → ℂ), 3 ≤ d → HasJacobianPowerIdentity y → ∀ᶠ b in atTop, ∀ E, HasBoundedFormRepresentation E b (formOfCoefficients y) y

def ComputableFormRepresentationBound : Prop := ∀ E : ℕ → ℕ, Primrec E → HasComputableWitness fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ N ≤ σ, ∀ y : FormCertificateIndex n d N → ℂ,
  3 ≤ d → HasJacobianPowerIdentity y → ∃ b ≤ c, HasBoundedFormRepresentation (E b) b (formOfCoefficients y) y

def ImplicitDerivativeHeightBound : Prop := ∀ (b : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (τ : ι → K) (u : K) (v : ι → K),
  HasBoundedImplicitDerivative b τ u v → Height.logHeight₁ u ≤ b * ∑ a, Height.logHeight₁ (τ a) + finrank ℚ K * (b * (Fintype.card ι + 4))

def JacobianParameterHeightBound : Prop := ∃ E : ℕ → ℕ, Primrec E ∧ HasComputableWitness fun σ c => ∀ (b p N : ℕ) (ι K : Type) [Fintype ι] [Field K]
  [NumberField K] (y : ι → K) (τ : Fin p → K), b ≤ σ → p ≤ b → 0 < N → HasBoundedJacobianData (E b) b y τ →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ (2 * finrank ℚ K) ^ c * (1 + Real.log N + Real.log |(discr K : ℝ)|)

def UniformIdealPowerBound : Prop := ∀ (n e : ℕ) (L : Type) [Field L] (P : Fin n → MvPolynomial (Fin n) L), 0 < e →
  (∀ j, (P j).IsHomogeneous e) → (∀ i, ∃ k : ℕ, X i ^ k ∈ Ideal.span (Set.range P)) →
    ∀ i, X i ^ (n * e + 1) ^ n ∈ Ideal.span (Set.range P)

def EffectiveEliminationBounds : Prop := HasComputableWitness fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∃ e : InvariantCertificate n d, e.N ≤ c ∧ d ≤ e.N ∧
  (∀ l i j, (e.G l i j).IsHomogeneous (e.N - (d - 1))) ∧ ∀ (F : ComplexPolynomial n) (H : ℝ), 1 ≤ H → (∀ α, ‖F.coeff α‖ ≤ H) →
    ∀ l, ‖val F (e.φ l)‖ ≤ c * H ^ c ∧ ∀ i j β, ‖val F ((e.G l i j).coeff β)‖ ≤ c * H ^ c

def IntegralJacobianEncoding : Prop := ∀ (n d N : ℕ) (e : InvariantCertificate n d) (K : Type) [Field K] [CharZero K] (F : MvPolynomial (Fin n) K), 0 < d →
  0 < N → (∀ l i j, (e.G l i j).totalDegree ≤ e.N) → F.IsHomogeneous d → GoodReductionAwayFrom N F → ∃ y : FormCertificateIndex n d e.N → K,
    formOfCoefficients y = F ∧ HasJacobianPowerIdentity y ∧ ∀ O : ValuationSubring K, O.valuation ((N * d : ℕ) : K) = 1 → ∀ i, y i ∈ O

def rowSchedule (c r : ℕ) (H : ℝ) : ℝ := (2 * H) ^ (2 * r) ^ c

def HeightScaleEstimates : Prop := ∀ (c c' r r' k : ℕ) (H H' : ℝ), 1 ≤ r → 1 ≤ H → H ≤ rowSchedule c r H ∧ (k : ℝ) ≤ rowSchedule k r H ∧
  (c ≤ c' → r ≤ r' → H ≤ H' → rowSchedule c r H ≤ rowSchedule c' r' H') ∧ rowSchedule c r H * rowSchedule c' r H ≤ rowSchedule (c + c' + 1) r H ∧
  rowSchedule c r H ^ k ≤ rowSchedule (c + k) r H ∧ rowSchedule c r H ^ r ≤ rowSchedule (c + 1) r H ∧
  (r' ≤ k * r → rowSchedule c r' (rowSchedule c' r H) ≤ rowSchedule (c * (k + 1) + c' + 1) r H ∧ (r'.factorial : ℝ) ≤ rowSchedule (2 * k + 2) r H) ∧
  Real.exp ((2 * r) ^ c * (1 + Real.log H)) ≤ rowSchedule (c + 1) r H ∧ r * Real.log (rowSchedule c r H) ≤ (2 * r) ^ (c + 1) * (1 + Real.log H)

def AnnihilatedElementSizeBound : Prop := HasComputableWitness fun σ c => ∀ b ≤ σ, ∀ p ≤ σ, ∀ (L : Type) [Field L] [NumberField L] (a : Fin p → L) (y : L)
  (H : ℝ), 1 ≤ H → (∀ i, Size2 H (a i)) → HasBoundedAlgebraicRelation b a y → Size2 (rowSchedule c (finrank ℚ L) H) y

def FormSizeBoundOverExtension : Prop := HasComputableWitness fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → GoodReductionAwayFrom N F →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin n) L), finrank ℚ L ≤ c * finrank ℚ K ∧
      ∀ α, Size2 (rowSchedule c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val (map (algebraMap K L) F)).coeff α)

def ScaledFormChainBound : Prop := HasComputableWitness fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∀ (L : Type) [Field L] [NumberField L]
  (F : MvPolynomial (Fin n) L) (H : ℝ), 1 ≤ H → F.IsHomogeneous d → IsSmoothForm2 F → (∀ α, Size2 H (F.coeff α)) →
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ rowSchedule c (finrank ℚ L) H ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      ShiftChainCondition d D (rowSchedule c (finrank ℚ L) H) (map (algebraMap L L') (C ((b : L) ^ d) * F))

def ComplexSubstitutionBounds2 : Prop := HasComputableWitness fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ (F : ComplexPolynomial n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
  (∀ g : GL (Fin n) ℂ, 3 ≤ d → HasCoeffAndGradientBounds d H F → HasCoeffAndGradientBounds d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c * H ^ 2) ∧
    ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) →
      ∀ α, ‖(subst g F).coeff α‖ ≤ c * H * B ^ d

def LatticeBasisCoordinateBound2 : Prop := ∀ (m : ℕ) (M V : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) →
    ∃ b : Basis (Fin m) ℤ M, ∀ x j, |(b.repr x j : ℝ)| ≤ (6 * m + 13) ^ m * ‖Q x‖

def GaloisMatrixDescentBound : Prop := HasComputableWitness fun σ c => ∀ n ≤ σ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois ℚ L] (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), 0 < b → 0 < N →
  (∀ (s : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map s) i j) ∧
    ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map s) i j)‖ ≤ B) →
  (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
    ∃ γ : GL (Fin n) K, ∀ i j,
      IntegralSize (rowSchedule c (finrank ℚ K) 1 * finrank ℚ L ^ 4 * b * N * |(discr K : ℝ)| * B)
        (((g⁻¹).val * γ.val.map (algebraMap K L)) i j)

def LocalMatrixApproximationBound : Prop := HasComputableWitness fun σ c => ∀ n ≤ σ, ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → GL (Fin n) K), (∀ v ∉ S, g v = 1) →
    ∃ (γ : GL (Fin n) K) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ rowSchedule c (finrank ℚ K) |(discr K : ℝ)| ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      v.valuation K (((g v)⁻¹ * γ).val i j) ≤ 1 ∧ v.valuation K ((b : K) * (γ⁻¹ * g v).val i j) ≤ 1

def FormSizeBoundOverBase : Prop := HasComputableWitness fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → GoodReductionAwayFrom N F →
    ∃ g : GL (Fin n) K, ∀ α, IntegralSize (rowSchedule c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α)

def BoundedHeightCounting : Prop := ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset K, (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * B) ∧ ∀ x : K, Height.logHeight₁ x ≤ B → x ∈ T

structure EffectiveFormIngredients : Prop where
  C0 : ArithmeticComputability2
  C1 : WordPolynomialBounds
  hTwoLeC : WordPolynomialBounds → Sized2
  FieldEmbeddingTransfer : HeightTransfer2
  DiagonalAbsoluteValueEstimates : WordPolynomialBounds → DiagonalAbsoluteValueBounds
  ValuativeCertificate : WordPolynomialBounds → DiagonalRestrictionOfValuations
  growthStatement : Sized2 → DiagonalRestrictionOfValuations → CellDecomposition → JacobianDataOfFrames
  jacobian_encoding : JacobianEncodingProperties
  EventualFormRepresentation : SubstitutionLaws → UniformFrameExistence → Sized2 → HeightTransfer2 → JacobianDataOfFrames → JacobianEncodingProperties → HasEventualBound
  InertiaFiniteness : WordPolynomialBounds → ImplicitDerivativeHeightBound
  D_one_pos : HeightScaleEstimates
  D1 : UniformIdealPowerBound
  D2 : ArithmeticComputability2 → UniformIdealPowerBound → EffectiveEliminationBounds
  integral_jacobian_encoding : SubstitutionLaws → GoodReductionCriterion → JacobianEncodingProperties → IntegralJacobianEncoding
  SizeArithmetic : ArithmeticComputability2 → HeightScaleEstimates → WordPolynomialBounds → AnnihilatedElementSizeBound
  annihilated_size_bound : ArithmeticComputability2 → HeightScaleEstimates → SubstitutionLaws → SizeHeightComparison → HeightTransfer2 → JacobianEncodingProperties → ComputableFormRepresentationBound → JacobianParameterHeightBound → EffectiveEliminationBounds → IntegralJacobianEncoding → AnnihilatedElementSizeBound → FormSizeBoundOverExtension
  ScaledFormElimination : ArithmeticComputability2 → HeightScaleEstimates → EffectiveEliminationBounds → SubstitutionLaws → ValuationIntegralityCriteria → ScaledFormChainBound
  hUPowFive : ArithmeticComputability2 → SubstitutionLaws → ComplexSubstitutionBounds2
  LatticeBound : LatticeBasisCoordinateBound2
  GaloisMatrixDescent : ArithmeticComputability2 → HeightScaleEstimates → ValuationIntegralityCriteria → LatticeBasisCoordinateBound2 → TraceDualDenominatorBounds → TracePairingEmbeddingBound → GaloisMatrixDescentBound
  arithmeticConsequence : ArithmeticComputability2 → HeightScaleEstimates → LocalMatrixApproximationBound
  FormCoefficientDescent : ArithmeticComputability2 → HeightScaleEstimates → SubstitutionLaws → ValuationIntegralityCriteria → SizeHeightComparison → ScaledFormChainBound → ValuationChangeOfVariablesBounds → ComplexSubstitutionBounds2 → GaloisMatrixDescentBound → FormSizeBoundOverExtension → FormSizeBoundOverBase
  hUExp : ArithmeticComputability2 → HeightScaleEstimates → SubstitutionLaws → ValuationIntegralityCriteria → SizeHeightComparison → FormSizeBoundOverBase → SIntegralFormHeightBound
  hPowPos5 : ArithmeticComputability2 → HeightScaleEstimates → SubstitutionLaws → ValuationIntegralityCriteria → ScaledFormChainBound → ValuationChangeOfVariablesBounds → ComplexSubstitutionBounds2 → LatticeBasisCoordinateBound2 → FormSizeBoundOverBase → IntegerFormCoefficientBound
  hUPowFifteen : ArithmeticComputability2 → HeightScaleEstimates → EliminationExists → SubstitutionLaws → GoodReductionCriterion → ValuationIntegralityCriteria → SizeHeightComparison → LocalMatrixApproximationBound → FormSizeBoundOverBase → Szpiro2
  NorthcottCounting : SizeHeightComparison → BoundedHeightCounting
  FormCounting : ArithmeticComputability2 → BoundedHeightCounting → Szpiro2 → Count2

end SmoothHypersurfaces2.Vojta
