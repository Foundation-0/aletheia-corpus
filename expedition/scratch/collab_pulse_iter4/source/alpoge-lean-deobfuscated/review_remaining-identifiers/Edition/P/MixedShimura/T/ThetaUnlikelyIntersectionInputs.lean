/- Reading edition
Defines theta function values with characteristics, transcendence degrees of coordinate
ratios, and a collection of analytic, Galois transport and algebraic independence
hypotheses used as inputs for unlikely intersection arguments.
-/

import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev UpperIndex (r : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2}
def realOrder (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def lowerTail (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * realOrder τ (x + y)
def eval2 (M : ℕ) (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) (c : LayeredIndex g M) : ℂ := lowerTail τ (fun i => ((c i : ℕ) : ℝ) / M) y
def kerFixedField {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
def IsRatioAlgebraic {κ κ' : Type} (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ) : Prop := ∀ c₀ c, IsAlgebraic (kerFixedField K x) (y c / y c₀)
def growthRate {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ :=
  sSup {n | ∃ (c₀ : κ) (j : Fin n → κ), AlgebraicIndependent K fun i => x (j i) / x c₀}
def IsAdapted {M : ℕ} (𝒯 : Finset (Finset (LayeredIndex g M))) (x : PreservesUpper g r M → ℂ) : Prop :=
  (∃ T ∈ 𝒯, ∏ c ∈ T, x (none, c) ≠ 0) ∧ ∀ o, ∃ c, x (o, c) ≠ 0
def ThetaValuesTwoSidedBound (g M : ℕ) (c : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : CoordinateFamily g, IsReduced3 c τ → ∀ y,
  Real.exp (-(C * (1 + imaginaryTrace τ))) ≤ ‖eval2 M τ y‖ ∧ ‖eval2 M τ y‖ ≤ C
structure Good (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (LayeredIndex g M))) : Prop where
  grading_rep : GradingRep g M 𝒯
  red : 0 < c ∧ ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ)
  base : Base g M c 𝒯
  low : ThetaValuesTwoSidedBound g M c
  is_galois_of_algebraic_alg_closed : NormalizedThetaGaloisAtLevel g M
structure ThetaFamilyStructure (g r M : ℕ) (𝒯 : Finset (Finset (LayeredIndex g M))) : Prop where
  off : ∀ T ∈ siegelBlockMatrices g r, IsAdapted 𝒯 (co M T)
  mono : ∃ e : ℕ, 0 < e ∧ ∀ γ : SubFamily (g + r), FixesLowVectors γ → ∃ (π : UpperIndex r → LayeredIndex g M ≃ LayeredIndex g M) (ζ : PreservesUpper g r M → ℂ),
    (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧ ∀ T ∈ siegelBlockMatrices g r, ∃ s : ℂ,
      s ^ (2 * e) = (den γ.1 T).det ^ e ∧ ∀ k, co M (act2 γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k
  mem : ∀ γ, γ ∈ degree_closure_realization g r M ↔ FixesLowVectors γ ∧ ∀ T ∈ siegelBlockMatrices g r, NonzeroScalarProportional (co M T) (co M (act2 γ.1 T))
  fin : ∃ G : Finset (SubFamily (g + r)), ∀ γ, FixesLowVectors γ → (∀ δ ∈ degree_closure_realization g r M, γ * δ * γ⁻¹ ∈ degree_closure_realization g r M) ∧
    ∃ γ' ∈ G, FixesLowVectors γ' ∧ γ'⁻¹ * γ ∈ degree_closure_realization g r M
  hLiftCongr : ∀ γ ∈ degree_closure_realization g r M, (CongruentMod (2 * M) (castBlock γ.1) 1 ∨ r = 0 ∧ CongruentMod (2 * M) (castBlock γ.1) (-1)) ∧
    ∀ i j, (M : ℤ) ∣ γ.1 (e3 g r (.inl i)) (.inr (Fin.natAdd g j))
  sep : ∀ T ∈ siegelBlockMatrices g r, ∀ T' ∈ siegelBlockMatrices g r, NonzeroScalarProportional (co M T) (co M T') → ∃ γ ∈ degree_closure_realization g r M, T' = act2 γ.1 T
  theta_tangent_eq_zero_of_proportional : ∀ T ∈ siegelBlockMatrices g r, ∀ (Δ : CoordinateFamily (g + r)) (s : ℂ), Δ.IsSymm →
    (∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) → Δ = 0
  tagCoordMap : ∃ C : ℝ, ∀ T ∈ siegelBlockMatrices g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ∀ i j, |(hSignSq T i j).im| ≤ C * Real.log X
  proper : ∀ K : Set (PreservesUpper g r M → ℂ), IsCompact K → (∀ x ∈ K, IsAdapted 𝒯 x) → ∃ K' ⊆ siegelBlockMatrices g r, IsCompact K' ∧
    ∀ T ∈ siegelBlockMatrices g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ orbitSet (degree_closure_realization g r M) K'
structure coefficientSpace (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → PreservesUpper g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → PreservesUpper g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, IsWeightCompatible (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def coefficientSpace.CoordPolynomial {M : ℕ} {𝔲 : Sub r} (Z : coefficientSpace g r M 𝔲) : Set (CoordinateFamily (g + r)) :=
  {T ∈ siegelBlockMatrices g r | ∀ i, monomialMap Z.β (co M T) i ≠ 0 ∧ monomialMap Z.β' (co M T) i ≠ 0}
def coefficientSpace.Z {M : ℕ} {𝔲 : Sub r} (Z : coefficientSpace g r M 𝔲) : Set (CoordinateFamily (g + r)) :=
  {T ∈ siegelBlockMatrices g r | monomialMap Z.β (co M T) = monomialMap Z.β' (co M T)}

def RelativeScaledBasisBound : Prop := ∀ g M, 0 < M → 2 ∣ M → ∀ τ ∈ siegelProof g, (∀ y, eval2 M τ y ≠ 0) ∧
  (∀ y y', NonzeroScalarProportional (eval2 M τ y) (eval2 M τ y') → ∃ l : SymplecticIndex g → ℤ, y' = y + fun i => (M : ℝ) * l i) ∧
  (∀ (y η : SymplecticIndex g → ℝ) (s : ℂ), (∀ c, HasDerivAt (fun t : ℝ => eval2 M τ (y + t • η) c) (s * eval2 M τ y c) 0) → η = 0) ∧
  ∀ x : LayeredIndex g M → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (LayeredIndex g M) ℂ), P.IsHomogeneous k →
    (∀ y, eval (eval2 M τ y) P = 0) → eval x P = 0) → ∃ y, NonzeroScalarProportional (eval2 M τ y) x
def hBOne : Prop := ∀ g r, (∀ T ∈ siegelBlockMatrices g r, (∀ (x : SymplecticIndex g → ℚ) (b m : Fin r → ℚ),
    rankStructure T (Sum.elim x (Sum.elim b (-m)) ∘ (e3 g r).symm) = lowerTail (tau2 T) (fun i => x i) (lowerUnit T *ᵥ fun j => m j) *
      ex ((fun j => (m j : ℂ)) ⬝ᵥ (hSignSq T *ᵥ (fun j => (m j : ℂ)) + fun j => (b j : ℂ)) / 2)) ∧
    (∀ y b c, c.IsSymm → rankStructure (rationalSymplecticAction (jacobiBlockMatrix 1 b c) T) (jacobiBlockMatrix 1 b c *ᵥ y) = rankStructure T y) ∧
    (∀ y, AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => rankStructure (Matrix.of T') y) T) ∧
    ∀ M k, co M T k = eval2 M (tau2 T) (lowerUnit T *ᵥ fun j => pairIndicator k.1 j) k.2 *
      ex ((fun j => (pairIndicator k.1 j : ℂ)) ⬝ᵥ hSignSq T *ᵥ (fun j => (pairIndicator k.1 j : ℂ)) / 2) ∧ co M T (none, k.2) = thetaConstantAtLevel M (tau2 T) k.2) ∧
  ∀ g₁ r₁ M, ∃ (π₁ : PreservesUpper (g₁ + g) (r₁ + r) M → PreservesUpper g₁ r₁ M) (π₂ : PreservesUpper (g₁ + g) (r₁ + r) M → PreservesUpper g r M),
    (∀ s ∈ siegelBlockMatrices g₁ r₁, ∀ T ∈ siegelBlockMatrices g r, ∀ k, co M (reindexedBlockDiagonal s T) k = co M s (π₁ k) * co M T (π₂ k)) ∧
    ∀ k₁ k₂, k₁.1 = none ∨ k₂.1 = none → ∃ k, π₁ k = k₁ ∧ π₂ k = k₂
def DuplicationModelHeightLowerBound : Prop := ∀ g (c : ℝ), 0 < c → EventuallyOnPositiveMultiples fun M => ThetaValuesTwoSidedBound g M c
def unipotentGrowth : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ c 𝒯, Good g M c 𝒯
def ThetaTransformationLaw : Prop := ∀ g (γ : SubFamily g), ∃ e : SymplecticIndex g → ℤ, (CongruentMod 2 γ.1 1 → e = 0) ∧ ∀ τ ∈ siegelProof g, ∃ s : ℂ, s ≠ 0 ∧
  ∀ y, realOrder (act2 γ.1 τ) (toR (intToRat γ.1) *ᵥ y) = s * lowerTail τ (fun i => (e i : ℝ) / 2) y
def isBoundedMeasurable2 : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ThetaFamilyStructure g r M 𝒯

def GaloisTransportUnique : Prop := ∀ g r σ (T T' T'' : CoordinateFamily (g + r)) u u'' α, IsLowFixingSymplectic α → GaloisThetaTransport2 σ T T' u → GaloisThetaTransport2 σ (rationalSymplecticAction α T) T'' u'' →
  ∃ β, IsLowFixingSymplectic β ∧ IsRationallyIntertwined u u'' α β ∧ T'' = rationalSymplecticAction β T'
def GaloisTransportGroupoid : Prop := ∀ g r, (∀ σ (T T' : CoordinateFamily (g + r)) u, GaloisThetaTransport2 σ T T' u →
    (∃ u', GaloisThetaTransport2 σ.symm T' T u' ∧ ∀ N, 0 < N → CongruentMod N (u' N * u N) 1) ∧
    (∀ σ' T'' u', GaloisThetaTransport2 σ' T' T'' u' → GaloisThetaTransport2 (σ.trans σ') T T'' fun N => u' N * u N) ∧
    (∀ g₁ r₁ (s s' : CoordinateFamily (g₁ + r₁)) u₁, GaloisThetaTransport2 σ s s' u₁ → GaloisThetaTransport2 σ (reindexedBlockDiagonal s T) (reindexedBlockDiagonal s' T') fun N => left_auxiliary_condition_proof (u₁ N) (u N)) ∧
    ∀ r' (D : Matrix (Fin r) (Fin r') ℤ), ∃ u', GaloisThetaTransport2 σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, castBlock (u' N) = castBlock (u N) ∧ (u' N).submatrix (e3 g r' ∘ .inl) (e3 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (e3 g r ∘ .inl) (e3 g r ∘ .inr ∘ .inr) * D) ∧
  ∀ γ : SubFamily (g + r), FixesLowVectors γ → CongruentMod 4 (castBlock γ.1) 1 → ∀ T ∈ siegelBlockMatrices g r, GaloisThetaTransport2 (RingEquiv.refl ℂ) T (act2 γ.1 T) fun _ => γ.1
def GaloisTransportExists : Prop := ∀ g r M, 0 < M → NormalizedThetaGaloisAtLevel g M → ∀ σ : ℂ ≃+* ℂ, σ (seq2 M) = seq2 M → ∀ T ∈ siegelBlockMatrices g r,
  ∃ T' u, GaloisThetaTransport2 σ T T' u ∧ F.GaloisRelated (siegelBlockMatrices g r) (co M) σ T T'

def LocalSetupExists : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (𝓕 : Set ((κ → ℂ) → ℂ)), IsOpen D → IsConnected D →
  𝓕.Countable → (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f D) → ∃ w ∈ D, ∀ f ∈ 𝓕, f w = 0 → ∀ w' ∈ D, f w' = 0
def AnalyticCoverDimensionBound : Prop := ∀ (K : Subfield ℂ) (e f : ℕ) (𝒴 : Set (Set (Fin e → ℂ))), Countable K → 𝒴.Countable →
  (∀ Y ∈ 𝒴, ∃ f' ≤ f, ∃ (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ), AnalyticOnNhd ℂ φ D ∧ Y = φ '' D) →
  (∀ t, AlgebraicIndependent K t → t ∈ ⋃₀ 𝒴) → e ≤ f
def hLambdaR : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ), x ≠ 0 → y ≠ 0 →
  (∀ c₀, x c₀ ≠ 0 → ∀ n, n ≤ growthRate K x ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => x (j i) / x c₀) ∧
  growthRate K x + growthRate (kerFixedField K x) y = growthRate K y + growthRate (kerFixedField K y) x ∧ (IsRatioAlgebraic K x y ↔ growthRate (kerFixedField K x) y = 0) ∧
  ∀ K', K ≤ K' → growthRate K' x ≤ growthRate K x ∧ ((∀ t ∈ K', IsAlgebraic K t) → growthRate K' x = growthRate K x)
def IsTaylorDominated : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ T ∈ siegelBlockMatrices g r,
  growthRate (kerFixedField F.AlgNumbers (thetaConstantAtLevel M (tau2 T))) (co M T) + sd (tau2 T) ≤ hFinMod (partner T) T
def BoundedDiagonalTorsion : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, IsAdmissibleExtension 𝔥 T →
  T ∈ closure {T' ∈ lieLocus 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.AlgNumbers}
def uniformThetaSelfBound : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, IsAdmissibleExtension 𝔥 T →
  (∀ T' ∈ lieLocus 𝔥 T, growthRate F.AlgNumbers (co M T') ≤ hFinMod 𝔥 T) ∧ (∃ T' ∈ lieLocus 𝔥 T, growthRate F.AlgNumbers (co M T') = hFinMod 𝔥 T ∧
    lieLocus 𝔥 T ⊆ F.pointClosureOver (siegelBlockMatrices g r) (co M) F.AlgNumbers T') ∧ F.idealDefinedOver (co M) F.AlgNumbers (lieLocus 𝔥 T) ∧
  ∀ x, IsAdapted 𝒯 x → (∀ k (P : MvPolynomial (PreservesUpper g r M) ℂ), P.IsHomogeneous k →
    (∀ T' ∈ lieLocus 𝔥 T, eval (co M T') P = 0) → eval x P = 0) → ∃ T' ∈ lieLocus 𝔥 T, NonzeroScalarProportional (co M T') x
def DefiningMatrixHeightBound : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → (∃ blockFamily2, F.ImportedModel (siegelBlockMatrices g r) (co M) blockFamily2) ∧ F.idealDefinedOver (co M) F.AlgNumbers (siegelBlockMatrices g r)
def AnalyticCurveStatement : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (𝔲 : Sub r) (D : AsympMonotone g r M 𝔲),
  (∃ 𝒮 : Set (coefficientSpace g r M 𝔲), 𝒮.Finite ∧ ∀ T ∈ siegelBlockMatrices g r, ∃ Z ∈ 𝒮, T ∈ Z.CoordPolynomial) ∧ ∀ Z : coefficientSpace g r M 𝔲, ∀ T ∈ Z.CoordPolynomial,
    lieLocus (modular_uniform_below_budget g 𝔲) T ⊆ Z.CoordPolynomial ∧ (lieLocus (modular_uniform_below_budget g 𝔲) T ∩ Z.Z).Countable ∧ (T ∈ Z.Z → IsRatioAlgebraic ⊥ (D.θ T) (co M T)) ∧
    ∃ S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ, AnalyticAt ℂ S T ∧
      ∀ᶠ T' : CoordinateFamily (g + r) in 𝓝[siegelBlockMatrices g r] T, Matrix.of (S T') ∈ baseChangeSubmodule ℂ 𝔲 ∧ T' + idempotent_combination_mul g (Matrix.of (S T')) ∈ Z.Z
def MonomialCoordinateCompatibility : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (𝔲 : Sub r) (D : AsympMonotone g r M 𝔲), F.idealDefinedOver D.θ F.AlgNumbers (siegelBlockMatrices g r) ∧
  (∀ (K : Subfield ℂ), F.formsOver D.θ K ⊆ F.formsOver (co M) K ∧ (∀ W, F.Closed2 (siegelBlockMatrices g r) (F.formsOver D.θ K) W ↔
    F.Closed2 (siegelBlockMatrices g r) (F.formsOver (co M) K) W ∧ ∀ T ∈ W, lieLocus (modular_uniform_below_budget g 𝔲) T ⊆ W) ∧
    ∀ T ∈ siegelBlockMatrices g r, growthRate K (D.θ T) ≤ growthRate K (co M T) ∧ growthRate K (co M T) ≤ growthRate K (D.θ T) + Module.finrank ℚ 𝔲 ∧
      (IsAlgClosed K → F.dim (siegelBlockMatrices g r) D.coordForm (D.pointClosureOver K T) = growthRate K (D.θ T)) ∧
      (lieLocus (modular_uniform_below_budget g 𝔲) T ⊆ F.pointClosureOver (siegelBlockMatrices g r) (co M) K T → growthRate K (co M T) = growthRate K (D.θ T) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, FixesLowVectors γ → F.IsZeroLocusCorrespondence (siegelBlockMatrices g r) D.coordForm fun T T' => T ∈ siegelBlockMatrices g r ∧ T' = act2 γ.1 T
def BoundedModelPairsExist : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r (𝔮 𝔟 ambientLie : Lie (g + r)) uPrime2 (a a' : CoordinateFamily (g + r)), AdmissibleLieDecomposition 𝔮 𝔟 ambientLie uPrime2 → IsAdmissibleExtension 𝔮 a →
  a' ∈ lieLocus 𝔟 a → IsAdmissibleExtension ambientLie a' →
    (∀ 𝔲 (D : AsympMonotone g r M 𝔲) (D₁ : AsympMonotone g r M uPrime2), modular_uniform_below_budget g 𝔲 ≤ 𝔟 → IsRatioAlgebraic F.AlgNumbers (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (PreservesUpper g r M × PreservesUpper g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.AlgNumbers) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ siegelBlockMatrices g r, ∀ p' ∈ siegelBlockMatrices g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ degree_closure_realization g r M, ∃ γ' ∈ degree_closure_realization g r M, IsAdmissibleExtension 𝔮 (act2 γ.1 p) ∧ IsAdmissibleExtension ambientLie (act2 γ'.1 p') ∧ act2 γ'.1 p' ∈ lieLocus 𝔟 (act2 γ.1 p)
end MixedShimura2
