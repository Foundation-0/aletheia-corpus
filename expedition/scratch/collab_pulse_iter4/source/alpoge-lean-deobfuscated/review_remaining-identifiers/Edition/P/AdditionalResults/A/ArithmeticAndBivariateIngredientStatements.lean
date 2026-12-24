/- Reading edition
States the propositional ingredients of a discriminant argument, including p-adic
valuation facts, chordal distance properties, rank interpolation estimates, and
box-bounded bivariate polynomial facts over number fields.
-/

import P.AdditionalResults.A.AuxiliaryPolynomialSetup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def hMulBound6 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  (∀ n : ℕ, 1 ≤ n → n < p → w (n : L) = 1) ∧
  ∀ (D : ℕ) (u : L), (minpoly ℚ u).natDegree ≤ D → w u < 1 → w u ^ D ≤ w (p : L)

def BinaryPolynomial2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  ∀ (ι : Type) [Fintype ι] (a b : ι → L), Fintype.card ι + 1 < p →
    ∃ c : L, ∀ i, w (a i + c * b i) = max (w (a i)) (w (b i))

def hErrorNonneg2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (a b c : L),
  projectiveDistance w ![a, 1] ![b, 1] = w (a - b) / (max (w a) 1 * max (w b) 1) ∧ projectiveDistance w ![a, 1] ![b, 1] ≤ 1 ∧
  projectiveDistance w ![a, 1] ![b, 1] = projectiveDistance w ![b, 1] ![a, 1] ∧
  projectiveDistance w ![a, 1] ![c, 1] ≤ max (projectiveDistance w ![a, 1] ![b, 1]) (projectiveDistance w ![b, 1] ![c, 1]) ∧
  (w a ≤ 1 → (projectiveDistance w ![a, 1] ![b, 1] < 1 ↔ w (a - b) < 1))

def embeddingDist_pseudometric_facts : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D : ℕ) (Λ : CongruencePlaces s s' p₀)
  (a b c : FinitePlace L → L), (∀ w ∈ Λ.S, 0 < Λ.primeWeight w) ∧ Λ.averageDistance D a b = Λ.averageDistance D b a ∧
    Λ.averageDistance D a c ≤ Λ.averageDistance D a b + Λ.averageDistance D b c ∧ (1 ≤ D → Λ.averageDistance D a a = 0) ∧
    ∑ w ∈ Λ.S.filter (fun w => ¬ projectiveDistance w ![a w, 1] ![b w, 1] < 1), Λ.primeWeight w ≤ Λ.averageDistance D a b

def exists_swapped_interval_data : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ : ℕ) (Λ : CongruencePlaces s s' p₀),
  ∃ Λ' : CongruencePlaces s' s p₀, Λ'.wt = Λ.wt

def PairDistanceEqZeroOnPairedImage : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L) (τ : AffineShift K L)
  (x : K), S.pairDistance τ (S.pairedImage x) = 0

def exists_distinct_congruent_embeddings : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (j : L →+* AlgNumbers),
  (∀ σ : K →+* AlgNumbers, ∃ s : K →+* L, j.comp s = σ) → ∀ (w : FinitePlace L) (p : ℕ), (p : ℤ) ∣ discr K → w (p : L) < 1 →
    ∃ s s' : K →+* L, s ≠ s' ∧ ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

def log_discr_le_sq_mul_sum_log_primes : Prop := ∀ (K : Type) [Field K] [NumberField K],
  Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log p

def hRateLe : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ), 0 ≤ θ →
  (∀ σ σ' : K →+* AlgNumbers, σ ≠ σ' → ¬ AdelicallyClose σ σ' p₀ θ) →
    Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)

def transferCost {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ :=
  if IsNonarchimedean v then 0 else 2 * r * Real.log r

def exists_bounded_normalized_minor : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (S : Matrix (Fin r) (Fin r') L),
  (∀ c, S.mulVec c = 0 → c = 0) → ∃ g : Fin r' ↪ Fin r, (S.submatrix g id).det ≠ 0 ∧
    ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1

def log_ratio_le_det_defects : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (M M' : Matrix (Fin r) (Fin r) L)
  (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ), M.det ≠ 0 → M'.det ≠ 0 →
  (∀ c, T.mulVec c = 0 → c = 0) → M * S = Matrix.diagonal la * (M * T) → M' * S = Matrix.diagonal la' * (M' * T) →
  0 < a → (∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i)) →
  (∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') →
    Real.log a - Real.log a' ≤ logDetDefect2 v M + logDetDefect2 v M' + 2 * transferCost v r

def log_det_defect_le_row_heights : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (M : Matrix (Fin r) (Fin r) L), M.det ≠ 0 →
  (∀ S : Finset (FinitePlace L), ∑ w ∈ S, logDetDefect2 w.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)) ∧
  ∀ v : InfinitePlace L, logDetDefect2 v.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)

def exists_common_evaluation_bases : Prop := ∀ (L CoordinateFamily ι : Type) [Field L] [Fintype ι] (V V' : Submodule L (CoordinateFamily → L)) (g : ι → CoordinateFamily → L)
  (Z Z' : Finset CoordinateFamily), V' ≤ V → Submodule.span L (Set.range g) = V →
  (∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) →
  ∃ (z z' : Fin (growthRate V Z) ↪ CoordinateFamily) (c : Fin (growthRate V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
    (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧ (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
    ∀ (v : AbsoluteValue L ℝ) (s t : CoordinateFamily → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
      (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
      (∀ I : Finset (Fin (growthRate V Z)), I.card = growthRate V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
      (∀ I : Finset (Fin (growthRate V Z)), I.card = growthRate V' Z → ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
        Real.log a - Real.log a' ≤ logDetDefect2 v (Matrix.of fun i l => g (c l) (z i)) +
          logDetDefect2 v (Matrix.of fun i l => g (c l) (z' i)) + 2 * transferCost v (growthRate V Z)

def WeightedDistanceSumBound : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D n k j : ℕ)
  (Λ : CongruencePlaces s s' p₀) (U : ℝ) (A A' : Set L) (Z Z' : Finset (L × L)) (α β α' β' : FinitePlace L → L),
  (finrank ℚ L : ℝ) ≤ U → HasSmallEvaluationBasis U n A → HasSmallEvaluationBasis U n A' → n ^ 2 = k + 1 → j * D ≤ k →
  (∀ z, z ∈ Z ∨ z ∈ Z' → z.1 ∈ A ∧ z.2 ∈ A') →
  (∀ G ∈ box k k, (∀ z ∈ Z, ev G z = 0) ↔ ∀ z ∈ Z', ev G z = 0) → 2 * growthRate (boxEvalSpan L k k) Z + 1 ≤ p₀ →
  ∃ T ⊆ Z, ∃ T' ⊆ Z', T.card = growthRate (boxEvalSpan L k k) Z ∧ T'.card = growthRate (boxEvalSpan L k k) Z ∧
    j * (∑ z ∈ T, Λ.averageDistance D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ∑ z ∈ T', Λ.averageDistance D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ((growthRate (boxEvalSpan L k k) Z : ℝ) - growthRate (boxEvalSpan L (k - j * D) (k - j * D)) Z) * Λ.wt) ≤
        16 * growthRate (boxEvalSpan L k k) Z * n * U

def BoxPolynomialBasics : Prop := ∀ (L : Type) [Field L] (p q p' q' : ℕ) (G H : L[X][X]),
  (G ∈ box p q → H ∈ box p' q' → G * H ∈ box (p + p') (q + q')) ∧ (G ∈ box p q → H ∈ box p q → G + H ∈ box p q) ∧
  (∀ c : L, G ∈ box p q → c • G ∈ box p q) ∧ (G ∈ box p q ↔ swap G ∈ box q p) ∧
  (G ≠ 0 → H ≠ 0 → degreeInX (G * H) = degreeInX G + degreeInX H ∧ yDegree (G * H) = yDegree G + yDegree H) ∧
  (G ∈ box p q ↔ G.natDegree ≤ q ∧ ∀ l, (G.coeff l).natDegree ≤ p) ∧
  (∀ z : L × L, ev (swap G) z.swap = ev G z) ∧ degreeInX (swap G) = yDegree G ∧ yDegree (swap G) = degreeInX G ∧
  (∀ m, IsAdmissibleCurve m G → IsAdmissibleCurve m (swap G)) ∧
  finrank L (Submodule.span L (box p q : Set L[X][X])) = (p + 1) * (q + 1) ∧
  ∀ φ, φ ∈ boxEvalSpan L p q ↔ ∃ G ∈ box p q, ev G = φ

def CurveFiberRootFacts : Prop := ∀ (L : Type) [Field L] (m : ℕ) (SampleDomain : L[X][X]) (x : L), IsAdmissibleCurve m SampleDomain →
  eval2 SampleDomain x ≠ 0 ∧ (periodPoints2 SampleDomain x).card ≤ yDegree SampleDomain ∧ ∀ y, y ∈ periodPoints2 SampleDomain x ↔ ev SampleDomain (x, y) = 0

def ProductGridVanishing : Prop := ∀ (L : Type) [Field L] (p q : ℕ) (A B : Finset L), p < A.card →
  (q < B.card → (∀ G ∈ box p q, (∀ z ∈ A ×ˢ B, ev G z = 0) → G = 0) ∧ growthRate (boxEvalSpan L p q) (A ×ˢ B) = (p + 1) * (q + 1)) ∧
  ∀ y : L, growthRate (boxEvalSpan L p q) (A ×ˢ {y}) = p + 1 ∧ ∀ G ∈ box p q, (∀ x ∈ A, ev G (x, y) = 0) → ∀ x, ev G (x, y) = 0

def ProductBasisSpansBox : Prop := ∀ (L ι : Type) [Field L] (k : ℕ) (g g' : ι → L[X]), Submodule.span L (Set.range g) = degreeLT L (k + 1) →
  Submodule.span L (Set.range g') = degreeLT L (k + 1) →
    Submodule.span L (Set.range fun (a : ι × ι) (z : L × L) => (g a.1).eval z.1 * (g' a.2).eval z.2) = boxEvalSpan L k k

def exists_ne_zero_dvd_of_finrank_lt2 : Prop := ∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] [FiniteDimensional L W] (SampleDomain : L[X][X]) (p q : ℕ)
  (ψ : W →ₗ[L] L[X][X]), SampleDomain ≠ 0 → degreeInX SampleDomain ≤ p → yDegree SampleDomain ≤ q → (∀ c, ψ c ∈ box p q) →
  (p + 1) * (q + 1) < finrank L W + (p + 1 - degreeInX SampleDomain) * (q + 1 - yDegree SampleDomain) → ∃ c, c ≠ 0 ∧ SampleDomain ∣ ψ c

def card_common_zeros_le_of_not_dvd : Prop := ∀ (L : Type) [Field L] (m p q : ℕ) (SampleDomain G : L[X][X]) (Z : Finset (L × L)), IsAdmissibleCurve m SampleDomain → G ∈ box p q →
  ¬ SampleDomain ∣ G → (∀ z ∈ Z, ev SampleDomain z = 0 ∧ ev G z = 0) → Z.card ≤ m ^ 2 * (p + q)

def curve_evaluation_finrank : Prop := ∀ (L : Type) [Field L] (m k : ℕ) (SampleDomain : L[X][X]) (Z : Finset (L × L)), IsAdmissibleCurve m SampleDomain → m ≤ k →
  (∀ z ∈ Z, ev SampleDomain z = 0) → 2 * m ^ 2 * k < Z.card →
    growthRate (boxEvalSpan L k k) Z + degreeInX SampleDomain * yDegree SampleDomain = (degreeInX SampleDomain + yDegree SampleDomain) * (k + 1)

def exists_small_height_kernel_vector : Prop := ∀ (L ι κ : Type) [Field L] [NumberField L] [Fintype κ] (row : ι → κ → L) (J : ℝ) (c : κ → L), 0 ≤ J →
  (∀ i, logHeight (row i) ≤ J) → c ≠ 0 → (∀ i, row i ⬝ᵥ c = 0) → ∃ c' : κ → L, c' ≠ 0 ∧ (∀ i, row i ⬝ᵥ c' = 0) ∧
    logHeight c' ≤ Fintype.card κ * J + finrank ℚ L * (Fintype.card κ : ℝ) ^ 2

def generic_curve_height_upper_bound : Prop := ∀ (L : Type) [Field L] [NumberField L] (m M : ℕ) (U : ℝ) (SampleDomain : L[X][X]) (Z : Finset (L × L)),
  IsAdmissibleCurve m SampleDomain → 2 ≤ M → (finrank ℚ L : ℝ) ≤ U →
  (∀ z ∈ Z, ev SampleDomain z = 0 ∧ logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U) → 3 * m ^ 3 * M < Z.card →
  ∃ ExponentVector : Finset (L × L), ExponentVector.card ≤ 3 * m ^ 3 * M ∧ ∀ z, ev SampleDomain z = 0 → z ∉ ExponentVector →
    yDegree SampleDomain * (M - 1 : ℝ) * logHeight₁ z.2 ≤ degreeInX SampleDomain * M * logHeight₁ z.1 + 44 * m ^ 4 * M ^ 2 * U

def exists_cleared_rational_substitution : Prop := ∀ (L : Type) [Field L] (m E : ℕ) (G : L[X][X]) (B₀ B₁ bZeroAlt B₁' : L[X]), G ∈ box m m →
  B₀.natDegree ≤ E → B₁.natDegree ≤ E → bZeroAlt.natDegree ≤ E → B₁'.natDegree ≤ E →
  ∃ H ∈ box (m * E) (m * E), ∀ x y : L, B₁.eval x ≠ 0 → B₁'.eval y ≠ 0 →
    (ev H (x, y) = 0 ↔ ev G (B₀.eval x / B₁.eval x, bZeroAlt.eval y / B₁'.eval y) = 0)

def SupportingConditions : Prop := ∀ (L : Type) [Field L] (m : ℕ) (thetaChar : L[X][X]), thetaChar ≠ 0 → thetaChar ∈ box m m →
  (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧ (∀ z, ev thetaChar z = 0 → ∃ SampleDomain ∈ F, ev SampleDomain z = 0) ∧ ∀ SampleDomain ∈ F, SampleDomain ∣ thetaChar ∧
    ∀ Z : Finset (L × L), (∀ z ∈ Z, ev SampleDomain z = 0) → Set.InjOn Prod.fst (Z : Set (L × L)) →
      Set.InjOn Prod.snd (Z : Set (L × L)) → m < Z.card → IsAdmissibleCurve m SampleDomain) ∧
  ∃ B : Finset L, B.card ≤ m ∧ ∀ x, x ∉ B → eval2 thetaChar x ≠ 0

def generic_split_fiber_card : Prop := ∀ (L : Type) [Field L] [CharZero L] (m : ℕ) (SampleDomain : L[X][X]), IsAdmissibleCurve m SampleDomain →
  ∃ B : Finset L, B.card ≤ 2 * m ^ 3 + m ∧ ∀ x, x ∉ B → (eval2 SampleDomain x).Splits → (periodPoints2 SampleDomain x).card = yDegree SampleDomain

def exists_rational_fiber_discrepancy : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]), IsAdmissibleCurve m O₁ → IsAdmissibleCurve m O₂ →
  ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
    ∀ x, Full2 O₁ O₂ x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * fiberDiscrepancy O₁ O₂ x

end TwoEmbeddingInterpolation.Resultant3
