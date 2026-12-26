/- Reading edition
Defines ultrapower germs of complex sequences and their transcendence degree, states the
modular hypotheses used to bound it, and chains these implications into finiteness
statements for prime ideals below a defect bound.
-/

import Mathlib
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.Z

open ModularUnlikelyIntersections (IsModularRelated IsCM2 complexZeroLocus AlgNumbers)

noncomputable section

abbrev hyp : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev Germs (β : Type) : Type := hyp.Germ β

def germMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Germs A →+* Germs B where
  toFun := Filter.Germ.map f
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_add (u m) (v m))

def constGerm : ℂ →+* Germs ℂ := (Filter.Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ ℂ)

def germPoint {n : ℕ} (x : ℕ → Fin n → ℂ) : Fin n → Germs ℂ :=
  fun i => (Filter.Germ.ofFun (fun m => x m i) : Germs ℂ)

def germTrdeg (K0 : IntermediateField ℚ ℂ) (s : Set (Germs ℂ)) : ℕ∞ :=
  letI : Algebra K0 (Germs ℂ) := (constGerm.comp (algebraMap K0 ℂ)).toAlgebra
  ModularFiniteness.growthRate K0 s

def eventualVanishingIdeal {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Set (MvPolynomial (Fin n) K0) :=
  {F | ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0}

def GermMapInjective : Prop :=
  ∀ (C F : Type) [Field C] [Field F] (f : C →+* F), Function.Injective (germMap f)

def closureStep : Prop := ∀ (C : Type) [Field C] [IsAlgClosed C], IsAlgClosed (Germs C)

def GermDerivationConstants : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∀ f : Germs F, Filter.Germ.map D f = 0 → ∃ c : Germs C, germMap (algebraMap C F) c = f

def GermDerivationExists : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    letI : Algebra (Germs C) (Germs F) := (germMap (algebraMap C F)).toAlgebra
    ∃ D' : Derivation (Germs C) (Germs F) (Germs F), ∀ f : Germs F, D' f = Filter.Germ.map D f

def GermPolynomialTransfer : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (σ : Type) [Fintype σ]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F),
    ((∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : Germs C)) ≠ 0 ↔
        ∀ᶠ m in hyp, (∑ s ∈ S, MvPolynomial.monomial s (c s m)) ≠ 0) ∧
      (MvPolynomial.eval₂ (germMap (algebraMap C F))
          (fun i => (Filter.Germ.ofFun (fun m => y m i) : Germs F))
          (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : Germs C)) = 0 ↔
        ∀ᶠ m in hyp,
          MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m)) = 0)

def UltrafilterFiniteRangeConst : Prop := ∀ (β : Type) [Finite β] (f : ℕ → β), ∃ b : β, ∀ᶠ m in hyp, f m = b

abbrev OpenUnitInterval : Type := Set.Ioo (0 : ℝ) 1

def restrictedAnalyticSet : Set (OpenUnitInterval → ℂ) :=
  {f | ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : OpenUnitInterval, f t = F t}

def EntrywiseAnalyticAt : Subalgebra ℂ (OpenUnitInterval → ℂ) where
  carrier := restrictedAnalyticSet
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t * G t, hF.mul hG, fun t => by simp only [Pi.mul_apply, hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t + G t, hF.add hG, fun t => by simp only [Pi.add_apply, hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

def extendByZero14 (f : OpenUnitInterval → ℂ) : ℝ → ℂ := fun t => if h : t ∈ Set.Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else 0

def intervalDeriv (f : OpenUnitInterval → ℂ) : OpenUnitInterval → ℂ := fun t => deriv (extendByZero14 f) t

def AnalyticAlgebraIsDomain : Prop := IsDomain EntrywiseAnalyticAt

def countableZeros : Prop := ∀ f ∈ EntrywiseAnalyticAt, f ≠ 0 → {t : OpenUnitInterval | f t = 0}.Countable

def AnalyticFractionDerivation : Prop :=
  ∀ [IsDomain EntrywiseAnalyticAt], ∃ D : Derivation ℂ (FractionRing EntrywiseAnalyticAt) (FractionRing EntrywiseAnalyticAt),
    (∀ f : EntrywiseAnalyticAt, ∃ g : EntrywiseAnalyticAt, (g : OpenUnitInterval → ℂ) = intervalDeriv f ∧
      D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f) = algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) g) ∧
    ∀ u : FractionRing EntrywiseAnalyticAt, D u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing EntrywiseAnalyticAt) c = u

def NonconstantAnalyticTranscendental : Prop := ∀ f : EntrywiseAnalyticAt, (∃ s t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) s ≠ (f : OpenUnitInterval → ℂ) t) → Transcendental ℂ f

def ramanujanIdentities : Prop :=
  ∀ τ : UpperHalfPlane,
    Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
        (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ) / 12 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2) / 2

def eisensteinAnalyticity : Prop :=
  ∀ z : OpenUnitInterval → ℂ, z ∈ EntrywiseAnalyticAt → ∀ hz : ∀ s, 0 < (z s).im,
    (fun s => 2 * Real.pi * Complex.I * z s / 12) ∈ EntrywiseAnalyticAt ∧
      (fun s => EisensteinSeries.E2 ⟨z s, hz s⟩) ∈ EntrywiseAnalyticAt ∧
      (fun s => ModularForm.E₄ ⟨z s, hz s⟩) ∈ EntrywiseAnalyticAt ∧
      (fun s => ModularForm.E₆ ⟨z s, hz s⟩) ∈ EntrywiseAnalyticAt ∧
      (∀ s : OpenUnitInterval,
        let t : OpenUnitInterval → ℂ := fun s => 2 * Real.pi * Complex.I * z s / 12
        let P : OpenUnitInterval → ℂ := fun s => EisensteinSeries.E2 ⟨z s, hz s⟩
        let Q : OpenUnitInterval → ℂ := fun s => ModularForm.E₄ ⟨z s, hz s⟩
        let R : OpenUnitInterval → ℂ := fun s => ModularForm.E₆ ⟨z s, hz s⟩
        intervalDeriv P s = intervalDeriv t s * (P s ^ 2 - Q s) ∧ intervalDeriv Q s = intervalDeriv t s * (4 * (P s * Q s - R s)) ∧
          intervalDeriv R s = intervalDeriv t s * (6 * (P s * R s - Q s ^ 2)) ∧ Q s ^ 3 ≠ R s ^ 2 ∧
            ModularFiniteness.jInvariantFromQR Q R s = ModularFiniteness.jComplex (z s)) ∧
      ((∃ s s' : OpenUnitInterval, z s ≠ z s') → ∃ s s' : OpenUnitInterval, ModularFiniteness.jComplex (z s) ≠ ModularFiniteness.jComplex (z s'))

def HeightSizeComparisons : Prop :=
  ∀ z w : OpenUnitInterval → ℂ, z ∈ EntrywiseAnalyticAt → w ∈ EntrywiseAnalyticAt → (∀ s, 0 < (z s).im) → (∀ s, 0 < (w s).im) →
    (∃ s s' : OpenUnitInterval, z s ≠ z s') → (∃ s s' : OpenUnitInterval, w s ≠ w s') →
    ∀ H G : MvPolynomial (Fin 2) ℂ, H ≠ 0 → G ≠ 0 →
      (∀ s, MvPolynomial.eval ![z s, w s] H = 0) →
      (∀ s, MvPolynomial.eval ![ModularFiniteness.jComplex (z s), ModularFiniteness.jComplex (w s)] G = 0) →
        ∃ N : ℕ, N ≤ G.degreeOf 1 ∧ ∀ s, IsModularRelated N (ModularFiniteness.jComplex (z s)) (ModularFiniteness.jComplex (w s))

def hMulLe17 : Prop :=
  ∀ (hK6 : Type) [Field hK6] [Algebra hK6 ℂ] (n : ℕ) (x0 : Fin n → ℂ) (I : Finset (Fin n)),
    I.Nonempty → AlgebraicIndependent hK6 (fun i : I => x0 i) →
      (∀ i, IsAlgebraic (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))) (x0 i)) →
        ∃ z : Fin n → OpenUnitInterval → ℂ, (∀ i, z i ∈ EntrywiseAnalyticAt) ∧ (∀ i s, 0 < (z i s).im) ∧
          (∀ F : MvPolynomial (Fin n) hK6,
            (∀ s, MvPolynomial.aeval (fun i => ModularFiniteness.jComplex (z i s)) F = 0) ↔ MvPolynomial.aeval x0 F = 0) ∧
          (∀ i ∈ I, ∃ s s' : OpenUnitInterval, z i s ≠ z i s') ∧
          ∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, z i s - z i' s = c

def ExistsAlgIndepOverCountable : Prop :=
  ∀ K : IntermediateField ℚ ℂ, Countable K → ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent K t

def EmbedOverTranscendenceBasis : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : Type) [Field L] [Algebra K L] (r : ℕ) (b : Fin r → L),
    AlgebraicIndependent K b → Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range b)) L →
      ∀ t : Fin r → ℂ, AlgebraicIndependent K t → ∃ ι : L →ₐ[K] ℂ, ∀ i, ι (b i) = t i

def torsionPairBound : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : IntermediateField K ℂ), Countable L →
    ∀ ι : L →ₐ[K] ℂ, ∃ σ σ' : ℂ →+* ℂ, (∀ y : L, σ (y : ℂ) = ι y) ∧ ∀ y : L, σ' (ι y) = (y : ℂ)

def AutPreservesModularStructure : Prop :=
  ∀ σ : ℂ →+* ℂ, (∀ (N : ℕ) (x y : ℂ), IsModularRelated N (σ x) (σ y) ↔ IsModularRelated N x y) ∧
    ∀ x : ℂ, IsCM2 (σ x) ↔ IsCM2 x

def hasModularRankAtMost {n : ℕ} (x : Fin n → ℂ) (r : ℕ) : Prop := ModularFiniteness.HasModularRankAtMost {x} r

def isGenericRankSequence {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) : Prop :=
  (∀ᶠ m in hyp, hasModularRankAtMost (x m) r ∧ (w : ℕ∞) ≤ ModularFiniteness.growthRate K0 (Set.range (x m))) ∧
    ∀ (N : ℕ) (i k : Fin n), (i ≠ k ∨ 2 ≤ N) → ∀ᶠ m in hyp, ¬ IsModularRelated N (x m i) (x m k)

def ConjugationInvariance : Prop :=
  ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) (σ : ℕ → ℂ →ₐ[K0] ℂ),
    (isGenericRankSequence K0 x r w → isGenericRankSequence K0 (fun m i => σ m (x m i)) r w) ∧
      eventualVanishingIdeal K0 (fun m i => σ m (x m i)) = eventualVanishingIdeal K0 x

def ValuationMatrixBounds : Prop :=
  ∃ C : ℝ, ∀ (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ), (∀ r s : Fin 2, ∃ m : ℤ, g r s = m) →
    0 < g.det → |z.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ z.im → |w.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ w.im →
      ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) →
        ∀ r s : Fin 2, |g r s| ≤ C * g.det ^ 2

def GenericPointExists : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ K0 : IntermediateField ℚ ℂ,
    Countable K0 → ∃ x ∈ complexZeroLocus q, (ModularFiniteness.quotientTranscendenceDegree q : ℕ∞) ≤ ModularFiniteness.growthRate K0 (Set.range x) ∧
      ∀ F : MvPolynomial (Fin n) AlgNumbers, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap AlgNumbers ℂ) F ∈ q

def EffectiveResidueSeparation : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ x ∈ complexZeroLocus q,
    (∀ F : MvPolynomial (Fin n) AlgNumbers, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap AlgNumbers ℂ) F ∈ q) →
      (∀ (N : ℕ) (i k : Fin n), IsModularRelated N (x i) (x k) → ∀ y ∈ complexZeroLocus q, IsModularRelated N (y i) (y k)) ∧
        ∀ r : ℕ, ModularFiniteness.HasModularRankAtMost (complexZeroLocus q) r ↔ hasModularRankAtMost x r

def relationAxioms : Prop :=
  ∀ (N : ℕ) (x y : ℂ), IsModularRelated N x y → IsAlgebraic (IntermediateField.adjoin AlgNumbers {x}) y

def IsModularCurveFamily {n : ℕ} (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (fiberTranslationCentralizer : Finset (Fin n))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) : Prop :=
  (∀ (i : Fin n) (r s : Fin 2), ContinuousOn (fun t => g t i r s) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => g t i r s) (Set.Ioo 0 1)) ∧
  (∀ i : Fin n, ContinuousOn (fun t => z t i) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => z t i) (Set.Ioo 0 1)) ∧
  (∃ t ∈ Set.Icc (0 : ℝ) 1, z t ≠ z 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ModularFiniteness.jMap (z t) ∈ ModularFiniteness.commonZeros generators6 ∧ ∀ i : Fin n,
    0 < (z t i).im ∧ (g t i).det ≠ 0 ∧
      g t i 0 0 * z t (a i) + g t i 0 1 = z t i * (g t i 1 0 * z t (a i) + g t i 1 1) ∧
      (i ∈ fiberTranslationCentralizer → g t i 1 0 ≠ 0)) ∧
  ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval ![g t i r s, g t i' r' s'] H = 0

def CountingGivesAnalyticArc : Prop :=
  ∀ (n : ℕ) (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (fiberTranslationCentralizer : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ fiberTranslationCentralizer → i ∈ fiberTranslationCentralizer) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (CellAssignment : Finset (Fin n → ℂ)),
      (∀ z ∈ CellAssignment, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ ModularFiniteness.IsModularIncidence generators6 a fiberTranslationCentralizer g z) →
      c * T ^ ε < (CellAssignment.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsModularCurveFamily generators6 a fiberTranslationCentralizer g z ∧ z 0 ∈ CellAssignment

def IncidenceCountingGivesArcs : Prop := ModularFiniteness.ModularIncidenceCounting → CountingGivesAnalyticArc

def UnlikelyIntersectionBound (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r w : ℕ), isGenericRankSequence K0 x r w →
    (n : ℕ∞) + w ≤ r + germTrdeg K0 (Set.range (germPoint x))

def AlgebraicDimensionBound (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), isGenericRankSequence K0 x r 0 →
    (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) → (n : ℕ∞) ≤ r + germTrdeg K0 (Set.range (germPoint x))

def uniformLevelBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B → CountingGivesAnalyticArc → ∀ n : ℕ, UnlikelyIntersectionBound n

def GradedPairingData {n : ℕ} (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n) (y : Fin n → ℂ) : Prop :=
  (∀ i, i ∈ fiberTranslationCentralizer ↔ IsCM2 (y i)) ∧ (∀ i ∈ fiberTranslationCentralizer, a i = i) ∧ (∀ i ∈ T, a i = i) ∧
    ∀ i, i ∉ fiberTranslationCentralizer → a i ∈ T ∧ a i ∉ fiberTranslationCentralizer ∧ ∃ N : ℕ, IsModularRelated N (y (a i)) (y i)

open Classical in
def baseChangeGenerators {n : ℕ} {K0 : IntermediateField ℚ ℂ} (generators6 : Finset (MvPolynomial (Fin n) K0)) :
    Finset (MvPolynomial (Fin n) ℂ) :=
  generators6.image (MvPolynomial.map (algebraMap K0 ℂ))

def AdjointPairs : Prop := ∀ n : ℕ, AlgebraicDimensionBound n → UnlikelyIntersectionBound n

def OperatorAnticommutators : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B → CountingGivesAnalyticArc →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      isGenericRankSequence K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n)
          (generators6 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ isGenericRankSequence K0 x' r 0 ∧
          germTrdeg K0 (Set.range (germPoint x')) = germTrdeg K0 (Set.range (germPoint x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ eventualVanishingIdeal K0 x' ↔ F ∈ Ideal.span (generators6 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, GradedPairingData T fiberTranslationCentralizer a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              IsModularCurveFamily (baseChangeGenerators generators6) a fiberTranslationCentralizer g z ∧ ModularFiniteness.jMap (z 0) = x' m

def LevelBoundConstants (c κ : ℝ) : Prop :=
  1 ≤ κ ∧ 1 ≤ c ∧ ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
    (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCM2 x → IsModularRelated N x y →
        (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
      ∀ x : ℂ, x ∈ F → IsCM2 x →
        ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ IsModularRelated N x x

def ArcReductionFromConstants : Prop :=
  ∀ c κ : ℝ, LevelBoundConstants c κ → CountingGivesAnalyticArc →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      isGenericRankSequence K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n)
          (generators6 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ isGenericRankSequence K0 x' r 0 ∧
          germTrdeg K0 (Set.range (germPoint x')) = germTrdeg K0 (Set.range (germPoint x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ eventualVanishingIdeal K0 x' ↔ F ∈ Ideal.span (generators6 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, GradedPairingData T fiberTranslationCentralizer a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              IsModularCurveFamily (baseChangeGenerators generators6) a fiberTranslationCentralizer g z ∧ ModularFiniteness.jMap (z 0) = x' m

def ArcReductionFromUnitBounds : Prop := ModularUnlikelyIntersections.unitCombination → ArcReductionFromConstants → OperatorAnticommutators

theorem arc_reduction_of_level_bounds : ArcReductionFromUnitBounds := by
  intro hIntegral hKSmooth A B hA hU hPBound
  obtain ⟨κ, hκ, hKappaLe⟩ := hIntegral B
  obtain ⟨c, hc, hCBound⟩ := hKappaLe A hA hU
  exact hKSmooth c κ ⟨hκ, hc, hCBound⟩ hPBound

def baseFieldWithFixedCoords {n : ℕ} (K0 : IntermediateField ℚ ℂ) (basePoint12 : Fin n → ℂ) (J : Finset (Fin n)) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪
    (K0 : Set ℂ) ∪ basePoint12 '' (J : Set (Fin n)))

open Classical in
def ArcTranscendenceData {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n)
    (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (z : ℝ → Fin n → ℂ) (basePoint12 : Fin n → ℂ) : Prop :=
  ∃ (J T1 I : Finset (Fin n)) (x0 : Fin n → ℂ),
    (∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) ∧ J ≠ Finset.univ ∧ Disjoint T1 J ∧
    (∀ i, i ∉ J → ∃ k ∈ T1, ∃ N : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsModularRelated N (ModularFiniteness.jComplex (z t i)) (ModularFiniteness.jComplex (z t k))) ∧ IsModularRelated N (x0 i) (x0 k)) ∧
    (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsModularRelated N (ModularFiniteness.jComplex (z t i)) (ModularFiniteness.jComplex (z t k))) ∧
    I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ fiberTranslationCentralizer).image a).card ≤ I.card + T.card ∧
    x0 ∈ ModularFiniteness.commonZeros generators6 ∧ (∀ i ∈ J, x0 i = basePoint12 i) ∧
    AlgebraicIndependent (baseFieldWithFixedCoords K0 basePoint12 J) (fun i : I => x0 i) ∧
    (∀ i, IsAlgebraic (IntermediateField.adjoin (baseFieldWithFixedCoords K0 basePoint12 J) (x0 '' (I : Set (Fin n)))) (x0 i)) ∧
    ∀ F : MvPolynomial (Fin n) (baseFieldWithFixedCoords K0 basePoint12 J), MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval basePoint12 F = 0

def ProductExpansionNormBounds : Prop :=
  ModularFiniteness.DifferentialModularRankDichotomy → ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG →
    ∀ (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n) (generators6 : Finset (MvPolynomial (Fin n) ℂ))
      (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (basePoint12 : Fin n → ℂ),
      GradedPairingData T fiberTranslationCentralizer a basePoint12 → IsModularCurveFamily generators6 a fiberTranslationCentralizer g z → ModularFiniteness.jMap (z 0) = basePoint12 → ArcTranscendenceData K0 T fiberTranslationCentralizer a generators6 z basePoint12

def DimensionBoundStatement : Prop :=
  ModularFiniteness.DifferentialModularRankDichotomy → ∀ n : ℕ, (∀ n' < n, UnlikelyIntersectionBound n') →
    ∀ (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), isGenericRankSequence K0 x r 0 →
      ∀ (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n) (generators6 : Finset (MvPolynomial (Fin n) K0)),
        T.card ≤ r → (∀ F, F ∈ eventualVanishingIdeal K0 x ↔ F ∈ Ideal.span (generators6 : Set (MvPolynomial (Fin n) K0))) →
        (∀ᶠ m in hyp, GradedPairingData T fiberTranslationCentralizer a (x m) ∧
          ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
            IsModularCurveFamily (baseChangeGenerators generators6) a fiberTranslationCentralizer g z ∧ ModularFiniteness.jMap (z 0) = x m ∧ ArcTranscendenceData K0 T fiberTranslationCentralizer a (baseChangeGenerators generators6) z (x m)) →
          (n : ℕ∞) ≤ r + germTrdeg K0 (Set.range (germPoint x))

def InductionGivesUniformBound : Prop := ModularFiniteness.DifferentialModularRankDichotomy → AdjointPairs → OperatorAnticommutators → ProductExpansionNormBounds → DimensionBoundStatement → uniformLevelBound

def IsCoveredBySpecialOrIsogenous {n : ℕ} (Y : Set (Fin n → ℂ)) (T : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (∃ c : ℂ, IsCM2 c ∧ ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, IsModularRelated N (x a) (x i)

def IsMinimalRankWitness {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) (T' : Finset (Fin n)) : Prop :=
  IsCoveredBySpecialOrIsogenous (complexZeroLocus p) T' ∧ T'.card = sInf {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus p) r}

def DefectDropForcesBoundedRelation : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ T' : Finset (Fin n), IsMinimalRankWitness p T' →
    (∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ complexZeroLocus p, ModularUnlikelyIntersections.IsTranslationBound N y i k) ∧
      ∃ X : ℕ, ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ModularFiniteness.sectionMassDefect q < ModularFiniteness.sectionMassDefect p →
        ∃ i ∈ T', ∃ k ∈ T', ∃ N : ℕ, N ≤ X ∧ ∀ y ∈ complexZeroLocus q, ModularUnlikelyIntersections.IsTranslationBound N y i k

def ModularRelationFromDefectDrop : Prop := (∀ n : ℕ, UnlikelyIntersectionBound n) → DefectDropForcesBoundedRelation

def FiniteBasisBelowDefect : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ ModularFiniteness.sectionMassDefect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ModularFiniteness.sectionMassDefect q < e →
          ∃ q' ∈ Qs, q' ≤ q

def FinitelyManyDefectMinimal : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
        ModularFiniteness.sectionMassDefect q < ModularFiniteness.sectionMassDefect q'}.Finite

def implication2 : Prop := DefectDropForcesBoundedRelation → FiniteBasisBelowDefect

def FiniteBasisGivesFiniteMinimal : Prop := FiniteBasisBelowDefect → FinitelyManyDefectMinimal

def FiniteCoverGivesSpecialPoints : Prop := ModularFiniteness.FiniteCoverBelowDefect → ModularFiniteness.ZilberPinkStatement2

def AssemblyFiniteCover : Prop :=
  ModularFiniteness.ModularIncidenceCounting → ModularFiniteness.DifferentialModularRankDichotomy → IncidenceCountingGivesArcs → AdjointPairs → OperatorAnticommutators → ProductExpansionNormBounds → DimensionBoundStatement → ModularRelationFromDefectDrop → implication2 → ModularFiniteness.FiniteCoverBelowDefect

def AssemblyFiniteMinimal : Prop :=
  ModularFiniteness.ModularIncidenceCounting → ModularFiniteness.DifferentialModularRankDichotomy → IncidenceCountingGivesArcs → AdjointPairs → OperatorAnticommutators → ProductExpansionNormBounds → DimensionBoundStatement → ModularRelationFromDefectDrop → implication2 → FiniteBasisGivesFiniteMinimal → ModularFiniteness.OptimalSubgroupDescent

def AssemblySpecialPoints : Prop :=
  ModularFiniteness.ModularIncidenceCounting → ModularFiniteness.DifferentialModularRankDichotomy → IncidenceCountingGivesArcs → AdjointPairs → OperatorAnticommutators → ProductExpansionNormBounds → DimensionBoundStatement → ModularRelationFromDefectDrop → implication2 → FiniteCoverGivesSpecialPoints → ModularFiniteness.ZilberPinkStatement2

theorem finite_cover_below_defect_iff : ModularFiniteness.FiniteCoverBelowDefect ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B → FiniteBasisBelowDefect := Iff.rfl

theorem finite_minimal_defect_iff : ModularFiniteness.OptimalSubgroupDescent ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B → FinitelyManyDefectMinimal := Iff.rfl

theorem germMap_injective : GermMapInjective := fun _ _ _ _ f => (germMap f).injective

theorem rectangle_rep_of_all_cm {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, IsCM2 (y i)) :
    GradedPairingData ∅ Finset.univ id y :=
  ⟨fun i => ⟨fun _ => hy i, fun _ => Finset.mem_univ i⟩, fun _ _ => rfl,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd (Finset.mem_univ i) hi⟩

end

end ModularFiniteness.Z
