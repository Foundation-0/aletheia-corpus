/- Reading edition
Defines a structured frame of derivations with a nondegenerate commutator pairing and a
list of statement predicates for frame extension, frame existence, place bounds,
approximation transfer and inverse Jacobian heights, with reduction implications.
-/

module
public import P.Vojta.V.VolumeExcessRankDescent

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

structure ContactDerivationFrame {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K) : Prop where
  rank : r < card κ ∧ c + 2 ≤ 2 * card κ
  spanBasis : IsLieClosed (Submodule.span K (Set.range b))
  spanLeft : IsLieClosed (Submodule.span K (Set.range fun a => b (.inl (.inl a))))
  kernel : ∀ x, logDerivPairing f g (b (.inl x)) = 0
  ne_zero : logDerivPairing f g (b (.inr ())) ≠ 0
  radical : ∀ a x, logDerivPairing f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0
  det_ne_zero2 : (Matrix.of fun a a' => logDerivPairing f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def ratioCombinationsInRange (R : ℕ) {K ι κ : Type} [Field K] [Fintype κ] (f : ι → K) (γ : κ → K) : Prop :=
  ∀ (l : κ) (e : κ → ℤ), (∀ i, |e i| ≤ R) → ∑ i, e i * (γ i / γ l) = 0 ∨ ∑ i, e i * (γ i / γ l) ∈ Set.range f

def DerivationFrameExtension : Prop := ∀ (𝒢 𝒢' : Germ ℚ) (ε : 𝒢.Extension3 𝒢') (X L : ℕ) (κ β : Type) [Fintype κ] [Fintype β]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 2 ≤ X → 𝒢.CompleteDerivationFrame X L v u →
    ∃ (n : ℕ) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K) (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K), 𝒢'.CompleteDerivationFrame X L v' u' ∧
      (∀ x, (∀ i, v' (.inl i) (ε.j x) = ε.j (v i x)) ∧ (∀ i, v' (.inr i) (ε.j x) = 0) ∧ ∀ i, u' i (ε.j x) = ε.j (u i x)) ∧
      (IsLieClosed (Submodule.span 𝒢.K (Set.range v)) → IsLieClosed (Submodule.span 𝒢'.K (Set.range v')))

def ContactFrameExistence : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ] (f g : κ → 𝒢.K)
  (v : μ → Derivation ℚ 𝒢.K 𝒢.K), let W := Submodule.span 𝒢.K (Set.range v)
  𝒢.Admissible4 a X L 4 → 𝒢.NonexceptionalSUnitValuationBound a X L f → (∀ i, 𝒢.weightedSimplex X L (g i)) → 𝒢.GridBoundary X L v → IsLieClosed W → (∃ i, g i = 1) →
  (∀ y : κ → 𝒢.K, ∃ d ∈ W, ∀ i, d (f i) / f i = y i) → (∀ d ∈ W, (∀ i, d (f i) / f i = 0 ∧ d (g i) = 0) → d = 0) →
    ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.GridBoundary X (L + endpointCutWeight a 4) b ∧
      Submodule.span 𝒢.K (Set.range b) = W ∧ ContactDerivationFrame f g b

def RationalPlaceCrossTermBound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : Option Nat.Primes) (R : ℕ) (x u u' : ι → ℚ)
  (I : κ → ι) (g y y' : κ → ℚ), 0 < R → (∀ l, x l ≠ 0) → WittCoeffFiltrationBound2 w 1 x u → WittCoeffFiltrationBound2 w 1 x u' → (∀ i, placeNorm w (g i) ≤ 1) →
  ∑ i, g i * (u (I i) / x (I i)) = 0 → ∑ i, g i * (u' (I i) / x (I i)) = 0 →
  (∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
    ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) →
    placeNorm w (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤
      w.elim (2 * card κ : ℝ) fun q => if ∀ i, |padicValRat q (x (I i))| ≤ R then 1 else ((q : ℕ) : ℝ)

def ContactApproximationTransfer : Prop := ∀ (𝒢 : Germ ℚ) (a X L R r c : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : ι → 𝒢.K)
  (f₀ g₀ : κ → 𝒢.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K) (ϑ : ℚ) (Λ : ℝ) (S : Finset Nat.Primes),
  𝒢.Admissible4 a X L 4 → 𝒢.NonexceptionalSUnitValuationBound a X L f → 𝒢.NonexceptionalSUnitValuationBound a X L f₀ → (∀ i, 𝒢.weightedSimplex X L (g₀ i)) → 𝒢.GridBoundary X L b →
  LinearIndependent ℚ (𝒢.derivationEvalMatrix b f).row → ContactDerivationFrame f₀ g₀ b → ϑ ≠ 0 → 0 < R →
  IsBoundedTangentFunctional (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix b f) (Real.exp (-Λ)) (fun x => ϑ * 𝒢.z.val (logDerivPairing f₀ g₀ (b x))) →
  (∀ w, ∃ (I : κ → ι) (γ : κ → 𝒢.K), (∀ x, logDerivPairing (f ∘ I) γ (b x) = logDerivPairing f₀ g₀ (b x)) ∧ ratioCombinationsInRange R f γ ∧
    ∀ i, 𝒢.weightedSimplex X L (γ i) ∧ (placeNorm w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R) →
    DeterminantDecayBound (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix (b ∘ .inl ∘ .inl) f) (𝒢.derivationEvalMatrix (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f)
      ((c / 2 + 1) * Λ - c / 2 * ∑ q ∈ S, Real.log (q : ℕ) - 9 * (a + 1) ^ 2)

def InverseJacobianHeightBound : Prop := ∀ (𝒢 : Germ ℚ) (a X L R : ℕ) (h : ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (g : κ → 𝒢.K), let x := 𝒢.z.val ∘ f; let V := 𝒢.derivationEvalMatrix v f
  𝒢.Admissible4 a X L 4 → R ≤ a → 𝒢.NonexceptionalSUnitValuationBound a X L f → 𝒢.GridBoundary X L v → (∀ i, 𝒢.weightedSimplex X L (g i)) →
  (∀ I, (ratioMinorMatrix x V I).det ≠ 0 → logHeight ((ratioMinorMatrix x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g)) ≤ h) →
    ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.NonexceptionalSUnitValuationBound (card κ * (card ι * (2 * R + 1)) ^ card κ) X (L + endpointCutWeight a 4) f' ∧
      (∀ k, logHeight₁ (𝒢.z.val (f' k)) ≤ h + card κ * R) ∧ ∀ I, (ratioMinorMatrix x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
        (∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 4) (γ i)) ∧ 𝒢.z.val ∘ γ = (ratioMinorMatrix x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
          (∀ i, logDerivPairing (f ∘ I) γ (v i) = g i) ∧ ratioCombinationsInRange R f' γ

def DerivationFrameExtensionReduction : Prop := GermBasicProperties → GermEmbeddingBase → DerivationFrameExtension
def ContactFrameExistenceReduction : Prop := DerivationIndependence → DerivationRankStatement → GermBasicProperties → PerturbationStabilityStatement → ContactFrameExistence
def CrossTermBoundReduction : Prop := stages2.ProductFormulaProperties → RationalLogTangentMatrixBounds → RationalPlaceCrossTermBound
def ContactApproximationReduction : Prop := DerivationIndependence → stages2.ProductFormulaProperties → RelativeTangentHeightAdditivityBound → RelativeHeightFromBilinearBound → GermBasicProperties → PerturbationStabilityStatement →
  RationalPlaceCrossTermBound → ContactApproximationTransfer
def InverseJacobianHeightReduction : Prop := GermBasicProperties → DualFrameNormalization → InverseJacobianHeightBound
def AtlasAssemblyReduction : Prop := stages2.ProductFormulaProperties → RationalLogTangentMatrixBounds → ValuationAdaptedLogJacobian → RelativeTangentHeightTransfer → RelativeTangentHeightAdditivityBound → TangentFunctionalHeightBound → ExceptionalPrimeValuationBound →
  GermBasicProperties → PerturbationStabilityStatement → GermEmbeddingBase → RationalExtensionExistence → TransferCertificate → DualFrameNormalization → DerivationFrameExtension → ContactFrameExistence →
  ContactApproximationTransfer → InverseJacobianHeightBound → VolumeExcessRankReduction2

end ArithmeticCore.V.AtlasAssembly
