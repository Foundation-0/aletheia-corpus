/- Reading edition
State the quantitative hypotheses for the sum-product argument. The final proof takes
the obstruction from a small sum-product set as an input. Excluding that obstruction
gives the three-set estimate, and telescoping yields the many-term estimate.
-/

module
public import P.Consequences.E.ExplicitSumProductStatements
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Real NumberField IsDedekindDomain Module ArithmeticCore.V.Vojta Height StatementData
open scoped Pointwise Classical

def ExplicitCopyEntropyBound : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s → CopyEntropyBound ε (1 / 2 ^ (50 * s))

def CopySeparationOrVanishing (ε κ₁ K₁ : ℝ) : Prop := ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.IsProbability → μ₂.IsProbability →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.hProb2 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.hProb2 fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.hProb2 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.hProb2 fun ω => mu ω = l) →
  (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.abelianProd μ₂).hProb2 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.abelianProd μ₂).copyFiltration W).hProb2 (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.expect2 (fun ω => |(X ω : ℝ)|) + μ₂.expect2 (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def ExplicitCopySeparationOrVanishing : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s →
  CopySeparationOrVanishing ε (1 / 2 ^ (16000 * s ^ 2)) (2 ^ (16000 * s ^ 2))

def QuotientEntropyGivenProductBound : Prop := ∀ (s : ℕ) (η : ℝ), η ≤ 1 → 1 ≤ η * s → ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).condEntropy (fun ω => Quotient.mk (archimedeanDyadicSetoid K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def ValuationScaleOfCopySeparation : Prop := ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ₁ → 0 < K₁ → CopySeparationOrVanishing ε κ₁ K₁ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : SumProductState K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → σ.IsStuck P A B C ε κ R₀ →
    ∀ q ∈ σ.badPrimes2 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.HasValuationSpread B C q Δ m K₁ κ₁

def ExplicitValuationClosenessBound : Prop := ∀ (t : ℕ) (ε κ : ℝ), 1 ≤ ε * t → 1 ≤ κ * t → CopyEntropyBound ε κ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : SumProductState K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ C → σ.IsStuck P A B C ε κ R₀ → ∀ q ∈ σ.badPrimes2 P C, ∀ (Δ : ℕ) (m : K → ℤ),
      σ.HasValuationSpread B C q Δ m t (1 / t) → 1 / 2 ^ 2 ^ (200 * t ^ 3) ≤ σ.nearPairMass B C q Δ R₀

def ObstructionOfSmallSumProduct : Prop := ∀ n u R₀ : ℕ, expTower 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u → 1 ≤ R₀ →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
    2 ^ (u + 2) ^ 3 * (10 * R₀) ^ (10 * (n + 1)) ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) →
    (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) → LocalConcentration K (1 / u) u R₀

def EntropyToObstructionReduction : Prop := ExplicitCopyEntropyBound → ExplicitCopySeparationOrVanishing → QuotientEntropyGivenProductBound → ValuationScaleOfCopySeparation → ExplicitValuationClosenessBound → ObstructionOfSmallSumProduct

def QuadraticUnitCircleCount : Prop := ∀ (r H : ℕ) (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, affineHeight2 x ≤ H) → #U ≤ 2 ^ (10 * (r + 1) ^ 3 * (H + 1))

def ExceptionalTupleCount : Prop := ∀ (e m : ℕ) (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) → (#((Fintype.piFinset U).filter fun u => Exceptional2 e u) : ℝ) * R ≤
    (2 ^ (e + 2) ^ (m + 2) : ℕ) * #(Fintype.piFinset U)

def DiscriminantBoundFromGenerators : Prop := ∀ (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, affineHeight2 (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * r ^ 2)

def NonexceptionalSUnitValuationBound (G : ℕ → ℕ) : Prop := ∀ (r k g : ℕ) (ε : ℝ), 3 * k + 2 ≤ g → r ≤ g → 3 ≤ ε * g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, valuationOrder2 q s = 0 ∧ ∀ j, valuationOrder2 q (u j) = 0) → affineHeight2 s ≤ T → (∀ j, affineHeight2 (u j) ≤ T) →
    ¬ Exceptional2 (G g) (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (valuationOrder2 q (u j - 1)) : ℝ) * logNorm2 q) / finrank ℚ K ≤
        ∑ q ∈ S, logNorm2 q + (4 * r ^ 2 + 1) * T + ε * ∑ j, affineHeight2 (u j) + (2 * r ^ 2 + 2 * k + G g)

def DiscriminantToValuationReduction : Prop := DiscriminantBoundFromGenerators → ∀ G : ℕ → ℕ, UnitEquationBound G → NonexceptionalSUnitValuationBound G

def ExplicitObstructionExclusion (G : ℕ → ℕ) : Prop := ∀ u g : ℕ, 1 ≤ u → g = 2000 * u ^ 5 → g ≤ G g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ¬ LocalConcentration K (1 / u) u (2 ^ (G g + 2) ^ g)

def ValuationToExclusionReduction : Prop := QuadraticUnitCircleCount → ExceptionalTupleCount → ∀ G, NonexceptionalSUnitValuationBound G → ExplicitObstructionExclusion G

def SumProductTelescoping : Prop := ∀ N₀ : ℕ → ℕ → ℕ, (∀ d n, 1 ≤ N₀ d n) → SumProductWith2 N₀ →
  ManyFoldWith2 fun h d n => (2 * N₀ d (h ^ 2 * (n + 1) - 1)) ^ h

def PrimeDefects : Prop := (∀ j x y, x ≤ y → expTower j x ≤ expTower j y) ∧ (∀ j x, x ≤ expTower j x) ∧
  (∀ d n u g : ℕ, u = expTower 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) → g = 2000 * u ^ 5 →
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (expTower 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      expTower 9 (10 ^ 9 * (n + 1) ^ 2 + d)) ∧
  ∀ h d n : ℕ, 2 ≤ h → (2 * expTower 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
    expTower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

theorem cases_of_input_bound (left : ObstructionOfSmallSumProduct) (transfer_prime_family_laws : PrimeDefects) (telescope : SumProductTelescoping)
    (none : ExplicitObstructionExclusion fun g => expTower 5 (10 ^ 8 * (g + 1) ^ 3)) : ThreeSets2 ∧ ManyTerms2 := by
  obtain ⟨mono, self, three, many⟩ := transfer_prime_family_laws
  have sp : ThreeSets2 := by
    intro d n F _ _ hF A B C N hA hB hC hU0Lt hNonzero hAN hBN hScaled hN
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ : ∃ u, u = expTower 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = 2000 * u ^ 5 := ⟨_, rfl⟩
    have hd : 3 * 10 ^ 8 * (n + 1) ^ 2 + d ≤ u := hu ▸ self _ _
    have hn : 0 < (n + 1) ^ 2 := by positivity
    have hG : g ≤ expTower 5 (10 ^ 8 * (g + 1) ^ 3) :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 1); omega) (self _ _)
    have hu' : expTower 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u := (mono 3 _ _ (Nat.le_add_right _ d)).trans hu.ge
    exact none u g (by omega) hg hG F (by omega)
      (left n u _ hu' Nat.one_le_two_pow F (by omega) A B C N hA hB hC hU0Lt hNonzero
        hAN hBN hScaled ((three d n u g hu hg).trans hN) h.1 h.2)
  refine ⟨sp, fun h d n hh F _ _ hF A hA => (telescope _ (fun d n => ?_) sp h d n hh F hF A hA).trans ?_⟩
  · have hn : 0 < (n + 1) ^ 2 := by positivity
    exact le_trans (by omega) (self 9 (10 ^ 9 * (n + 1) ^ 2 + d))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast many h d n hh) (le_max_of_le_left (Nat.cast_nonneg _))

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
