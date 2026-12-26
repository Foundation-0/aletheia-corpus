/- Reading edition
Defines the nondegeneracy alternative for generic sequences, the rank alternative giving
matching maximal minors, the height bound for parameter-free families, and a real
inequality chain linking several height quantities.
-/

module
public import P.AbelianHeights.A.ArchimedeanBoundInterfaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype Matrix

def nondegeneracyAlternative : Prop := ∀ G : ℕ → ℕ, Good G → QuantitativeInputs G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialData 𝒞 g) (E : IndependentParameterField)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (shiftDerivation : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F) (E₀ : Fin g → 𝓗.E) (f₀ : 𝒞.Φ),
  𝓗.Sized2 s → s ≤ e → ForGenericSequence e E w (.inl a₀) (.inl ∘ T) shiftDerivation x v → 𝓗.InOpenLocus x → aeval x (𝓗.D E₀) ≠ 0 →
  aeval x (𝒞.W f₀) ≠ 0 → Exceptional2 (G^[9] e) (x ∘ .inl ∘ T) ∨
    (𝓗.InOpenLocus w ∧ aeval w (𝓗.D E₀) ≠ 0 ∧ aeval w (𝒞.W f₀) ≠ 0 ∧
      ∀ t, ConePolynomialData.IsConeTangent 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧ ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0)

def rankAlternative : Prop := ∀ G : ℕ → ℕ, Good G → QuantitativeInputs G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialData 𝒞 g) (E : IndependentParameterField)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (shiftDerivation : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F),
  𝓗.Sized2 s → s ≤ e → ForGenericSequence e E w (.inl a₀) (.inl ∘ T) shiftDerivation x v → Exceptional2 (G^[9] e) (x ∘ .inl ∘ T) ∨
    ∃ (k : ℕ) (col : Fin k → E.τ × 𝓗.E), isMaximalNonzeroMinor (fun c q => 𝓗.relationPairing w a₀ (fun l => shiftDerivation q.1 (w l)) c q.2) col ∧
      isMaximalNonzeroMinor (fun c q => 𝓗.relationPairing x a₀ (v q.1) c q.2) col

def heightBound11 : Prop := ∀ G : ℕ → ℕ, Good G → QuantitativeInputs G → ∀ (e : ℕ) (E : IndependentParameterField) (ι F : Type) [Fintype ι]
  [Field F] [NumberField F] (w : ι → E.K) (x : ι → F), IsEmpty E.τ → E.StructuralData e w → Specialises2 w x →
    logHeight x ≤ G^[9] e * finrank ℚ F

def heightInequalityChain : Prop := ∀ (s steps2 g n k k₁ : ℕ) (m c e d' X offset22 crossTerm hπ hG hD hW : ℝ),
  k ≤ g → g ≤ s → n ≤ s → 8 * (s + 1) ^ 3 ≤ steps2 → 0 ≤ c → 1 ≤ e → d' ≤ s → 0 ≤ X → 0 ≤ offset22 →
  2 * hπ + (k * (m - 1) - 1 / (goodConditionParameter g n + 1 : ℝ)) * (e * X) ≤ k * hG + c * d' →
  hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + crossTerm) / (steps2 + 1) + c →
  hG / e ≤ (m + 1 + 1 / (steps2 + 1 : ℝ)) * X + offset22 + c →
  (g + 2 - 1 / (goodConditionParameter g n + 1 : ℝ)) * (e * X) ≤ hD + s * d' →
  (k₁ - 1 / (goodConditionParameter g n + 1 : ℝ)) * (e * X) ≤ hW + s * d' →
  crossTerm ≤ s * (offset22 + X + 1) →
    2 * X ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * offset22 + 10 * (s + 1) ^ 3 * (c + 1)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
