module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

def GraphPresentationExists : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ h : MvPolynomial ι ℂ, h ∉ P → ∃ (d : ℕ) (𝒢 : GraphData ι d), 𝒢.IsPresentation P h

def ZeroLocusClosureOffDisc : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), P.IsPrime → 𝒢.IsPresentation P h →
      zeroLocus ℂ P ⊆ closure (zeroLocus ℂ P ∩ {x | eval (𝒢.coords x) 𝒢.disc ≠ 0})

def HypersurfaceComplementConnected : Prop :=
  ∀ (d : ℕ) (D : MvPolynomial (Fin d) ℂ), D ≠ 0 → IsConnected {s : Fin d → ℂ | eval s D ≠ 0}

def LinewisePolynomial : Prop :=
  ∀ (d : ℕ) (D : MvPolynomial (Fin d) ℂ) (q : (Fin d → ℂ) → ℂ) (e : ℕ) (C : ℝ), D ≠ 0 →
    ContinuousOn q {s | eval s D ≠ 0} →
    (∀ s v : Fin d → ℂ, eval s D ≠ 0 → DifferentiableAt ℂ (fun z : ℂ => q (s + z • v)) 0) →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → ‖q s‖ ≤ C * (1 + ‖s‖) ^ e) →
      ∃ R : MvPolynomial (Fin d) ℂ, ∀ s : Fin d → ℂ, eval s D ≠ 0 → q s = eval s R

def MonicCoverConnected : Prop :=
  ∀ (d : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℂ)) (D : MvPolynomial (Fin d) ℂ),
    F.Monic → Irreducible F → D ≠ 0 →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable) →
      IsConnected {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ evalPair F p.1 p.2 = 0}

def MonicCoverConnectedOf : Prop :=
  HypersurfaceComplementConnected → LinewisePolynomial → MonicCoverConnected

def ImmersionOpenIntoGraph : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), 𝒢.IsPresentation P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      d ≤ Module.finrank ℂ E → ∀ (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V →
        ContDiffOn ℂ 1 Φ V → Function.Injective (fderiv ℂ Φ w₀) →
        (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) → eval (𝒢.coords (Φ w₀)) 𝒢.disc ≠ 0 →
          ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' V

end AbcNumberFields.ThetaHeights
