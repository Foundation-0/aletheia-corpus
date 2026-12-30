import AbcConjecture.NumberFields.TorusDescent.Saturation
import AbcConjecture.NumberFields.RelativeDiscriminant.TorusInequality

noncomputable section
namespace AbcNumberFields.Relative
open Polynomial NumberField Module AbcNumberFields.TorusTowers AbcNumberFields.DegreeFree
open AbcVojtaHyperbolicity (ht normalizedLogRadical)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def charCoeff (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def excess (x₀ : F) : ℝ := ht x₀ - normalizedLogRadical x₀ - logRootDisc F

variable {k} {d : ℕ}

def slope (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((ofCoeff (charCoeff k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (ofCoeff (charCoeff k d x₀))))

def IsArc (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rootSymbols γ, PowerSeries.coeff 0 f = 0 → f = 0

def logSlope (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def HasArcs {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k) (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 → MvPolynomial.aeval γ (ξ i) = 0

def LiesOver (P : FinitePlace F) (w : FinitePlace k) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def Symbols : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ symbolSize d ∧
  (∀ i, V.EffectiveHeightInequalities.Bounded (symbolSize d) (ξ i)) ∧ ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
    LinearIndependent k v.row → HasArcs ξ (charCoeff k d x₀) v →
    LatticeGain (fun i : {i // MvPolynomial.aeval (charCoeff k d x₀) (ξ i) ≠ 0} => MvPolynomial.aeval (charCoeff k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (charCoeff k d x₀) (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * excess x₀ - symbolSize d)

def RootCongruence : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ symbols n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logJet s) ≤ 1) → q.Prime → d < q → IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ symbols n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w (logJet s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (logJet x - ρ * e) < 1

def ArcRoots : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L)) (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → IsArc (charCoeff k d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    ofCoeff (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (slope x₀ u)

def SlopeBounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  IsArc (charCoeff k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (logSlope (charCoeff k d x₀) u f)) ≤ 1) →
    w (slope x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (slope x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.aeval (charCoeff k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (charCoeff k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (logSlope (charCoeff k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 → w (slope x₀ u) < 1

def SlopeMinor : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row → (∀ b, ∃ γ, IsArc (charCoeff k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (slope x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (slope x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (slope x₀ (v b))).det

def PlacesOver : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ), (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W = finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def RamificationSum : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), LiesOver P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * logRootDisc F

def CuspSum : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def RowBound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (loss : FinitePlace F → ℝ), (∀ P ∉ s, loss P = 0) ∧
    ∑ P ∈ s, loss P ≤ finrank ℚ F * (normalizedLogRadical x₀ + logRootDisc F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), LiesOver P w →
      (∀ t : k, ∃ γ, IsArc (charCoeff k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charCoeff k d x₀) f ≠ 0 →
        w (logSlope (charCoeff k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charCoeff k d x₀) f)) ≤ 1) →
      P (slope x₀ u) ≤ Real.exp (loss P) * min (P x₀) (P (1 - x₀))

def SlopeGain : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ, IsArc (charCoeff k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charCoeff k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (charCoeff k d x₀) f ∧
      ∀ b, V b l / x l = logSlope (charCoeff k d x₀) (v b) f) →
  LatticeGain x V (s * excess x₀ - symbolSize d)

def RootCongruenceOf : Prop := CompanionRoots → SymbolsSplit → CriticalBound → RootCongruence
def ArcRootsOf : Prop := SymbolSizes → SymbolsSplit → ArcRoots
def SlopeBoundsOf : Prop := SymbolSizes → ArcRoots → RootDerivative → RootDerivativeTame → RootCongruence → SlopeBounds
def SlopeMinorOf : Prop := ArcRoots → SlopeMinor
def RowBoundOf : Prop := SlopeBounds → RamificationSum → RowBound
def SlopeGainOf : Prop := SlopeBounds → SlopeMinor → PlacesOver → CuspSum → RowBound → SlopeGain
def SymbolsOf : Prop := SymbolSizes → SlopeGain → Symbols

end AbcNumberFields.Relative
