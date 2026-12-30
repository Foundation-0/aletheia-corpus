module
public import AbcConjecture.NumberFields.TorusDescent.Descent

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
open Polynomial AbcNumberFields.SharpDiscriminant.StateDescentLemmas

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def companion (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def monicDerivative (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def criticalValues (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (companion n (monicDerivative n g)) (hasseDeriv k g)).charpoly

def symbols : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ symbols n (monicDerivative n g) ++
      (List.range (n + 1)).flatMap fun k => symbols n (criticalValues n k g)

def ofCoeff {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def rootSymbols {d : ℕ} (t : Fin d → R) : List R :=
  symbols d (ofCoeff t) ++ symbols d ((-1) ^ d * (ofCoeff t).comp (1 - X))
end Symbols

def SymbolSizes : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), rootSymbols (φ ∘ t) = (rootSymbols t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, Small 2 (symbolSize d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def CriticalBound : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def logJet {L : Type} [Field L] (y : PowerSeries L) : L := PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def CompanionRoots : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ) (a : Fin n → R) (h : R[X]),
  (aeval (companion n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))

def SymbolsSplit : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ) (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ symbols n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def RootDerivative : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ symbols n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logJet s) ≤ 1) →
    w (logJet x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ symbols n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧ w (logJet s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (logJet x - ρ * e) < 1

def RootDerivativeTame : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ symbols n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logJet s) ≤ 1) → w (logJet x) ≤ 1

def SymbolsSplitOf : Prop := SeriesRoot → CompanionRoots → SymbolsSplit
def RootDerivativeOf : Prop := CompanionRoots → SymbolsSplit → CriticalBound → RootDerivative ∧ RootDerivativeTame

end AbcNumberFields.TorusTowers
