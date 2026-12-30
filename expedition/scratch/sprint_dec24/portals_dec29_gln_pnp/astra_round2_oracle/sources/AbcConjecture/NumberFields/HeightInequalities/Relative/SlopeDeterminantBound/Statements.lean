import AbcConjecture.NumberFields.RelativeDiscriminant.Symbols
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.SlopeDeterminantBound

noncomputable section
namespace AbcNumberFields.Relative
open Polynomial NumberField Module AbcNumberFields.TorusTowers AbcNumberFields.DegreeFree
open AbcVojtaHyperbolicity (ht normalizedLogRadical)

def Under {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B) (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def slopeMinor {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (slope x₀ (v b))).det

open Classical in
def rowLoss {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def RowBoundAt (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F)
    (loss : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), LiesOver P w →
    (∀ t : k, ∃ γ, IsArc (charCoeff k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charCoeff k d x₀) f ≠ 0 →
      w (logSlope (charCoeff k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charCoeff k d x₀) f)) ≤ 1) →
    P (slope x₀ u) ≤ Real.exp (loss P) * min (P x₀) (P (1 - x₀))

def GainHyp (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, IsArc (charCoeff k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charCoeff k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (charCoeff k d x₀) f ∧
      ∀ b, V b l / x l = logSlope (charCoeff k d x₀) (v b) f

def PlaceBelow : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, Under ι W w) ∧ (∀ W w w', Under ι W w → Under ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def OrderValue : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def ResiduePrime : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ, q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def LogProduct : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def ColumnSum : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W = finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def RowPlace : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ), finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → LiesOver P w → order w π = 1 → (∀ t : k, ∃ γ, IsArc (charCoeff k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charCoeff k d x₀) f ≠ 0 →
    w (logSlope (charCoeff k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charCoeff k d x₀) f)) ≤ 1) →
  P (slope x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (slope x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (slope x₀ u) * P (algebraMap k F π) < 1)

def UniformiserOrders (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), LiesOver P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P

def WildSum : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), UniformiserOrders k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), rowLoss d x₀ e P ≤ finrank ℚ F * (10 * (d + 1) ^ 3)

def TameSum : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 → UniformiserOrders k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), rowLoss d x₀ e P ≤ finrank ℚ F * (normalizedLogRadical x₀ + logRootDisc F)

def LossSupport : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → UniformiserOrders k e →
    (Function.support (rowLoss d x₀ e)).Finite

def RowBoundFrom : Prop := PlaceBelow → OrderValue → ResiduePrime → RowPlace → WildSum → TameSum → LossSupport →
  RowBound

def DetUltra : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ) (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def MinorFinite : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (loss : FinitePlace F → ℝ) (W : FinitePlace L) (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k), GainHyp k d s e x₀ v x V →
  RowBoundAt k d x₀ loss → Under (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, InLattice w x ((C * V) a)) →
    W (slopeMinor x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (loss (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def MinorArch : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k),
  GainHyp k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (slopeMinor x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def GainDescends : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), Under (algebraMap k L) W w → (∀ a, InLattice w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → LatticeGain x V G

def ColumnTotal : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (loss : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F) (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, loss P = 0) → ∑ P ∈ S, loss P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (loss (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def SymbolConst : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤ symbolSize d

def SlopeGainFrom : Prop := SlopeMinor → PlacesOver → RowBound → MinorFinite → MinorArch → GainDescends →
  ColumnTotal → SymbolConst → SlopeGain

def RowPlaceOf : Prop := SlopeBounds → OrderValue → RowPlace
def TameSumOf : Prop := RamificationSum → TameSum
def LossSupportOf : Prop := RamificationSum → LossSupport
def MinorFiniteOf : Prop := DetUltra → PlaceBelow → MinorFinite
def MinorArchOf : Prop := SlopeBounds → AbcNumberFields.Extra.Towers.Symbols.DetArch → MinorArch
def GainDescendsOf : Prop := PlacesOver → LogProduct → ColumnSum → GainDescends
def ColumnTotalOf : Prop := PlacesOver → ColumnSum → CuspSum → ColumnTotal

end AbcNumberFields.Relative
