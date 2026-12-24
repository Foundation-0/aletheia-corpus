/- Reading edition
Defines comparison principles for digit extensions, projected cuts, shift models, and
interpolation along chains, together with the operation of shearing and truncating
coordinates.
-/

import P.Arithmetic.P.PreliminaryLevelConstructions

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

def IndependentExtension : Prop := ∀ {Γ Δ Θ : Type} {T : SampleDomain → Γ} {Z : SampleDomain → Δ} {E : SampleDomain → Θ},
    Indep T Z → Loc E →
  ∃ g : RenamingGroup, rename2 g T = T ∧ Indep (pair2 (rename2 g E) T) Z

def StabilizerProjectionBound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n : ℕ}
    {lam η e : ℝ} {Γ Δ : Type}
  (S : TowerTransport target3 n lam η) {Z : SampleDomain → Γ} {T : SampleDomain → Δ} {y : S.W.M.F} {r : target3.M.F}, Loc Z → Loc T →
      Invariant2 T y →
  (∀ g : RenamingGroup, rename2 g Z = Z → dist r (S.pushforward (g • y)) ≤ e) → dist r (S.pushforward (stabilizerProj Z y)) ≤ e

def ApproxShiftTransfer : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
  [AddCommGroup Γ] {x y : (SampleDomain → Γ) → W.M.F} {Z : SampleDomain → Δ} {f : Δ → Γ} {z : W.M.F} {a b : ℝ}, Eqv x →
      EquivariantPolarFamily y → Invariant2 Z z →
  ApproxLe a x y → ApproxShiftInvariant b y Z f z → ApproxShiftInvariant (2 * a + 2 * b) x Z f z

def PrependDigitLevelComparison : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η l), CutParameters p n l (upperLevel η l) (upperScaleNN η l) t J →
      PrimeCoordinates.WindowParams p η l → j < n →
  1 ≤ ρ → ThreePointSplit l (upperLevel η l) (upperScaleNN η l) t (prependDigit (L.G j)) (L.G j) (L.q j) ∧
    EquivariantPolarFamily (projectedShift W l fun E => ρ • L.q j E) ∧ Le (projectedShift W l fun E => ρ • L.q j E) fun E =>
            l • L.G (j + 1) E

def ShiftedParameterComparison : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η' l), CutParameters p n l (upperLevel η l) (upperScaleNN η l) t J →
      PrimeCoordinates.WindowParams p η l →
  PrimeCoordinates.WindowParams p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, ThreePointSplit l (upperLevel η l) (upperScaleNN η l) t (L.G (j + 1)) (L.G j) q ∧
      Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def ProjectedCutExistence : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}
    (θ : ℝ≥0)
  {y : LevelFunction W (j + 1)} {y' : LevelFunction W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, isProjectedCut θ y y' y₄

def ProjectedCutComparison : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t d π : ℝ}
  {x y q y₄ : LevelFunction W (j + 1)} {x' y' : LevelFunction W j}, 7 ≤ p → ThreePointSplit l θ R t x x' q → Eqv y → Eqv y' →
      isProjectedCut θ y y' y₄ →
  0 ≤ t → (∀ E E₂, Uniform2 (pair2 E E₂) → norm2 (fixedProj (shiftedThreePointCut θ y y' E E₂)) ≤ π) →
  (ApproxLe d (fun E => l • x E) y → ApproxLe d (fun E => l • x' E) y' →
      ApproxLe (6 * d + 2 * √(20 * l * t * π)) q y₄) ∧
  (ApproxLe d y (fun E => l • x E) → ApproxLe d y' (fun E => l • x' E) →
      ApproxLe (6 * d + 2 * √(20 * l * t * π)) y₄ q)

def VarianceDistanceBound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {d η η' ν : ℝ}
  {D : WeightedSupportSystem W} (L : OrderedLevels D η l) (L' : OrderedLevels D η' l) {y : LevelFunction W j}, PrimeCoordinates.WindowParams p η l →
      PrimeCoordinates.WindowParams p η' l →
  j * windowLogWidth η ≤ 1 → j * windowLogWidth η' ≤ 1 → Eqv y → ApproxLe d (fun E => l • L'.G j E) y →
      (ApproxLe d y fun E => l • L.G j E) →
  (∀ E, Uniform2 E → norm2 (fixedProj (y E)) ≤ ν) → ∀ E, Uniform2 E →
  dist (y E) (l • L'.G j E) ^ 2 ≤ l ^ 2 * (j * (windowLogWidth η - windowLogWidth η')) + (d + ν) * (4 * l + (d + ν))

def PreLineDecomposition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x x' : LevelFunction W j},
  EquivariantPolarFamily x → (Le x fun E => c • partitionValue W E) → EquivariantPolarFamily x' → ∀ A₁ A₂, Uniform2 (pair2 A₁ A₂) → ∀ s : ℤ,
  pre c x (linearCombo A₁ A₂ s) ⊞₂ pre c x' A₂ =
    c • partitionValue W (pair2 (basePDigit p 0 ∘ A₁) (basePDigit p 0 ∘ A₂)) ⊞₂
        (x (linearCombo (down3 p j ∘ A₁) (down3 p j ∘ A₂) s) ⊞₂ x' (down3 p j ∘ A₂))

def PreTransformBounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x : LevelFunction W j},
  EquivariantPolarFamily x → (Le x fun E => c • partitionValue W E) →
  EquivariantPolarFamily (pre c x) ∧ Le (pre c x) (fun E => c • partitionValue W E) ∧ ∀ x', EquivariantPolarFamily x' → Le x x' →
          Le (pre c x) (pre c x')

def PrependDigitComparisonLift : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t : ℝ}
  {x q : LevelFunction W (j + 1)} {x' : LevelFunction W j}, 7 ≤ p → θ + R = 3 * l → ThreePointSplit l θ R t x x' q →
  ThreePointSplit l θ R t (prependDigit x) (prependDigit x') (pre R q)

def ProjectionPreCommutation : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}
    {l R ρ : ℝ≥0} {q : LevelFunction W j},
  l ≤ ρ * R → EquivariantPolarFamily q → ∀ E, Uniform2 E → projectedShift W l (fun E => ρ • pre R q E) E =
      pre l (projectedShift W l fun E => ρ • q E) E

def DiagonalPartitionIdentity : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {η : ℝ}
  {D : WeightedSupportSystem W} (L : OrderedLevels D η l) (E : SampleDomain → ZMod (p ^ j)), Uniform2 E → prependedLevel L j j E = partitionValue W E

def IteratedPreEstimate : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
    {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η l), CutParameters p n l (upperLevel η l) (upperScaleNN η l) t J →
      PrimeCoordinates.WindowParams p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, ThreePointSplit l (upperLevel η l) (upperScaleNN η l) t (prependedLevel L (i + 1) (j + 1)) (prependedLevel L i j) q ∧
    EquivariantPolarFamily (projectedShift W l fun E => ρ • q E) ∧ Le (projectedShift W l fun E => ρ • q E) fun E =>
            l • prependedLevel L i (j + 1) E

def ShiftLevelExistence : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
    {j Q : ℕ} [NeZero Q] {Δ : Type}
  (l : ℝ≥0) {J m : ℝ} {Z : SampleDomain → Δ} {x : Δ → ZMod Q} {a : W.M.F}, ShiftModelParameters Z x a j m J → ∃ Y : LevelFunction W j,
      isShiftModel Z x a l Y

def ShiftLevelApproximation : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : SampleDomain → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : LevelFunction W j},
      CutParameters p n l θ R t J → j ≤ n →
  ShiftModelParameters Z x a j m J → isShiftModel Z x a l Y → ApproxPrimeShift Z x a j m J d → ∀ V : SampleDomain → ℤ, Indep V Z →
      (∀ ω, 2 * |(V ω : ℝ)| ≤ m) →
  ∀ E, Uniform2 E → prob (fun ω => E ω ≠ project2 _ V ω) ≤ J⁻¹ ^ 4 → dist (projectedShift2 Z x a l V) (Y E) ≤ d + 1

def ShiftLevelPartitionBound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : SampleDomain → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : LevelFunction W j},
      CutParameters p n l θ R t J → j ≤ n →
  ShiftModelParameters Z x a j m J → isShiftModel Z x a l Y → ApproxPrimeShift Z x a j m J d → ApproxLe (d + 1) Y fun E => l • partitionValue W E

def ShiftLevelLowerBound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : SampleDomain → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y r : LevelFunction W j},
      CutParameters p n l θ R t J → j ≤ n →
  ShiftModelParameters Z x a j m J → isShiftModel Z x a l Y → EquivariantPolarFamily r → (Le r fun E => l • partitionValue W E) → Lower Z x a r d →
      ApproxLe (d + 1) r Y

def ProjectedUpperComparison : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R ρ : ℝ≥0} {t J m d ν : ℝ} {Z : SampleDomain → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : LevelFunction W j},
      CutParameters p n l θ R t J →
  j ≤ n → ShiftModelParameters Z x a j m J → isShiftModel Z x a l Y → EquivariantPolarFamily q → 1 ≤ ρ →
      (∀ E, Uniform2 E → norm2 (q E) ≤ 2 * ρ * l * t) →
  EquivariantPolarFamily (projectedShift W l q) → approxShiftWithLevel Z x a q m J d → (∀ E, Uniform2 E → norm2 (fixedProj (Y E)) ≤ ν) →
  ApproxLe (d + 1 + 2 * √(6 * ρ * l * t * ν)) Y (projectedShift W l q)

def ApproximationShiftBounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
    {n j Q : ℕ} [NeZero Q]
  {l θ R : ℝ≥0} (ρ : ℝ≥0) {t J m e : ℝ} {X : SampleDomain → ZMod Q} {a : W.M.F} {y : LevelFunction W j},
      CutParameters p n l θ R t J → j ≤ n →
  ShiftModelParameters X id a j m J → Eqv y → (p : ℝ) ^ n ≤ m →
  (∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) →
  ApproxPrimeShift X id (ρ • a) j m J (2 * ρ * e) ∧
  (∀ (r : LevelFunction W j) (c : ℝ), Eqv r → Le r (fun E => l • partitionValue W E) → ApproxLe c r (fun E => ρ • y E) →
    Lower X id (ρ • a) r (c + 2 * ρ * e + 1)) ∧
  ∀ (q : LevelFunction W j) (b : ℝ), ApproxLe b y q → approxShiftWithLevel X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e))

def InitialChainTransfer : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0} {t J η : ℝ}
  {D : WeightedSupportSystem W} (L : OrderedLevels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ImportedChain n q)
  {I : Finset CoordSlot},
  CutParameters p n l θ R t J → PrimeCoordinates.WindowParams p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
      (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  RationalPairAbove L c I 0 (lowerScaleNN η l • partitionValue W fun ω (i : Fin n) => c.X i ω)

def IndependentSumSplit : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {σ Γ : Type}
    [Fintype σ] [DecidableEq σ]
  {Z : σ → SampleDomain → Γ} {x : σ → W.M.F} {s : Finset σ} {i : σ}, mutuallyIndep Z →
      (∀ α, InFixedPolar (x α) ∧ Invariant2 (Z α) (x α)) → i ∈ s →
  coneSum s x = x i ⊞₂ coneSum (s.erase i) x

def InterpolationConstantSplit : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : WeightedSupportSystem W} (L : OrderedLevels D η l) {c : Fin k → ℤ} {E : SampleDomain → ZMod (p ^ n)} {Z : SampleDomain → Δ}
  {y : Fin k → W.M.F},
  PrimeCoordinates.WindowParams p η l → j ≤ n → (Function.Injective fun i => (c i : ZMod p)) → Uniform2 E → Indep E Z →
      (∀ v, Invariant2 Z (y v)) →
  ∀ (α : ℝ≥0) (s : ℤ), fiberInterpInt p c (fun v => α • (L.G j).up n E ⊞₂ y v) s =
      ((k : ℝ≥0) * α) • (L.G j).up n E ⊞₂ fiberInterpInt p c y s

def InterpolationLineSplit : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : WeightedSupportSystem W} (L : OrderedLevels D η l) {c : Fin k → ℤ} {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {Z : SampleDomain → Δ}
  {y : Fin k → W.M.F}
  {x : ℤ → W.M.F}, PrimeCoordinates.WindowParams p η l → j < n → 3 ≤ k →
      (Function.Injective fun i => (c i : ZMod p)) →
  Uniform2 (pair2 E₁ E₂) → Indep (pair2 E₁ E₂) Z → (∀ v, Invariant2 Z (y v)) →
  (∀ s, x s = lowerScaleNN η l • (L.G (j + 1)).up n (linearCombo E₁ E₂ s) ⊞₂ lowerScaleNN η l • (L.G j).up n E₂) → ∀ s : ℤ,
  fiberInterpInt p c (fun v => x (c v) ⊞₂ y v) s = fiberInterpInt p c (fun v => x (c v)) s ⊞₂ fiberInterpInt p c y s ∧
    dist (fiberInterpInt p c (fun v => x (c v)) s) ((k : ℝ≥0) • x s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2

def shearAndTruncate {N n : ℕ} (E : SampleDomain → Fin (n + 1) → ZMod N) (i : Fin n) (v : ℤ) : SampleDomain → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc + v * E ω i.succ else E ω a.castSucc

def coordinateTransferEstimate : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n k : ℕ}
    {l : ℝ≥0} {t η : ℝ}
  {Δ : Type} {D : WeightedSupportSystem W} (L : OrderedLevels D η l) {c : Fin k → ℤ} {E : SampleDomain → Fin (n + 1) → ZMod (p ^ n)}
  {Z : SampleDomain → Δ}
  {y : Fin k → W.M.F} (i : Fin n), PrimeCoordinates.WindowParams p η l → 0 < t → η ≤ t⁻¹ ^ 2 → 3 ≤ k → (l : ℝ) ≤ k →
  (Function.Injective fun a => (c a : ZMod p)) → Uniform2 E → Indep E Z → (∀ v, Invariant2 Z (y v)) →
  dist ((k : ℝ≥0)⁻¹ • fiberInterpInt p c (fun v => scaledLevelSum L n (shearAndTruncate E i (c v)) ⊞₂ y v) 0)
    (scaledLevelSum L n (shearAndTruncate E i 0) ⊞₂ (k : ℝ≥0)⁻¹ • fiberInterpInt p c y 0) ≤ 2 / t

def ShearedChainTransferBound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ImportedChain n q)
  {I : Finset CoordSlot}
  {u : W.M.F} (i : Fin n) (v : ℕ) {E : SampleDomain → Fin (n + 1) → ZMod (p ^ n)}, CutParameters p n l θ R t J →
      PrimeCoordinates.WindowParams p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) →
      Invariant2 (restrictTo I) u →
  RationalPairAbove L c I δ u → (v : ℝ) ≤ J ^ 40 → Uniform2 E → Indep E (restrictTo I) →
  dist (scaledLevelSum L n (shearAndTruncate (fun ω a => E ω a + project2 _ (lift2 (c.X a)) ω) i v) ⊞₂ (c.box i).g v • u)
    (scaledLevelSum L n (shearAndTruncate E i v) ⊞₂ (c.box i).g v • u) ≤ δ + 1 / 2

def BoxAverageEstimate : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n k : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ImportedChain n q)
  {I : Finset CoordSlot}
  {u : W.M.F} (i : Fin n) (v : Fin k → ℕ), CutParameters p n l θ R t J → PrimeCoordinates.WindowParams p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹ ^ 2 →
      (∀ i ≤ n, c.name i ∈ I) → Invariant2 (restrictTo I) u →
  RationalPairAbove L c I δ u → 3 ≤ k → (l : ℝ) ≤ k → (∀ a, (v a : ℝ) ≤ J ^ 40) →
      (Function.Injective fun a => (v a : ZMod p)) →
  Invariant2 (restrictTo I) ((k : ℝ≥0)⁻¹ • fiberInterpInt p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    RationalPairAbove L c I (δ + 2) ((k : ℝ≥0)⁻¹ • fiberInterpInt p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0)

def ChainShiftAndLowerBounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J m η δ e : ℝ} {D : WeightedSupportSystem W} (L : OrderedLevels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)]
  (c : ImportedChain n q) {I : Finset CoordSlot}
  {u : W.M.F}, CutParameters p n l θ R t J → PrimeCoordinates.WindowParams p η l →
      (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → Invariant2 (restrictTo I) u → RationalPairAbove L c I δ u →
  (∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) → m * J ^ 5 ≤ q n → (n : ℝ) ≤ J →
      ∀ (i : Fin n) (x : _ → ZMod (q i)),
  x ∘ restrictTo (insert (c.name n) I) = c.X i →
  ApproxPrimeShift (restrictTo (insert (c.name n) I)) x ((l / lowerScaleNN η l) • u) (n - i) m J (4 * n * e) ∧
    Lower (restrictTo (insert (c.name n) I)) x ((l / lowerScaleNN η l) • u) (fun E => l • L.G (n - i) E) (2 * δ)

end ArithmeticCore.E.Admissible9
