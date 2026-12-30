module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Charts
open AbcVojtaHyperbolicity NumberField Height Real Module MvPolynomial

def onChart (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure Cover (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  pieces : ℕ
  terms : ℕ
  chart : Fin pieces → Fin (P.M + 1)
  s : Fin pieces → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin pieces → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chart t = b, onChart P b (r t * s t) = den
  c : Fin pieces → Fin N → Fin terms → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin pieces → Fin terms → Fin m → Fin P.n → P.K
  expand : ∀ t i, onChart P (chart t) (s t) * (f i / P.x (chart t) ^ k) =
    ∑ a, onChart P (chart t) (c t i a) * ∏ l, P.logJacobian (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    onChart P (chart t) (s t * P.g j ^ n) * u t a l i = onChart P (chart t) p ∧
    onChart P (chart t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = onChart P (chart t) p'

def logNorm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def MeetsAt (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure LocalBounds {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (bad : FinitePlace F → Prop) (atInf : Fin m → InfinitePlace F → B)
    (atFin : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (atInf l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (atFin l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ bad w → ∀ l i, w (U (atFin l w) i) = 1

def OnVariety (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0

def ExistsCover : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.IsLogForm m k (f i)) → Nonempty (Cover P m k f)

def BoundsOfCover : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → Cover P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.logJacobian (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : Point P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.logJacobian (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (atInf : Fin m → InfinitePlace F → Fin n) (atFin : Fin m → FinitePlace F → Fin n),
        LocalBounds k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.logJacobian (u a)))
          (fun a i => z.val (u a i)) (MeetsAt P fun b => z.val (P.x b)) atInf atFin

def SumOverPlaces : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (bad : FinitePlace F → Prop)
  (atInf : Fin m → InfinitePlace F → B) (atFin : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | bad w}.Finite → LocalBounds k R y x J U bad atInf atFin →
  logHeight y ≤ k * logHeight x + ∑ l, frameSum J U (atInf l) (atFin l) + m * (∑ᶠ (w) (_ : bad w), logNorm w) +
    (m + 2) * finrank ℚ F * log R

def CountOverPlaces : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.truncCount y = (∑ᶠ (w) (_ : MeetsAt P y w), logNorm w) / finrank ℚ F ∧ 0 ≤ P.truncCount y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | MeetsAt P y w}.Finite)

def FormsOfFrames : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), FrameVojta 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.DenseOpen f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.HeightIneq m k U d ε fun L => m * (err C L / d) + C'

def FormsOfBounds : Prop := ExistsCover → BoundsOfCover → SumOverPlaces → CountOverPlaces → FormsOfFrames

def ChartsOfForms : Prop := CountOverPlaces → FormsOfFrames → ChartsOf ∧ ChartsSharpOf

def LinePair : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.IsLogForm 1 0 (f i)) ∧ ∀ U : P.DenseOpen f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.HeightIneq 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ normalizedLogRadical x + err (log |(discr F : ℝ)|)

def LineOfPair : Prop := LinePair → LineOf

def PointsOffHypersurface : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → OnVariety P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b

def SmoothIsPrime : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F

structure Model {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  e_zero : e 0 = 0
  x_eq : ∀ b, P.x b = ι (γ b) * z (e b)
  onto : ∀ i, ∃ b, e b = i
  const_mem : ∀ b c, ι c ∈ P.chart b
  empty : ∀ j, P.g j = 1
  generic : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.der j (z i.succ.castSucc) = if i = j then 1 else 0

def ExistsModel : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (Model P (rename (Fin.cast (congrArg (· + 2) h)) F))

def ResidueForm : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : Model P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.IsLogForm 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))

def HypersurfaceOfModel : Prop := PointsOffHypersurface → SmoothIsPrime → ExistsModel → ResidueForm → HypersurfaceOf

theorem chartsOf_of (cover : ExistsCover) (bounds : BoundsOfCover) (sum : SumOverPlaces) (count : CountOverPlaces)
    (forms : FormsOfBounds) (errors : ChartsOfForms) : ChartsOf ∧ ChartsSharpOf :=
  errors count (forms cover bounds sum count)

theorem lineOf_of (pair : LinePair) (glue : LineOfPair) : LineOf := glue pair

theorem hypersurfaceOf_of (points : PointsOffHypersurface) (prime : SmoothIsPrime) (model : ExistsModel)
    (residue : ResidueForm) (glue : HypersurfaceOfModel) : HypersurfaceOf := glue points prime model residue

end AbcNumberFields.V.Charts
