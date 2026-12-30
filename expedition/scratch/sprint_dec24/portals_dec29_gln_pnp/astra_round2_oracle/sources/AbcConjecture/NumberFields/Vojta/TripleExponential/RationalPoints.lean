module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Fibre
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Statement
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement
public import AbcConjecture.NumberFields.Chevalley.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcVojtaHyperbolicity NumberField Height MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities AbcNumberFields.V.Charts
open Fintype (card)

def VojtaRatWith (E : ℕ → ℕ) (q : ∀ P : Pair, (Fin P.n → Fin (P.M + 1)) → Prop) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : Charts.Cover P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (z : P.K), q P T → PairBounded g P T → CoverBounded g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, z * f i = aeval P.x (p i)) → ∀ y : Fin (P.M + 1) → ℚ, Specialises P.x y →
      Exceptional (E g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) ≤ m * P.truncCount y + (k + 1 / (g + 1) : ℝ) * logHeight y + E g

def VojtaRatTower : Prop :=
  VojtaRatWith (fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) fun P T => AlgebraicIndependent ℚ (P.x ∘ T)

def HypersurfaceRatTower : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
        Bounded (tower 3 (10 ^ 26 * (g + 1) ^ 30)) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ (tower 3 (10 ^ 26 * (g + 1) ^ 30) : ℕ)

variable (E : ℕ → ℕ)

def QuotFramesRat : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (u : κ → ℚ) (v' : σ → κ → ℚ),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → κ) (b : FinitePlace ℚ → σ → κ),
        (∀ w, tangentJac u v' (a w) ≠ 0) → (∀ w, tangentJac u v' (b w) ≠ 0) →
        frameSum (tangentJac u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def GradientBound : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g

def QuotientsDefined (e : ℕ) (P : Pair) {F : Type} [Field F] (z : Point P.K F) : Prop :=
  ∀ f, QuotOfSize e P.x f → f ∈ z.A

variable (a : ℕ) (G : ℕ → ℕ)

def PairPoint : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), P.M + 1 ≤ a → PairBounded g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
    ∃ z : Point P.K F, QuotientsDefined g P z ∧ ∀ b, P.x b ∈ z.A ∧ z.val (P.x b) = y b

def PairCalculus : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), PairBounded g P T →
  (∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, Bounded ((g + 1) ^ 2) R ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0) ∧
  (DualTo P T → (∀ u j, QuotOfSize g P.x u → QuotOfSize (G g) P.x (P.der j u)) ∧
    ∀ u, (∀ i, QuotOfSize g P.x (u i)) → QuotOfSize (G g) P.x (P.logJacobian u))

def BoundsOfCoverQuot : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : Charts.Cover P m k f), f ≠ 0 → PairBounded g P T → DualTo P T → CoverBounded g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K), n ≤ g ^ 3 ∧ R ≤ 2 ^ G g ∧ (∀ i, QuotOfSize (G g) P.x (f i)) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.logJacobian (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : Point P.K F), QuotientsDefined (G g) P z →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.logJacobian (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (atInf : Fin m → InfinitePlace F → Fin n) (atFin : Fin m → FinitePlace F → Fin n),
        LocalBounds k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.logJacobian (u a)))
          (fun a i => z.val (u a i)) (MeetsAt P fun b => z.val (P.x b)) atInf atFin

def FieldFramesRat : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), PairBounded g P T → DualTo P T → card B ≤ g ^ 3 → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.logJacobian (u β) ≠ 0) → ∀ z : Point P.K ℚ, QuotientsDefined (G g) P z →
    (Exceptional (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      frameSum (fun β => z.val (P.logJacobian (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + E g

def QuotFramesRatOf : Prop := ∀ E, FramesRatWith E → QuotFramesRat fun g => E ((g + 1) ^ 3) + 1
def GradientBoundOf : Prop := ∀ E G, Monotone G → PlacesBoundWith G → QuotFramesRat E →
  GradientBound fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def FormsHeightPowerOf : Prop := Chevalley.Nullstellensatz → FormsHeight fun g => 2 ^ (10 * (g + 2) ^ 3)
def HypersurfaceRatOf : Prop := PolyDominatingIterateLaws → Leaf PlacesBoundWith → QuotFramesRatOf → GradientBoundOf →
  (FormsHeight fun g => 2 ^ (10 * (g + 2) ^ 3)) → FramesRatTower → HypersurfaceRatTower
def PairPointOf : Prop := ∀ a G G', Step a G G' → PairCalculus G → EtaleParameters a G → PairPoint a G'
def BoundsOfCoverQuotOf : Prop := ∀ a G G', Step a G G' → PairCalculus G → BoundsOfCoverQuot G'
def FieldFramesRatOf : Prop := ∀ E a G G', Step a G G' → PairCalculus G → QuotFramesRat E →
  FieldFramesRat (fun g => E (2 * (g + 1) ^ 4)) G'
def VojtaDualRatOf : Prop := PolyDominatingIterateLaws → SumOverPlaces → CountOverPlaces → Leaf PairCalculus → Leaf KernelMinor →
  EtaleParametersOf → PairPointOf → BoundsOfCoverQuotOf → FieldFramesRatOf → QuotFramesRatOf → FramesRatTower →
  VojtaRatWith (fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) DualTo
def VojtaRatOf : Prop := DualExists → Bertini.DerivationExt → ∀ E q, VojtaRatWith E DualTo → VojtaRatWith E q

end AbcNumberFields.V.Four
