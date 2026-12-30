module
public import AbcConjecture.NumberFields.Vojta.Effective.GenericPoint.Statement
public import AbcConjecture.NumberFields.Vojta.GaussMap.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V.EffectiveHeightInequalities.Field AbcNumberFields.V.Gauss AbcNumberFields.V.Charts
open Fintype (card)
variable (G : ℕ → ℕ)

def QuotFramesWith : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded g (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentJac u v' (a w) ≠ 0) → (∀ w, tangentJac u v' (b w) ≠ 0) →
        frameSum (tangentJac u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PlacesBoundWith : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsLead lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.Hyp x v →
    S.NormalAt lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameJac lead x v (a w) ≠ 0) ∧ (∀ w, S.frameJac lead x v (b w) ≠ 0) ∧
      logHeight (S.plucker v) ≤ frameSum (S.frameJac lead x v) (S.frameU lead x) a b +
        ∑ s, GaussHyp.blockHeight S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def Homogenise : Prop := ∀ (S : System) (lead : S.B → S.σ) (g : ℕ), S.IsLead lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.NormalAt lead x →
    (Exceptional g fun t : S.Free lead => x (.inl t)) → S.Exceptional (G g) x

def NormalBoundWith : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.IsLead lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, GaussHyp.Small S.β n (S.ρ i)) → S.NormalBound lead (1 / (n + 1)) (G n) fun d => G (n + d)

def NormalKeeps : Prop := ∀ (S : System) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.IsLead lead → S.NormalBound lead ε e C) → S.Bound ε e C

def NoCommonZero : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ Bounded (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def FormsHeight : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def DualTo (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.der j (P.x (T i)) = if i = j then 1 else 0

def FieldFramesWith : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), PairBounded g P T → DualTo P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.logJacobian (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, IsSmallSetOfBoundedSize (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : Point P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        frameSum (fun β => z.val (P.logJacobian (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def BoundsOfCoverWith : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : Charts.Cover P m k f), f ≠ 0 → PairBounded g P T → DualTo P T → CoverBounded g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ IsSmallSetOfBoundedSize (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.logJacobian (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : Point P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.logJacobian (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (atInf : Fin m → InfinitePlace F → Fin n) (atFin : Fin m → FinitePlace F → Fin n),
        LocalBounds k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.logJacobian (u a)))
          (fun a i => z.val (u a i)) (MeetsAt P fun b => z.val (P.x b)) atInf atFin

def VojtaDualWith : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : Charts.Cover P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), DualTo P T → PairBounded g P T → CoverBounded g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def FramesWithOf : Prop := Slow.FrameSumLe → ∀ G G', Lift G G' → QuotHeight G → TangentQuot G → NoViolator G →
  FramesWith G' (atSum G')
def QuotFramesWithOf : Prop := ∀ G G', Lift G G' → QuotHeight G → FramesWith G (atSum G) → QuotFramesWith G'
def PlacesBoundWithOf : Prop := ∀ G G', Lift G G' → PlacesBoundWith G'
def HomogeniseOf : Prop := ∀ G G', Lift G G' → Homogenise G'
def NormalBoundWithOf : Prop := BlocksWithoutFree → ∀ G G', Lift G G' → QuotFramesWith G → PlacesBoundWith G →
  Homogenise G → NormalBoundWith G'
def GaussWithOf : Prop := NormalKeeps → ∀ G G', Lift G G' → NormalBoundWith G → GaussHyp.GaussWith G' (atSum G')
def TermsWithOf : Prop := ∀ G G', Lift G G' → QuotFramesWith G → TermsWith G' (atSum G')
def IntTermsWithOf : Prop := ∀ G G', Lift G G' → TermsWith G (atSum G) → IntTermsWith G' G'
def NoCommonZeroOf : Prop := ∀ G G', Lift G G' → Size.Laws G → NoCommonZero G'
def FormsHeightOf : Prop := ∀ G G', Lift G G' → NoCommonZero G → FormsHeight G'
def HypersurfaceWithOf : Prop := ∀ G G', Lift G G' → FormsHeight G → GaussHyp.GaussWith G (atSum G) →
  HypersurfaceWith G' (atSum G')
def FieldFramesWithOf : Prop := ∀ G G', Lift G G' → Size.Laws G → RationalHeightWith G → FramesWith G (atSum G) →
  FieldFramesWith G'
def BoundsOfCoverWithOf : Prop := ∀ G G', Lift G G' → Size.Laws G → BoundsOfCoverWith G'
def VojtaDualWithOf : Prop := SumOverPlaces → CountOverPlaces → ∀ G G', Lift G G' → Size.Laws G → PointWith G →
  BoundsOfCoverWith G → FieldFramesWith G → VojtaDualWith G'
def VojtaWithOf : Prop := DualExists → Bertini.DerivationExt → ∀ G, VojtaDualWith G → VojtaWith G (atSum G)

end AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
