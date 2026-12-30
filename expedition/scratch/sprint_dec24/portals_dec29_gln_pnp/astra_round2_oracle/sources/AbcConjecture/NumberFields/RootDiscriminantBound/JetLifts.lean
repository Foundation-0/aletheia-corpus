import AbcConjecture.NumberFields.AllDegrees.SingleScale.JetLiftStatement
import AbcConjecture.NumberFields.RootDiscriminantBound.FibreLaws
import AbcConjecture.NumberFields.RootDiscriminantBound.DerivativeRemoval

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality Bounded
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

def Bounded.orders {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 := if (q.2 : ℕ) + 1 = o q.1 then 1 else 0

namespace LiftScale
variable {A : Host} {n : ℕ} (L : LiftScale A n)
structure Units : Prop where
  U_ge : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.Rm ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.Dm ∧ L.S.tr ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  margin : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3) ≤ L.J
  lost : (L.U : ℝ) ^ 15 * L.S.lost ≤ L.μ₁ ∧ 40 * L.S.Rm * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  prob : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.lP - L.x) ≤ L.π ∧ 0 ≤ L.S.lP ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.fano p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ fieldLoss A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  sharp : SharpLaws A L.S.c₀ ∧ degreeLoss A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.Dm ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧ A.dim * L.μ₁ < 𝒬.card
def loss : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
def Sharp (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.O) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (orders o) (L.S.κ * D + c * L.loss) c
structure Room (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  big : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  cnt : c + 10 ≤ L.U
def Carries {B : Type} [Fintype B] (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (top bot : B → σ) (Y : ℝ) (g : ℤ → GG) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, Off (mvF (g N) Z) (app φ Z) L.π ∧ Pulls φ w (shearO top bot (fun _ => N) w)
def Moves {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.O) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, IsConfiguration₂ Z z 0 → ∃ g, L.Carries Z w top bot Y g
def IntLift (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n, L.Sharp (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end LiftScale

namespace Bounded
def Planes {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
def planeCount {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ := (Finset.univ.filter fun β => o (top β) ≠ 0).card
def scaleRows {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R := fun α l => u α * w α l
def graded {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
structure Spanning (F : Type) [Field F] [NumberField F] where
  r : ℕ
  card : 2 ^ r ≤ 4 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  one : mon ∅ = 1
  le : ∀ I, lh (mon I) ≤ fieldLoss F
  express : ∀ x : 𝓞 F, ∃ c : Finset (Fin r) → ℤ, x = ∑ I, (c I : 𝓞 F) * mon I ∧ (x = 0 → c = 0) ∧
    ∀ I, |(c I : ℝ)| ≤ Real.exp (fieldLoss F + lh x)
def ExistsSpanning : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (Spanning F)

def Finish : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → IVar) (Z' : 𝒜' → IVar) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.O) (w' : σ → 𝒜' → A.O)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : GG) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.Fin' y → A.D y ≤ k * D →
  L.S.IsRep Z w (k • a) y (k * e) (90 * L.π) m → L.S.Fam Z L.π → (∀ α, Loc (Z α)) → Off (mvF g (app φ Z)) Z' L.π →
  Pulls φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.Obj L.ρ D y' ∧ L.S.IsRep Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def LiftBasic : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.O),
  ((∀ P, FrameAt P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.O), Function.Injective f →
      z' ∘ f = z → (∀ α v, form w' α v = form w α (v ∘ f)) → L.Lift z' w' a D c
def LiftSum : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.O) (w' : σ' → 𝒜' → A.O) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.Ok (Sum.elim z z') (blockWeights a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (blockRows w w') (blockWeights a a') (D + D') (c + c' + 1)
def LiftSharp : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.O) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.Ok (Sum.elim z z') (planeWeight j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (planeWeight j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (planeWeight j)
    (D + L.κ₁ * Real.log u) (c + 1)
def LiftRemove : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.O) (w' : σ' → 𝒜 → A.O) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.Ok z a D c → Fintype.card σ' ≤ L.U → (∀ α β, form w α (k β) = 0) →
  (Matrix.of fun β β' => form w' β (k β')).det ≠ 0 → logNorm (Matrix.of fun β β' => form w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def LiftPush : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.O)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.Ok (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

structure PlaneLaws {A : Host} {n : ℕ} (S : Window A n) (P : A.FieldPair) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.O) (E : Hat A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.O → (A.res P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → ip (z s) (z 0) = gd S (orders o) 0 ^ 2 - planeCount top o * S.κ
  curve : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.res P).M.F) (s : A.O) (t : Witt P.1), IsUnit (Q : Witt P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : Witt P.1))) →
    ∑ v, gd S (orders o) 0 * (gd S (orders o) 0 - dist (u v) (z (N v * Q))) - planeCount top o * S.κ ≤
      ip (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.O) (t : Witt P.1), IsUnit (Q : Witt P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : Witt P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => c v • z (N v * Q)) (residuePoint t))
      ((∑ v, c v) • z s) ≤ √(2 * (planeCount top o * S.κ))
def PlaneExactPoints : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) (P : A.FieldPair) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.O) (E : Hat A n P 𝒜) (top bot : B → σ) (o : σ → ℕ), P ∈ S.W →
  FrameAt P w → Unif (fun ω α => E α ω) → Planes top bot o → (∀ α, o α ≤ n) →
  PlaneLaws S P w E top bot o fun t => S.pt (shearO top bot (fun _ => t) w) (orders o) P E
def OrderFacts : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) {σ : Type} [Fintype σ] [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → gd S (orders o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (orders (n := n) o q : ℝ) ≤ (∑ α, o α : ℕ) ∧
  (∀ α l, lev (fun j : Fin n => orders o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → Gam S (fun q => orders o q) (fun q => orders o' q) = (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), Planes top bot o →
    (∀ β, Interlace (fun j : Fin n => orders o (top β, j)) fun j => orders o (bot β, j)) ∧
    ∑ β, (mass n S.κ (fun j => orders o (top β, j)) - mass n S.κ fun j => orders o (bot β, j)) = planeCount top o * S.κ
def AdaptAt : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) (P : A.FieldPair) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.O) (E : Hat A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.O), P ∈ S.W → FrameAt P w →
  Unif (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  FrameAt P (g * Matrix.of w) ∧ S.pt (g * Matrix.of w) (orders o) P E = S.pt w (orders o) P E
def SwapAt : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) (P : A.FieldPair) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W → (∀ α, o α ≤ n) →
  (∀ u : σ → A.O, (∀ α, IsUnit (P.2 (u α))) →
    (S.RepAt P Z (scaleRows u w) (orders o) y e p ↔ S.RepAt P Z w (orders o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : Witt P.1) →
    S.RepAt P Z (shearO (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (orders o) y e p →
    S.RepAt P Z (shearO (fun _ : Unit => γ) (fun _ => α) (fun _ => v) (scaleRows (Function.update 1 γ M) w))
      (orders (o ∘ Equiv.swap α γ)) y e p

def MovesOf : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.O) (w' : σ' → 𝒜' → A.O)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, form w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.Moves (Sum.elim z z') (blockRows w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
def FullCurve : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F) (g : Fin (L.U ^ 13) → GG) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → Planes top bot o → A.Obj L.ρ L.top y → L.S.Most m (fun P => FrameAt P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.RepAt P Z (shearO top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w) (orders o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.Curve (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.O, lh s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) → A.Obj (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.fib s) ∧
      L.S.IsRep Z (shearO top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • orders o) (C.fib s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
def AuxPrime : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → IVar) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.O) (o : σ → ℕ) (top bot : B → σ) (y y' : A.M.F) (g : ℤ → GG)
  (t : ι → ℤ) (s : A.O) (Y : ℝ) (c : ℕ), IsConfiguration₂ Z z 0 → L.Room z o 0 0 → c ≤ L.U → Planes top bot o →
  A.Obj L.ρ L.top y →
  L.S.IsRep Z w (orders o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.Carries Z w top bot Y g → Y ≤ 2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| * (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.Obj L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → nrm y'.ctr ≤ L.U * L.S.lam → s ≠ 0 → lh s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.O) ∧ ∀ m : ℕ, 0 < m →
    (A.pl q).b y' ((A.pl q).nu ((m : ℝ≥0) • y)) ≤ m * (ip y.ctr y'.ctr + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.pl q).nu ((m : ℝ≥0) • y)) ((A.pl q).nu ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε))
def Untwist : Prop := ∀ {A : Host} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F) (u : ι → A.M.F) (g : ι → GG)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.TwistedHeight q ((A.pl q).nu ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.TwistedHeight q ((A.pl q).nu ((m : ℝ≥0) • y)) (u i) + G → nrm y.ctr = r → (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.pl q).nu ((m : ℝ≥0) • y)) ((A.pl q).nu ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ → (A.pl q).b y' ((A.pl q).nu ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
def LiftSpread : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.O) (o : σ → ℕ) (top bot : B → σ) (s : A.O) (Y D : ℝ) (c : ℕ), L.Room z o D c → Planes top bot o →
  L.Moves z w top bot Y → lh s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) → L.Sharp z w o D c →
  L.Sharp z (shearO top bot (fun _ => s) w) o D (c + 1)
def LiftGain : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.O) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.Room z o D (c - 5) → o γ + 1 = o α →
  L.Moves z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J → L.Sharp z w o D c →
  L.Sharp z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)

def SharpBasic : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.O) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, FrameAt P w) → L.Sharp z w 0 0 0) ∧ (L.Sharp z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.Sharp z w o D' c') ∧ L.Sharp z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.O, (∀ α, o α ≤ n) → g.det ≠ 0 → logNorm g.det ≤ L.J → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.Sharp z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f → (∀ α, α ∉ Set.range f → o α = 0) →
      L.Sharp z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.O), Function.Injective f →
      (∀ α v, form w α v = form w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.Sharp (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ) (w' : σ' → 𝒜' → A.O) o' D' c',
      L.Ok (Sum.elim z z') (orders (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.loss) (c + c') →
      L.Sharp z' w' o' D' c' → L.Sharp (Sum.elim z z') (blockRows w w') (Sum.elim o o') (D + D') (c + c' + 2))
def LiftLower : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → L.Base (3 * L.x) → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.O) (o : σ → ℕ) (α : σ) (δ : A.O) (Y D : ℝ) (c : ℕ), L.Room z o D c → Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → lh δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, form w β F = if α = β then N * δ else 0) →
  L.Sharp z w o D c → L.Sharp z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
def IntDouble : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1) (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (LiftScale.mult z)) (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftScale.mult z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def IntAll : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ (p : ℕ) (z : ℝ), 2 ≤ L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ LiftScale.leaves L.x p z, L.Base z') → L.IntLift z (6 * n * (p + 1) ^ n)

structure Fits {A : Host} {n : ℕ} (L : LiftScale A n) {H T : ℝ} (G : RemovalData A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 4 * (n ^ 5 * differentSize A.F + fieldLoss A.F + 2 * T) ≤ L.J ∧ 0 ≤ differentSize A.F
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.IntLift (L.J - (G.ℓ + 4 * L.x) * i) c₀
def LiftBuild : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {H T : ℝ} (G : RemovalData A.F n (L.U ^ 13) H T) (c₀ : ℕ), Fits L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.Sharp (fun I : {I // I ⊆ S} => graded (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => jetRow G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * graded (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
def LiftStrip : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {H T : ℝ} (G : RemovalData A.F n (L.U ^ 13) H T) (c₀ : ℕ), Fits L G c₀ → ∀ j ≤ n,
  L.Sharp (graded L.J (G.ℓ + 4 * L.x)) (fun _ : Unit => jetRow G.s ∅) (fun _ => j)
    (j * L.J + (n ^ 5 * differentSize A.F + T)) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
def LiftDescend : Prop := ∀ {A : Host} {n : ℕ} (L : LiftScale A n), L.Units → ∀ {H T : ℝ} (G : RemovalData A.F n (L.U ^ 13) H T) (c₀ : ℕ), Fits L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.O) (z : ℝ), (∃ b, ω b = 1) → (∀ b, lh (ω b) ≤ fieldLoss A.F) →
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → L.x ≤ z → 4 * z ≤ L.J → ∀ j ≤ n, L.Sharp (fun _ : C => z) (fun _ : Unit => ω)
    (fun _ => j) (j * (z + (n ^ 5 * differentSize A.F + fieldLoss A.F + 2 * T))) (j * (30 * n * (c₀ + 1) * (G.r + 1) ^ n))

end Bounded
end AbcNumberFields.DegreeFree.Layer
