import AbcConjecture.NumberFields.AllDegrees.SingleScale.Scale

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)
open AbcNumberFields.G (Blk BlockVariableName)

structure MildLaws {A : Host} {n : ℕ} (K : Ctx A n) : Prop where
  low : ∀ c y, K.Mild c y → c ≤ K.Q ^ 200 → K.S.Low y
  mid : ∀ c y, K.Mild c y → c ≤ K.Q ^ 10 → K.Mid y
  mid_low : ∀ y, K.Mid y → K.S.Low y
  mono : ∀ c c' y, K.Mild c y → c ≤ c' → K.Mild c' y
  mv : ∀ (g : GG) y, A.Fin' y → A.D (g • y) = A.D y ∧ nrm (g • y).ctr = nrm y.ctr ∧ (∀ c, K.Mild c y → K.Mild c (g • y)) ∧
    (K.IsSmallCurveLabel y → K.IsSmallCurveLabel (g • y)) ∧ (K.Mid y → K.Mid (g • y))
  box : ∀ c c' y y', K.Mild c y → K.Mild c' y' → c + c' ≤ K.Q ^ 60 → K.Mild (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.Mild c y → K.Mild (N * c) ((N : ℝ≥0) • y)
  slim : ∀ y, K.IsSmallCurveLabel y → K.Mild 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.Mild c y → A.Word (y.step l) ∧ -A.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.Word T → -A.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.Mild 1 x →
    K.Mid ((N : ℝ≥0) • Fil.ind T) ∧ K.Mid (x ⊞₂ (N : ℝ≥0) • Fil.ind T)
  zero : K.Mild 0 0
def MildFiltrationsClosed : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → MildLaws K

structure StandardRepresentativeLaws {A : Host} {n : ℕ} (K : Ctx A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) : Prop where
  mono : ∀ a y e e' i i' c c', K.IsStandardRepresentative Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.IsStandardRepresentative Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → IVar) φ (w' : σ → 𝒜' → A.O) (g : GG) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → Off (mvF g Z) (app φ Z') (i' * K.π) → Pulls φ w w' → K.IsStandardRepresentative Z w a y e (i + i') c →
    K.IsStandardRepresentative Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.O) (g : GG) a y e i c, (∀ α, Loc (Z α)) → Off (mvF g Z) (app φ Z) K.π →
    (∀ v, ψ (φ v) = v) → Pulls ψ w w' → K.IsStandardRepresentative Z w a y e (i + 1) c → K.IsStandardRepresentative Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.IsStandardRepresentative Z w a y e i c → K.IsStandardRepresentative Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.IsStandardRepresentative Z w (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.IsStandardRepresentative Z w a y e i c → K.IsStandardRepresentative Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  slim : ∀ a y e i, K.IsSmallCurveLabel y → K.IsStandardRepresentative Z w a y e i 1 → K.IsStandardRepresentative Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, FrameAt P w) → K.IsStandardRepresentative Z w 0 0 0 i 0
  shear : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.O) (a : σ × Fin n → ℝ≥0) y e i m, Sep top bot →
    (∀ β, c β = 0 ∨ ∀ l, lev (fun j => a (top β, j)) l ≤ lev (fun j => a (bot β, j)) l) →
    (K.IsStandardRepresentative Z (shearO top bot c w) a y e i m ↔ K.IsStandardRepresentative Z w a y e i m)
  shaped : ∀ a y e i c, K.IsStandardRepresentative Z w a y e i c → K.S.Shaped Z y e (i * K.π) (c * K.μ)
def StandardRepresentativeLawsHold : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O), StandardRepresentativeLaws K Z w
structure RowLaws {A : Host} {n : ℕ} (K : Ctx A n) (σ : Type) [Fintype σ] [DecidableEq σ] [Kind σ] : Prop where
  frame : ∀ P, FrameAt P (K.rows σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Kind τ] (f : τ → σ), Function.Injective f →
    (∀ β, Kind.int (f β) = Kind.int β) → Pulls (fun v => v ∘ Prod.map f id) (K.rows τ) (K.rows σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → Kind.int α = Kind.int γ →
    Pulls (each (addTo α γ u)) (K.rows σ) (shearO (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.O)) (K.rows σ))
  shear : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), Sep top bot →
    (∀ v, shV top bot (-c) (shV top bot c v) = v) ∧ Onto (shV top bot c) ∧
    ((∀ β, Kind.int (top β) = false ∧ Kind.int (bot β) = true) → ∀ e : B → A.O,
      Pulls (shV top bot c) (shearO top bot e (K.rows σ)) (shearO top bot (fun β => e β + K.val (c β)) (K.rows σ)))
def RowFacts : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [Kind σ], RowLaws K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), frW K dep 0 = K.rows (BlockVariableName dep) ∧
    frV K dep 0 = id ∧ (∀ v, frV K dep (-z) (frV K dep z v) = v) ∧ Pulls (frV K dep z) (frW K dep z') (frW K dep (z' + z)) ∧
    (∀ P, FrameAt P (frW K dep z)) ∧ frW K dep z =
      shearO (fun β : Blk dep => ((β, false) : BlockVariableName dep)) (fun β => (β, true)) (fun β => K.val (z (G.Blk.l β))) (K.rows (BlockVariableName dep))
def StdRepExtendsToFamily : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [Kind σ] {τ : Type} [Fintype τ] [DecidableEq τ] [Kind τ] (f : τ → σ)
  (Z : σ × K.C → IVar) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, Kind.int (f β) = Kind.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.IsStandardRepresentative (Z ∘ Prod.map f id) (K.rows τ) b y e i c → K.IsStandardRepresentative Z (K.rows σ) a y e i c
def StdRepFrameBlocks : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : BlockVariableName dep × K.C → IVar)
  (z z' : ι → K.C → ℤ) (s t : Blk dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.Blk.l β) = z' (G.Blk.l β)) →
  K.IsStandardRepresentative F (frW K dep z) (ξ • G.wt dep s t) y e i m → K.IsStandardRepresentative F (frW K dep z') (ξ • G.wt dep s t) y e i m
def BoxMoves : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → IVar) (z : 𝒜 → ℝ) (i : ℕ), IsConfiguration₂ Z z 0 →
    (∀ α, K.zX ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.Fam Z (i * K.π) ∧ K.S.Fam Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → IVar) (z : σ → ℝ), IsConfiguration₂ Z (K.fl z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.zX ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.Fam Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → |(u : ℝ)| * Real.exp (z γ + K.zX) ≤ Real.exp (z α) →
      ∃ g : GG, Off (mvF g Z) (app (each (addTo α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), Sep top bot →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + 2 * K.x * K.r + K.zX) ≤ Real.exp (z (top β))) →
      ∃ g : GG, Off (mvF g Z) (app (shV top bot c) Z) (K.π / 4)
def StandardRepresentativeGramForm : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → IVar)
  (w : σ → 𝒜 → A.O) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.Fam Z ((10 : ℕ) * K.π) →
  K.IsStandardRepresentative Z w a y e i c → K.IsStandardRepresentative Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - gd K.S a b| ≤ e + e' + 1 ∧
  |ip y.ctr y'.ctr - Gam K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * gd K.S b 0 + e' * (gd K.S a 0 + 2 * e) + 1 ∧
  |nrm y.ctr - gd K.S a 0| ≤ e ∧ |y.mean| ≤ e ∧ gd K.S a a = 0
def MoveComposition : Prop := ∀ {X : Type} [MetricSpace X] [MulAction GG X] [IsIsometricSMul GG X] {σ : Type} [Fintype σ] (Z : σ → IVar)
  (pt : X), (∀ α, Loc (Z α)) → IsCarriedByMoveAtScale Z pt id 0 0 ∧ (∀ φ p δ p' δ', IsCarriedByMoveAtScale Z pt φ p δ → p ≤ p' → δ ≤ δ' → IsCarriedByMoveAtScale Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', IsCarriedByMoveAtScale Z pt φ p δ → IsCarriedByMoveAtScale Z pt φ' p' δ' → IsCarriedByMoveAtScale Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : X), IsCarriedByMoveAtScale Z pt φ p δ → IsCarriedByMoveAtScale Z pt' φ p (δ + 2 * dist pt pt')
def HasCanonicalRepresentatives : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [Kind σ] (Z : σ × K.C → IVar) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  IsConfiguration₂ Z (K.fl z) 0 → (∀ α, K.Size (Kind.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.IsSmallCurveLabel y ∧ K.IsStandardRepresentative Z (K.rows σ) a y (K.er 60) 100 1 ∧ A.D y ≤ K.hgt z a + K.er 60 * K.lam * K.J
def CurveOfTranslatesRep : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → IVar)
  (w w' : σ → 𝒜 → A.O) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → GG)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → Interlace (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.IsSmallCurveLabel y → K.IsStandardRepresentative Z w a y (K.er 60) 100 1 → (∀ P, FrameAt P w') →
  (∀ v, Off (mvF (g v) Z) (app (φ v) Z) K.π ∧
    Pulls (φ v) w (shearO (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.O)) w')) →
  ∃ C : A.Curve K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.O, lh s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.IsStandardRepresentative Z (shearO (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.fib s)
      (K.k * (2 * K.er 60)) 99 2
def StepMove : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [Kind σ] (Z : σ × K.C → IVar) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), IsConfiguration₂ Z (K.fl z) 0 → (∀ δ, K.zX ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  Kind.int α = Kind.int γ → z γ + 2 * K.zX ≤ z α → K.IsSmallCurveLabel y → K.IsStandardRepresentative Z (K.rows σ) a y (K.er 60) 100 1 →
  Interlace (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.Most K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.zX ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    IsCarriedByMoveAtScale (X := A.X P.1) Z ((A.pl P.1).nu ((m : ℝ≥0) • y)) (each (addTo α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.er 59)
def StdRepIndependentCopy : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → IVar) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), IsConfiguration₂ Z z 0 → K.IsStandardRepresentative Z w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : GG) (Z' : 𝒜 → IVar), IsConfiguration₂ (Sum.elim Z Z') (Sum.elim z z) 0 ∧
    K.IsStandardRepresentative (Sum.elim Z Z') (blockRows w w) (blockWeights a a) (y ⊞₂ h • y) (2 * e + 1) i (2 * c + 1) ∧
    gd K.S (blockWeights a a) 0 = √2 * gd K.S a 0
def Copies : Prop := ∀ {A : Host} {n : ℕ} (K : Ctx A n), K.Nums → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → IVar) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0) (y : A.M.F), IsConfiguration₂ Z z 0 → (∀ α, K.zX ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 15 * 2 ^ K.r →
  K.IsStandardRepresentative Z w a y (K.er 60) 100 1 → ∃ (U : ℕ → A.M.F) (h : ℕ → GG), U 0 = y ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧
    ∀ l ≤ K.j₀, K.Mild (K.Q ^ 43) (U l) ∧ nrm (U l).ctr ≤ √2 ^ l * gd K.S a 0 + 2 ^ l * (2 * K.er 60)

def UpperBound : Prop := ∀ {A : Host} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), TwistLaws A C → 1 ≤ R → k ≤ R → A.Fin' x → HarderNarasimhan.IsIntegerLabel x R → A.Word T → (A.pl q).vol Λ = 0 →
  (A.pl q).vol p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (nrm x.ctr + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * ip x.ctr x.ctr - δ * J * nrm x.ctr ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -A.TwistedHeight q Λ (x ⊞₂ (k : ℝ≥0) • Fil.ind T) ≤ X → A.TwistedHeight q Λ x ≤ Y →
  k * A.Phi q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * ip (Fil.ind T).ctr x.ctr + (k : ℝ) ^ 2 / 2 + δ * (2 * nrm x.ctr + k))
def IndexBound : Prop := ∀ {A : Host} (C J c eU eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : GG)
  (x x' : A.M.F) (S K : A.M.Sub Unit), TwistLaws A C → A.Word S → A.Word K → (A.pl q).vol p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.Phi q p T ≤ J * ip (Fil.ind T).ctr x.ctr + eU) →
  (∀ T, A.Phi q Λ T + J * ip (Fil.ind T).ctr x.ctr - eL ≤ A.Phi q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.iotaOff q S K ≤ J * c * ValLat.rel S K - A.Phi q (g • Λ) S - A.Phi q Λ K + 4 + 2 * eU + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end AbcNumberFields.DegreeFree.Layer
