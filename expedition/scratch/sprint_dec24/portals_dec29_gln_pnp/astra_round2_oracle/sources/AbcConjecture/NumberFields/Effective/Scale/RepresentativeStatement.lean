import AbcConjecture.NumberFields.Effective.Scale.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

def PreBounds : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), Pre S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def NumsOfPre : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), Pre S b C J t Q → (mkCtx S b J t Q).Nums
def HasKOfPre : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), Pre S b C J t Q → (mkCtx S b J t Q).HasCanonicalRepresentatives₂
def HasStepOfPre : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), Pre S b C J t Q → (mkCtx S b J t Q).HasStep
def HasConOfPre : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), Pre S b C J t Q → (mkCtx S b J t Q).HasCon

structure MildLaws {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n) : Prop where
  low : ∀ c y, K.Mild c y → c ≤ K.Q ^ 60 → K.S.Low y
  mid : ∀ c y, K.Mild c y → c ≤ K.Q ^ 10 → K.Mid y
  mid_low : ∀ y, K.Mid y → K.S.Low y
  mono : ∀ c c' y, K.Mild c y → c ≤ c' → K.Mild c' y
  mv : ∀ (g : GG) y, A.Fin' y → d.D (g • y) = d.D y ∧ nrm (g • y).ctr = nrm y.ctr ∧ (∀ c, K.Mild c y → K.Mild c (g • y)) ∧
    (K.HasSmallRangeAndHeight y → K.HasSmallRangeAndHeight (g • y)) ∧ (K.Mid y → K.Mid (g • y))
  box : ∀ c c' y y', K.Mild c y → K.Mild c' y' → c + c' ≤ K.Q ^ 60 → K.Mild (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.Mild c y → K.Mild (N * c) ((N : ℝ≥0) • y)
  slim : ∀ y, A.Fin' y → K.HasSmallRangeAndHeight y → K.Mild 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.Mild c y → A.Word (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.Word T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.Mild 1 x →
    K.Mid ((N : ℝ≥0) • Fil.ind T) ∧ K.Mid (x ⊞₂ (N : ℝ≥0) • Fil.ind T)
  zero : K.Mild 0 0
def MildFiltrationsClosed : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n), K.Nums → MildLaws K

structure EffectiveStandardRepLaws {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → IVar) a y e e' i i' c c', K.IsEffectiveStandardRep Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.IsEffectiveStandardRep Z a y e' i' c'
  mv : ∀ (Z : σ → IVar) a y e i c (g : GG), (∀ α, Loc (Z α)) → K.IsEffectiveStandardRep Z a y e i c → K.IsEffectiveStandardRep (mvF g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → IVar) a y e i c, Off Z Z' K.π → K.IsEffectiveStandardRep Z a y e (i + 1) c → K.IsEffectiveStandardRep Z' a y e i c
  box : ∀ (Z : σ → IVar) a b y y' e e' i c c', K.IsEffectiveStandardRep Z a y e i c → K.IsEffectiveStandardRep Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.IsEffectiveStandardRep Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → IVar) a y e i c (N : ℕ), K.IsEffectiveStandardRep Z a y e i c → K.IsEffectiveStandardRep Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  slim : ∀ (Z : σ → IVar) a y e i, K.HasSmallRangeAndHeight y → K.IsEffectiveStandardRep Z a y e i 1 → K.IsEffectiveStandardRep Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → IVar) i, K.IsEffectiveStandardRep Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.IsEffectiveStandardRep (Z ∘ f) b y e i c → K.IsEffectiveStandardRep Z a y e i c
  shaped : ∀ (Z : σ → IVar) a y e i c, K.IsEffectiveStandardRep Z a y e i c → Spread.Shaped K.S Z y e (i * K.π) (c * K.μ)
def EffectiveStandardRepLawsHold : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n), K.Nums → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], EffectiveStandardRepLaws K σ

def FamOfMove : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n), K.Nums → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → IVar) (z : σ → ℝ) (g : GG),
  IsConfiguration₂ Z z 0 → (∀ α, K.zX ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  Fam K.S Z K.π 0 ∧ Fam K.S Z (10 * K.π) 0 ∧ (Off (mvF g Z) Z' K.π → Fam K.S Z' (10 * K.π) 0)
def EffectiveStandardRepGramForm : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n), K.Nums → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), Fam K.S Z (10 * K.π) 0 → K.IsEffectiveStandardRep Z a y e i c → K.IsEffectiveStandardRep Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - gd K.S a b| ≤ e + e' + 1 ∧
  |ip y.ctr y'.ctr - Gam K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * gd K.S b 0 + e' * (gd K.S a 0 + 2 * e) + 1 ∧
  |nrm y.ctr - gd K.S a 0| ≤ e ∧ |y.mean| ≤ e ∧ gd K.S a a = 0

def ShearMove : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n), K.Nums → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → IVar) (z : σ → ℝ), Sep top bot → Fintype.card B ≤ K.Q → IsConfiguration₂ Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.zX) ≤ Real.exp (z (top β))) →
  ∃ g : GG, Off (mvF g Z) (app (shA top bot c) Z) (K.π / 4)
def RepresentativeShearInvariant : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), Sep top bot →
  (∀ β, c β = 0 ∨ ∀ l, lev (fun j => a (top β, j)) l ≤ lev (fun j => a (bot β, j)) l) →
  (K.IsEffectiveStandardRep (app (shA top bot c) Z) a y e i m ↔ K.IsEffectiveStandardRep Z a y e i m)
def StdRepFrameBlocks : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : BlockVariableName dep → IVar)
  (z : ι → ℤ) (s t : Blk dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.Blk.l β) = 0) →
  (K.IsEffectiveStandardRep (G.fr dep z F) (ξ • G.wt dep s t) y e i m ↔ K.IsEffectiveStandardRep F (ξ • G.wt dep s t) y e i m)
def EffectiveMovesCompose : Prop := ∀ {A : Arith} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → IVar) (pt : A.X q), (∀ α, Loc (Z α)) →
  IsCarriedByNearlyFixingElement Z pt id 0 0 ∧ (∀ φ p δ p' δ', IsCarriedByNearlyFixingElement Z pt φ p δ → p ≤ p' → δ ≤ δ' → IsCarriedByNearlyFixingElement Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', IsCarriedByNearlyFixingElement Z pt φ p δ → IsCarriedByNearlyFixingElement Z pt φ' p' δ' → IsCarriedByNearlyFixingElement Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : A.X q), IsCarriedByNearlyFixingElement Z pt φ p δ → IsCarriedByNearlyFixingElement Z pt' φ p (δ + 2 * dist pt pt')
def StepMove : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.CurveIn Z z α γ a y → K.S.Most K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.zX ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → IsCarriedByNearlyFixingElement (A := A) (q := q) Z ((A.pl q).nu ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.er 59)

def UpperBound : Prop := ∀ {A : Arith} (d : Degree A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.BoxLaw C → 1 ≤ R → k ≤ R → A.Fin' x → HarderNarasimhan.IsIntegerLabel x R → A.Word T → (A.pl q).vol Λ = 0 →
  (A.pl q).vol p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (nrm x.ctr + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * ip x.ctr x.ctr - δ * J * nrm x.ctr ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -TwistedHeight₂ d q Λ (x ⊞₂ (k : ℝ≥0) • Fil.ind T) ≤ X → TwistedHeight₂ d q Λ x ≤ Y →
  k * Phi d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * ip (Fil.ind T).ctr x.ctr + (k : ℝ) ^ 2 / 2 + δ * (2 * nrm x.ctr + k))
def IndexBound : Prop := ∀ {A : Arith} (d : Degree A) (J c eU eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : GG)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.Word S → A.Word K → (A.pl q).vol p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → Phi d q p T ≤ J * ip (Fil.ind T).ctr x.ctr + eU) →
  (∀ T, Phi d q Λ T + J * ip (Fil.ind T).ctr x.ctr - eL ≤ Phi d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  iotaOff A q S K ≤ J * c * ValLat.rel S K - Phi d q (g • Λ) S - Phi d q Λ K + 4 + 2 * eU + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end AbcNumberFields.E.Scale
