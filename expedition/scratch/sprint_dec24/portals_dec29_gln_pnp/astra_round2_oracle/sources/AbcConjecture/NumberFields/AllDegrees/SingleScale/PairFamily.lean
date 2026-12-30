import AbcConjecture.NumberFields.AllDegrees.SingleScale.Laws

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)

structure Window (A : Host) (n : ℕ) where
  c₀ : ℝ
  laws : Laws A c₀
  W : Finset A.FieldPair
  pmin : ℕ
  lP : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ lP
  lam : ℝ≥0
  κ : ℝ
  κ_nonneg : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, Comb (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, CombOver (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, Continued (ζ P.1) (ξ P.1) κ lam
  Rm : ℕ
  Dm : ℝ
  η : ℝ
  one_le : 1 ≤ Rm
  η_pos : 0 < η

def form {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R := ∑ l, w α l * (v l : R)
def Onto {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop := (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def Pulls {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ) (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := Onto φ ∧ ∀ α v, form w' α v = form w α (φ v)
def shearO {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R) (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev Hat (A : Host) (n : ℕ) (P : A.FieldPair) (𝒜 : Type) : Type := 𝒜 → NameSampleSpace → ZMod ((P.1 : ℕ) ^ n)
def FrameAt {A : Host} {𝒜 σ : Type} (P : A.FieldPair) (w : σ → 𝒜 → A.O) : Prop := IsFrame (Matrix.of fun α l => P.2 (w α l))

namespace Window
variable {A : Host} {n : ℕ} (S : Window A n)
def card : ℝ := S.W.card / A.dim
def Low (y : A.M.F) : Prop := A.Obj S.Rm S.Dm y
def mg : ℝ := 2 * S.c₀ * (S.Rm : ℝ) ^ 2
def lost : ℝ := 12 * (S.Dm + S.mg) / S.η
def tr : ℝ := √(8 * S.Rm * S.η)
def fano (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.lP))
def Most (m : ℝ) (q : A.FieldPair → Prop) : Prop := ∃ B : Finset A.FieldPair, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def pt (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0) (P : A.FieldPair) (E : Hat A n P 𝒜) : (A.res P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def Fam (Z : 𝒜 → IVar) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : Hat A n P 𝒜, HatAt ((P.1 : ℕ) ^ n) Z E p
def RepAt (P : A.FieldPair) (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) : Prop :=
  FrameAt P w ∧ ∀ E : Hat A n P 𝒜, HatAt ((P.1 : ℕ) ^ n) Z E p → dist (A.reduceFiltration₂ P y) (S.pt w a P E) ≤ e
def IsRep (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.Most m fun P => S.RepAt P Z w a y e p
def Sym (I : Finset Name) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.Most m fun P => ∃ (Γ : Type) (E : NameSampleSpace → Γ) (x : (A.res P).M.F), Indep E (JetTheory.CoordinateRestriction₂ I) ∧
    (∀ h : GG, variableMap₂ h E = E → h • x = x) ∧ (∀ g : GG, Indep (variableMap₂ g E) E → dist x (g • x) ≤ δ) ∧ dist (A.reduceFiltration₂ P y) x ≤ e
def Shaped (F : 𝒜 → IVar) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.Most m fun P => ∀ E : Hat A n P 𝒜, HatAt ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.res P).M.F, (∀ h : GG, (∀ α, variableMap₂ h (E α) = E α) → h • x = x) ∧ dist (A.reduceFiltration₂ P y) x ≤ e
def Free (I : Finset Name) (F : 𝒜 → IVar) (g : GG) (p m : ℝ) : Prop :=
  S.Most m fun P => ∃ E : Hat A n P 𝒜, HatAt ((P.1 : ℕ) ^ n) F E p ∧ Indep (fun ω α => variableMap₂ g (E α) ω) (JetTheory.CoordinateRestriction₂ I)
structure Slope (I : Finset Name) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → GG) (a₀ a₁ a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.Low y → S.Low z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : GG) (y : A.M.F), E.Spread.FixesNamesIn I g → S.Low y → Φ y - a' * nrm y.ctr ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.Low y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤ a₀ * nrm y.ctr + a₁ * ε
end Window

variable {A : Host} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def Gam (S : Window A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * gram σ n S.κ x y * b y
def gd (S : Window A n) (a b : σ × Fin n → ℝ≥0) : ℝ := √(Gam S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end AbcNumberFields.DegreeFree.Layer
