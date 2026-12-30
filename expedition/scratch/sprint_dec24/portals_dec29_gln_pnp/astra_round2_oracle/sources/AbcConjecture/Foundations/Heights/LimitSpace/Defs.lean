module

public import AbcConjecture.Foundations.Heights.Cones
public import AbcConjecture.Foundations.Heights.Variables.Defs

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

inductive LimitPlaceIndex
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def LimitPlaceIndex.u : LimitPlaceIndex → ℕ → ℕ | .fin u => u | .inf u => u
def LimitPlaceIndex.mult : LimitPlaceIndex → IntegerSeq | .fin u => cst u | .inf _ => 1
def LimitPlaceIndex.form : LimitPlaceIndex → IntVariableSeq → IntVariableSeq → IntVariableSeq
  | .fin u, X, Y => X + cst u • Y
  | .inf u, X, Y => cst u • X + Y
noncomputable def LimitPlaceIndex.depth (R : Regime) (𝔭 : LimitPlaceIndex) : ℝ := R.sz fun i => Real.log (𝔭.u i)
def LimitPlaceIndex.IsAdmissiblePlace (R : Regime) (𝔭 : LimitPlaceIndex) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.Exp (cst 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def LimitPlaceIndex.Disj (R : Regime) : LimitPlaceIndex → LimitPlaceIndex → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def gram (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
def mass (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def lev {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def Interlace {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, lev a' l ≤ lev a l ∧ lev a l ≤ lev a' l + 1 ∧ lev a (l + 1) ≤ lev a' l

structure LimData (R : Regime) where
  X : Type
  [cone : BoxCone X]
  [act : MulAction GroupSeq X]
  g_box : ∀ (g : GroupSeq) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  g_smul : ∀ (g : GroupSeq) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  inner_smul_invariant : ∀ (g : GroupSeq) (x y : X), ip (g • x) (g • y) = ip x y
  D : X → ℝ
  D_nonneg : ∀ x, 0 ≤ D x
  D_smul : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  D_g : ∀ (g : GroupSeq) x, D (g • x) = D x
  D_lowerSemicontinuous : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  clip_mem_bdd_two_mul : ∀ A x, clip A x ∈ bdd (2 * A)
  clip_D_le : ∀ A x, D (clip A x) ≤ D x
  clip_nrm_le : ∀ A x, nrm (clip A x) ≤ nrm x
  clip_tendsto : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  κ_pos : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → IntVariableSeq) → (σ × Fin R.n → ℝ≥0) → X
  K_flat : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntVariableSeq), (∀ α, ∃ z, R.HasSize (Z α) z) → R.IndepRes Z →
    ∃ c : FlatChart X (σ × Fin R.n) (gram σ R.n κ), c.comb = K Z
  K_sub : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → IntVariableSeq) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.HasSize (Z α) z) → R.IndepRes Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  K_g : ∀ {σ : Type} [Fintype σ] (Z : σ → IntVariableSeq) (g : GroupSeq) a, (∀ α, ∃ z, R.HasSize (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  K_almostEq : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntVariableSeq) a, (∀ α, ∃ z, R.HasSize (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.AlmostEqual (Z α) (Z' α)) → K Z a = K Z' a
  K_shear : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntVariableSeq) (α γ : σ) (β χ : IntegerSeq) a, α ≠ γ →
    (∀ α, ∃ z, R.HasSize (Z α) z) → R.IndepRes Z → R.Exp β → R.Exp χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.HasSize (β • Z α + χ • Z γ) z) → (∀ l, lev (fun j => a (α, j)) l ≤ lev (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  D_K : ∀ (Z : IntVariableSeq) z (a : Fin R.n → ℝ≥0), R.HasSize Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ mass R.n κ a * R.sz z
  B : LimitPlaceIndex → Type
  [mB : ∀ 𝔭, MetricSpace (B 𝔭)]
  [cB : ∀ 𝔭, Hadamard (B 𝔭)]
  [aB : ∀ 𝔭, MulAction GroupSeq (B 𝔭)]
  [iB : ∀ 𝔭, IsIsometricSMul GroupSeq (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  auxiliaryFunction₃ : ∀ 𝔭, X → B 𝔭 → ℝ
  ν_g : ∀ 𝔭 (g : GroupSeq) x, 𝔭.IsAdmissiblePlace R → ν 𝔭 (g • x) = g • ν 𝔭 x
  ν_lip : ∀ 𝔭 x y, 𝔭.IsAdmissiblePlace R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  ν_nrm : ∀ 𝔭 x, 𝔭.IsAdmissiblePlace R → dist (ν 𝔭 x) (ν 𝔭 0) = nrm x
  b_concave : ∀ 𝔭 x, 𝔭.IsAdmissiblePlace R → Hadamard.GConcave (auxiliaryFunction₃ 𝔭 x)
  b_base : ∀ 𝔭 x, 𝔭.IsAdmissiblePlace R → auxiliaryFunction₃ 𝔭 x (ν 𝔭 0) = 0
  b_smul : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.IsAdmissiblePlace R → auxiliaryFunction₃ 𝔭 (t • x) p = t * auxiliaryFunction₃ 𝔭 x p
  b_g : ∀ 𝔭 (g : GroupSeq) x p, 𝔭.IsAdmissiblePlace R → auxiliaryFunction₃ 𝔭 (g • x) (g • p) = auxiliaryFunction₃ 𝔭 x p
  b_lip : ∀ 𝔭 x y p q, 𝔭.IsAdmissiblePlace R → (auxiliaryFunction₃ 𝔭 x p - auxiliaryFunction₃ 𝔭 y p) - (auxiliaryFunction₃ 𝔭 x q - auxiliaryFunction₃ 𝔭 y q) ≤ dist x y * dist p q
  inner_le_busemann : ∀ 𝔭 x z, 𝔭.IsAdmissiblePlace R → ip x z ≤ auxiliaryFunction₃ 𝔭 x (ν 𝔭 z)
  dist_ν_sq : ∀ 𝔭 x p, 𝔭.IsAdmissiblePlace R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + nrm x ^ 2 - 2 * auxiliaryFunction₃ 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → LimitPlaceIndex) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).IsAdmissiblePlace R) →
    Pairwise (fun a a' => (𝔭 a).Disj R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * auxiliaryFunction₃ _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * auxiliaryFunction₃ _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * auxiliaryFunction₃ _ (x ⊞ z) (p a)
  block_le : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (LimitPlaceIndex.fin fun i => ∏ P ∈ Ps i, P).IsAdmissiblePlace R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e

attribute [instance] LimData.cone LimData.act LimData.mB LimData.cB LimData.aB LimData.iB

namespace LimData
variable {R : Regime} (W : LimData R)

def ζ (t : ℝ≥0) (Z : IntVariableSeq) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def z2 : ℝ := R.n * W.κ
def cd (𝔭 : LimitPlaceIndex) (z x : W.X) : ℝ := W.auxiliaryFunction₃ 𝔭 z (W.ν 𝔭 x) - ip x z
def Clean (𝔭 : LimitPlaceIndex) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.cd 𝔭 z x = 0
def SClean (𝔭 : LimitPlaceIndex) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → IntVariableSeq) z, R.Config Z z → (∀ α, z α ∈ 𝔖) → W.Clean 𝔭 (Set.range (W.K Z))
def Step (𝔭 : LimitPlaceIndex) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntVariableSeq) z (α γ : σ) a, α ≠ γ → R.Config Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → Interlace (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.mult • Z γ)) a) = W.ν 𝔭 (W.K Z a)

def Ladder (𝔭 : LimitPlaceIndex) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.IsSize (z α)) ∧ ∀ α < r, W.Step 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.mult i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def Good (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.SClean (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → IntVariableSeq) z, R.Config Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.Clean (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.Step (.fin P) 𝔖 w w'

structure Twist where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (LimitPlaceIndex.fin (u a)).IsAdmissiblePlace R
  disj : Pairwise fun a a' => (LimitPlaceIndex.fin (u a)).Disj R (.fin (u a'))
  sqf : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set GroupSeq, Regime.IndepGroups H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  h𝔞 : ∀ a, (LimitPlaceIndex.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def Twist.gain {W : LimData R} (τ : W.Twist) (x : W.X) : ℝ :=
  ∑ a, (LimitPlaceIndex.fin (τ.u a)).depth R * W.auxiliaryFunction₃ _ x (τ.pt a)
noncomputable def Twist.bound {W : LimData R} (τ : W.Twist) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end LimData

structure LimitHeightInequalities (R : Regime) (a b c : ℕ → ℕ) extends LimData R where
  stepF : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntVariableSeq) z (α γ : σ) w (𝔭 : LimitPlaceIndex), α ≠ γ →
    R.Config Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.IsAdmissiblePlace R →
    Interlace (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ zL, R.HasSize (𝔭.form (Z α) (Z γ)) zL) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.form (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (nrm (K Z w) ^ 2 - (mass R.n κ (fun j => w (α, j)) - mass R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toLimData.auxiliaryFunction₃ 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.win i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.most ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toLimData.Good 𝔖 P
  twist_gain_le : ∀ (τ : toLimData.Twist) x, -D x + τ.gain x ≤ τ.bound * nrm x
  S : X → X → X → ℝ
  S_lip : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  gainF : (ℕ → ℕ) → X → X → ℝ
  gainR : X → X → ℝ
  gainF_eq : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (LimitPlaceIndex.fin u).IsAdmissiblePlace R →
    (LimitPlaceIndex.fin v').depth R = 0 → R.Exp (cst v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    gainF v y z = (LimitPlaceIndex.fin u).depth R * toLimData.auxiliaryFunction₃ _ y (ν (.fin u) ((r : ℝ≥0) • z))
  gainF_zero : ∀ v y z, (LimitPlaceIndex.fin v).depth R = 0 → R.Exp (cst v) → gainF v y z = 0
  gainR_eq : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (LimitPlaceIndex.inf u).IsAdmissiblePlace R →
    R.sz (fun i => Real.log (c i / a i)) = ξ * (LimitPlaceIndex.inf u).depth R →
    gainR y z = (LimitPlaceIndex.inf u).depth R * toLimData.auxiliaryFunction₃ _ y (ν (.inf u) (ξ • z))
  gain_lip : ∀ v y z y' z', R.Exp (cst v) → gainF v y z - gainF v y' z' ≤
    (LimitPlaceIndex.fin v).depth R * (dist y y' * nrm z + nrm y' * dist z z')
  UpperBound₂ : ∀ (τ : toLimData.Twist) (A₀ A₁ : ℝ≥0) (z₀ z₁ zi y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → zi ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.gain y + gainF a y z₀ + gainF b y z₁ + gainF c y zi + gainR y z₀ ≤
      (LimitPlaceIndex.fin c).depth R * (nrm y * (S z₀ z₁ zi + nrm y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.gain z₀) + (D z₁ - τ.gain z₁) + (D zi - τ.gain zi)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  foreign : ∀ (Z : Fin 2 → IntVariableSeq) z, R.Config Z z → (∀ α, 0 < R.sz (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toLimData.ζ 1 (Z 0)) (toLimData.ζ 1 (Z 0 + Z 1)) (toLimData.ζ 1 (Z 1)) ^ 2))

namespace LimitHeightInequalities
variable {R : Regime} {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)

structure Datum (R : Regime) where
  σ : Type
  [fσ : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  blk : σ → ι
  Z : σ → IntVariableSeq
  z : σ → ℕ → ℝ
  t : ι → ℝ
  t_pos : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => blk α = k).card ≤ 2
  conf : ∀ k, R.Config (fun α : {α // blk α = k} => Z α) fun α => z α
  sz_pos : ∀ α, 0 < R.sz (z α)
  unif : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.Exp (cst (Q k)) ∧ (LimitPlaceIndex.fin (Q k)).depth R < t k) →
    R.UnifRes Z fun α => Q (blk α)
attribute [instance] Datum.fσ Datum.fι Datum.dι
noncomputable def Lam (d : Datum R) (x : W.X) : ℝ :=
  ∑ k, d.t k * ip x (W.K (fun α : {α // d.blk α = k} => d.Z α) fun p => top R.n 1 p.2)

end LimitHeightInequalities

noncomputable def eps (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def eps' (n r : ℕ) : ℝ := 3 * √(8 * eps n r + 4 * eps n r ^ 2)

end AbcFoundations.Heights
