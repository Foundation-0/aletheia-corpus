/- Reading edition
Defines the cone model for heights, local pairing conditions, weighted coordinate
combinations, admissible forward chains and additional estimates for local point data.
-/

module

public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.U.UltrafilterProcessLawFramework

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

inductive Place2
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def Place2.u : Place2 → ℕ → ℕ | .fin u => u | .inf u => u
def Place2.convolveMatrix : Place2 → IntegerSequence | .fin u => constantLift u | .inf _ => 1
def Place2.tripleForm : Place2 → IntegerProcess → IntegerProcess → IntegerProcess
  | .fin u, X, Y => X + constantLift u • Y
  | .inf u, X, Y => constantLift u • X + Y
noncomputable def Place2.depth (R : GrowthScale) (𝔭 : Place2) : ℝ := R.budget fun i => Real.log (𝔭.u i)
def Place2.withinBounds (R : GrowthScale) (𝔭 : Place2) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.ExpBounded (constantLift 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def Place2.IsCoprime2 (R : GrowthScale) : Place2 → Place2 → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def blockMinGram (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
def mass2 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def level2 {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def InterlacingTails {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, level2 a' l ≤ level2 a l ∧ level2 a l ≤ level2 a' l + 1 ∧ level2 a (l + 1) ≤ level2 a' l

structure HeightModel (R : GrowthScale) where
  X : Type
  [cone : GramCone X]
  [act : MulAction ProjectiveVarieties2 X]
  smul_box2 : ∀ (g : ProjectiveVarieties2) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  smul_comm2 : ∀ (g : ProjectiveVarieties2) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  inner_smul_smul2 : ∀ (g : ProjectiveVarieties2) (x y : X), pairing2 (g • x) (g • y) = pairing2 x y
  D : X → ℝ
  D_nonneg : ∀ x, 0 ≤ D x
  D_smul_translate : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  D_act_eq : ∀ (g : ProjectiveVarieties2) x, D (g • x) = D x
  lowerSemicontinuous_D : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  clip_mem : ∀ A x, clip A x ∈ bdd (2 * A)
  D_truncate_le2 : ∀ A x, D (clip A x) ≤ D x
  norm_truncate_le : ∀ A x, norm2 (clip A x) ≤ norm2 x
  tendsto_truncate2 : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  growth : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → IntegerProcess) → (σ × Fin R.n → ℝ≥0) → X
  exists_comb_eq_combination : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerProcess), (∀ α, ∃ z, R.BoxLaw (Z α) z) → R.UniformPrimePowerResidues Z →
    ∃ c : GramCombination X (σ × Fin R.n) (blockMinGram σ R.n κ), c.comb = K Z
  combination_comp_embedding : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → IntegerProcess) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.BoxLaw (Z α) z) → R.UniformPrimePowerResidues Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  smul_combination : ∀ {σ : Type} [Fintype σ] (Z : σ → IntegerProcess) (g : ProjectiveVarieties2) a, (∀ α, ∃ z, R.BoxLaw (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  combination_congr_of_equiv : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntegerProcess) a, (∀ α, ∃ z, R.BoxLaw (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.ApproxEqualProcesses (Z α) (Z' α)) → K Z a = K Z' a
  combination_update_elementary : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerProcess) (α γ : σ) (β χ : IntegerSequence) a, α ≠ γ →
    (∀ α, ∃ z, R.BoxLaw (Z α) z) → R.UniformPrimePowerResidues Z → R.ExpBounded β → R.ExpBounded χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.BoxLaw (β • Z α + χ • Z γ) z) → (∀ l, level2 (fun j => a (α, j)) l ≤ level2 (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  height_combination_single_le : ∀ (Z : IntegerProcess) z (a : Fin R.n → ℝ≥0), R.BoxLaw Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ mass2 R.n κ a * R.budget z
  B : Place2 → Type
  [powerFourBound : ∀ 𝔭, MetricSpace (B 𝔭)]
  [modelInst : ∀ 𝔭, CompleteCATZeroSpace (B 𝔭)]
  [instMulAction2 : ∀ 𝔭, MulAction ProjectiveVarieties2 (B 𝔭)]
  [instIsometric : ∀ 𝔭, IsIsometricSMul ProjectiveVarieties2 (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  busemannSlope : ∀ 𝔭, X → B 𝔭 → ℝ
  actOn : ∀ 𝔭 (g : ProjectiveVarieties2) x, 𝔭.withinBounds R → ν 𝔭 (g • x) = g • ν 𝔭 x
  dist_le3 : ∀ 𝔭 x y, 𝔭.withinBounds R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  busemann : ∀ 𝔭 x, 𝔭.withinBounds R → dist (ν 𝔭 x) (ν 𝔭 0) = norm2 x
  busemann_regular : ∀ 𝔭 x, 𝔭.withinBounds R → CompleteCATZeroSpace.isGeodesicConcave (busemannSlope 𝔭 x)
  slopeAtBase : ∀ 𝔭 x, 𝔭.withinBounds R → busemannSlope 𝔭 x (ν 𝔭 0) = 0
  busemann_smul_shift : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.withinBounds R → busemannSlope 𝔭 (t • x) p = t * busemannSlope 𝔭 x p
  pairing3 : ∀ 𝔭 (g : ProjectiveVarieties2) x p, 𝔭.withinBounds R → busemannSlope 𝔭 (g • x) (g • p) = busemannSlope 𝔭 x p
  abs_pairing_sub_le_of_volume_zero : ∀ 𝔭 x y p q, 𝔭.withinBounds R → (busemannSlope 𝔭 x p - busemannSlope 𝔭 y p) - (busemannSlope 𝔭 x q - busemannSlope 𝔭 y q) ≤ dist x y * dist p q
  gramLe : ∀ 𝔭 x z, 𝔭.withinBounds R → pairing2 x z ≤ busemannSlope 𝔭 x (ν 𝔭 z)
  dist_sq_le : ∀ 𝔭 x p, 𝔭.withinBounds R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + norm2 x ^ 2 - 2 * busemannSlope 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → Place2) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).withinBounds R) →
    Pairwise (fun a a' => (𝔭 a).IsCoprime2 R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * busemannSlope _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * busemannSlope _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * busemannSlope _ (x ⊞ z) (p a)
  dist_prod_place_map_le : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (Place2.fin fun i => ∏ P ∈ Ps i, P).withinBounds R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e

attribute [instance] HeightModel.cone HeightModel.act HeightModel.powerFourBound HeightModel.modelInst HeightModel.instMulAction2 HeightModel.instIsometric

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)

def ζ (t : ℝ≥0) (Z : IntegerProcess) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def topGram : ℝ := R.n * W.κ
def lexKey (𝔭 : Place2) (z x : W.X) : ℝ := W.busemannSlope 𝔭 z (W.ν 𝔭 x) - pairing2 x z
def DefectVanishesOn (𝔭 : Place2) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.lexKey 𝔭 z x = 0
def DefectFreeFamilies (𝔭 : Place2) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → IntegerProcess) z, R.JointBoxLaw Z z → (∀ α, z α ∈ 𝔖) → W.DefectVanishesOn 𝔭 (Set.range (W.K Z))
def ForwardStep (𝔭 : Place2) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerProcess) z (α γ : σ) a, α ≠ γ → R.JointBoxLaw Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.convolveMatrix • Z γ)) a) = W.ν 𝔭 (W.K Z a)

def ForwardChain (𝔭 : Place2) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.AdmissibleLogWidth (z α)) ∧ ∀ α < r, W.ForwardStep 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.convolveMatrix i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def Good (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.DefectFreeFamilies (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → IntegerProcess) z, R.JointBoxLaw Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.DefectVanishesOn (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.ForwardStep (.fin P) 𝔖 w w'

structure LocalPointData where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (Place2.fin (u a)).withinBounds R
  hDisjoint7 : Pairwise fun a a' => (Place2.fin (u a)).IsCoprime2 R (.fin (u a'))
  hSquarefree2 : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjectiveVarieties2, GrowthScale.DisjointCoordinateStabilizers H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  hNeBot4 : ∀ a, (Place2.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def LocalPointData.weightedBusemannSlopeSum {W : HeightModel R} (τ : W.LocalPointData) (x : W.X) : ℝ :=
  ∑ a, (Place2.fin (τ.u a)).depth R * W.busemannSlope _ x (τ.pt a)
noncomputable def LocalPointData.bound {W : HeightModel R} (τ : W.LocalPointData) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end HeightModel

structure HeightEstimateModel (R : GrowthScale) (a b c : ℕ → ℕ) extends HeightModel R where
  busemannSlope_lower_bound : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerProcess) z (α γ : σ) w (𝔭 : Place2), α ≠ γ →
    R.JointBoxLaw Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.withinBounds R →
    InterlacingTails (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ levelProfile, R.BoxLaw (𝔭.tripleForm (Z α) (Z γ)) levelProfile) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (norm2 (K Z w) ^ 2 - (mass2 R.n κ (fun j => w (α, j)) - mass2 R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toHeightModel.busemannSlope 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.joinShiftedUnit i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toHeightModel.Good 𝔖 P
  bound3 : ∀ (τ : toHeightModel.LocalPointData) x, -D x + τ.weightedBusemannSlopeSum x ≤ τ.bound * norm2 x
  S : X → X → X → ℝ
  S_le_add_mul_dist : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  normalizedPairLimit : (ℕ → ℕ) → X → X → ℝ
  logRatioPairing : X → X → ℝ
  finitePair_mul_pow_eq : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (Place2.fin u).withinBounds R →
    (Place2.fin v').depth R = 0 → R.ExpBounded (constantLift v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    normalizedPairLimit v y z = (Place2.fin u).depth R * toHeightModel.busemannSlope _ y (ν (.fin u) ((r : ℝ≥0) • z))
  finitePair_eq_zero_of_depth_zero : ∀ v y z, (Place2.fin v).depth R = 0 → R.ExpBounded (constantLift v) → normalizedPairLimit v y z = 0
  laurent_limit_eq_depth_mul_pairing : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (Place2.inf u).withinBounds R →
    R.budget (fun i => Real.log (c i / a i)) = ξ * (Place2.inf u).depth R →
    logRatioPairing y z = (Place2.inf u).depth R * toHeightModel.busemannSlope _ y (ν (.inf u) (ξ • z))
  finitePair_sub_le : ∀ v y z y' z', R.ExpBounded (constantLift v) → normalizedPairLimit v y z - normalizedPairLimit v y' z' ≤
    (Place2.fin v).depth R * (dist y y' * norm2 z + norm2 y' * dist z z')
  UniformBounds2 : ∀ (τ : toHeightModel.LocalPointData) (A₀ A₁ : ℝ≥0) (z₀ z₁ zLast y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → zLast ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.weightedBusemannSlopeSum y + normalizedPairLimit a y z₀ + normalizedPairLimit b y z₁ + normalizedPairLimit c y zLast + logRatioPairing y z₀ ≤
      (Place2.fin c).depth R * (norm2 y * (S z₀ z₁ zLast + norm2 y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.weightedBusemannSlopeSum z₀) + (D z₁ - τ.weightedBusemannSlopeSum z₁) + (D zLast - τ.weightedBusemannSlopeSum zLast)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  posHyp : ∀ (Z : Fin 2 → IntegerProcess) z, R.JointBoxLaw Z z → (∀ α, 0 < R.budget (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toHeightModel.ζ 1 (Z 0)) (toHeightModel.ζ 1 (Z 0 + Z 1)) (toHeightModel.ζ 1 (Z 1)) ^ 2))

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)

structure Datum3 (R : GrowthScale) where
  σ : Type
  [hSigma2 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [hGraphDeriv : DecidableEq ι]
  matrixBlock : σ → ι
  Z : σ → IntegerProcess
  z : σ → ℕ → ℝ
  t : ι → ℝ
  t_pos : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => matrixBlock α = k).card ≤ 2
  hCoordFamily : ∀ k, R.JointBoxLaw (fun α : {α // matrixBlock α = k} => Z α) fun α => z α
  lowerLt : ∀ α, 0 < R.budget (z α)
  exists_uniform_multiplier_of_lifts : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.ExpBounded (constantLift (Q k)) ∧ (Place2.fin (Q k)).depth R < t k) →
    R.UniformResidues Z fun α => Q (matrixBlock α)
attribute [instance] Datum3.hSigma2 Datum3.fι Datum3.hGraphDeriv
noncomputable def heightFunctional (d : Datum3 R) (x : W.X) : ℝ :=
  ∑ k, d.t k * pairing2 x (W.K (fun α : {α // d.matrixBlock α = k} => d.Z α) fun p => top R.n 1 p.2)

end HeightEstimateModel

noncomputable def firstErrorBound (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def secondErrorBound (n r : ℕ) : ℝ := 3 * √(8 * firstErrorBound n r + 4 * firstErrorBound n r ^ 2)

end AuxiliaryTheory.GrowthScaleModels
