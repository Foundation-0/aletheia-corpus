import AbcConjecture.NumberFields.AllDegrees.SingleScale.SlopeLawStatement

namespace AbcNumberFields.DegreeFree.Layer
def slopeBound (m : ℕ) : ℕ := (200 * m ^ 3) ^ (6000 * m * E.ExponentBound₂ 2000 m ^ 2)
end AbcNumberFields.DegreeFree.Layer

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights NumberField
open AbcNumberFields.E (Lev Num Big mW ExponentBound₂)

structure Params (F : Type) [Field F] [NumberField F] (n Q U p j₀ : ℕ) (J t : ℝ) : Prop where
  Q_ge : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ Q ^ 100 ≤ U ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (Module.finrank ℚ F)) → 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
  size : (U : ℝ) ^ 36 * (generatorSize F n (U ^ 13) + t ^ 2) ≤ J ∧ fieldLoss F ≤ generatorSize F n (U ^ 13) ∧
    1 ≤ generatorSize F n (U ^ 13) ∧ logRootDisc F ≤ J
  level : 10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ ExponentBound₂ 2000 n ≤ J ∧ Real.log J ≤ t
def lowSize (Q r : ℕ) (J t : ℝ) : ℝ := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * t ^ 2 * r
open Classical in
def baseSizes (Q p r : ℕ) (J t : ℝ) : Finset ℝ :=
  insert (t ^ 2 + 2 * t ^ 2 * r) ((Finset.range (Q ^ 13 + 2)).biUnion fun i : ℕ =>
    (LiftScale.leaves (t ^ 2) p (lowSize Q r J t + i * (J / (Q : ℝ) ^ 13))).biUnion fun z =>
      (Finset.range (r + 1)).image fun c : ℕ => z + 2 * t ^ 2 * c)
variable {A : Host} {n : ℕ}
structure Over (S₀ : Lev A.d₀ n) (S : Window A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * logRootDisc A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.lP = S₀.lP ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.Rm = S₀.Rm ∧ S.Dm = S₀.Dm ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
def mkLift (S : Window A n) (U r : ℕ) (J t : ℝ) : LiftScale A n :=
  ⟨S, J, U, Real.exp (-10 * t), t ^ 2, generatorSize A.F n (U ^ 13), J ^ (11 / 2 : ℝ), 2 * 2 ^ r⟩
def mkCtx (S : Window A n) (Q U j₀ : ℕ) (J t : ℝ) (G : Generators A.F n (U ^ 13) (generatorSize A.F n (U ^ 13))) : Ctx A n where
  S := S
  r := G.r
  s := G.s
  x := t ^ 2
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  zX := t ^ 2
  zW := lowSize Q G.r J t
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (mkLift S U G.r J t).ρ
  ρ₁ := (mkLift S U G.r J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure Pre (S₀ : Lev A.d₀ n) (S : Window A n) (b C Q U p j₀ r : ℕ) (J t : ℝ) : Prop where
  par : Params A.F n Q U p j₀ J t
  num : Num S₀ b J t
  big : Big n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = baseSizes Q p r J t
  count : 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U

def SizesAdmissible : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q U p j₀ r : ℕ) (J t : ℝ), Params F n Q U p j₀ J t →
  30 * (r + 1) ^ n * (p + 1) ^ n ≤ U → (∀ z ∈ baseSizes Q p r J t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (baseSizes Q p r J t).card ≤ t ^ 3
def WindowExists : Prop := ∀ {A : Host} {n : ℕ} (S₀ : Lev A.d₀ n) (ξ : ∀ P : Nat.Primes, CombOver (p := P) (A.A₀.res P) n),
  Laws A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, Continued (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : Window A n, Over S₀ S
def PreBounds : Prop := ∀ {A : Host} {n : ℕ} (S₀ : Lev A.d₀ n) (S : Window A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  Pre S₀ S b C Q U p j₀ r J t → t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    r + 1 ≤ U ∧ S.mg ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.lost ∧ S.lost ≤ 24 * J ^ 5 ∧ S.tr ≤ 1 / t ∧ J ^ 8 ≤ S.card ∧
    J ^ (1 / 5 : ℝ) ≤ S.Rm ∧ (S.Rm : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def LiftNums : Prop := ∀ {A : Host} {n : ℕ} (S₀ : Lev A.d₀ n) (S : Window A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  Pre S₀ S b C Q U p j₀ r J t → (mkLift S U r J t).Nums
def BaseLifts : Prop := ∀ {A : Host} {n : ℕ} (S₀ : Lev A.d₀ n) (S : Window A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  Pre S₀ S b C Q U p j₀ r J t → ∀ z ∈ baseSizes Q p r J t, (mkLift S U r J t).Base z
def ScaleUnitInequalities : Prop := ∀ {A : Host} {n : ℕ} (S₀ : Lev A.d₀ n) (S : Window A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : Generators A.F n (U ^ 13) (generatorSize A.F n (U ^ 13))), Pre S₀ S b C Q U p j₀ G.r J t → (mkCtx S Q U j₀ J t G).Nums
def ScaleVariableLifts : Prop := ∀ {A : Host} {n : ℕ} (S₀ : Lev A.d₀ n) (S : Window A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : Generators A.F n (U ^ 13) (generatorSize A.F n (U ^ 13))), Pre S₀ S b C Q U p j₀ G.r J t →
  (mkCtx S Q U j₀ J t G).HasOne ∧ (mkCtx S Q U j₀ J t G).Express

end AbcNumberFields.DegreeFree.Layer
