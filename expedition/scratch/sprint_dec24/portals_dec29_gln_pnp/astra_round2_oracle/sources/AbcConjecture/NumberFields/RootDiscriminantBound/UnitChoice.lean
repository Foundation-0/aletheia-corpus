import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitChoiceStatement
import AbcConjecture.NumberFields.RootDiscriminantBound.JetLifts
import AbcConjecture.NumberFields.RootDiscriminantBound.WordsStatement

namespace AbcNumberFields.DegreeFree.Layer.Bounded
def slopeExp (n : ℕ) : ℕ := 12000 * n * (E.LiftsS.linearOrder n * 530) ^ 2
def slopeFactor (n m : ℕ) : ℕ := (200 * m ^ 3) ^ slopeExp n
end AbcNumberFields.DegreeFree.Layer.Bounded

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights NumberField Module
open AbcNumberFields.E (Lev Num Big mW)

def sumLevel (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := C * (logRootDisc F + (1 + Real.log (finrank ℚ F)) ^ E)
abbrev Removal (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  RemovalData F n (U ^ 13) (liftSize F n (U ^ 13)) (flagLoss F n)
structure Params (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  Q_ge : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * digits F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : digits F ≤ U ∧ degreeLoss F ≤ t
  size : 4 * liftSize F n (U ^ 13) ≤ V * J ∧ 0 ≤ differentSize F ∧ logRootDisc F ≤ fieldLoss F ∧
    (Q : ℝ) ^ 100 * (differentSize F + fieldLoss F + flagLoss F n) ≤ J
  level : 10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.LiftsS.linearOrder n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
def baseSizes (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ => LiftScale.leaves (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : Host} {n : ℕ}
def mkLift (S : Window A n) (V U : ℕ) (J t : ℝ) : LiftScale A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
def mkCtx (S : Window A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : Spanning A.F) : Ctx A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  mon_empty := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  zX := t ^ 2
  zW := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (mkLift S V U J t).ρ
  ρ₁ := (mkLift S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure Pre (S₀ : Lev A.d₀ n) (S : Window A n) (b C Q V U p j₀ : ℕ) (J t : ℝ) (G : Removal A.F n U) (Ω : Spanning A.F) :
    Prop where
  par : Params A.F n Q V U p j₀ J t
  num : Num S₀ b J t
  big : Big n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = baseSizes p G.r (V * J) G.ℓ t
  sharp : SharpLaws A 2000

def ParamsExist : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  sumLevel (slopeExp n) (slopeFactor n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ slopeFactor n m ∧ ∃ V U p j₀ t, Params F n (100 * m ^ 3) V U p j₀ J t
def SizesAdmissible : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) (G : Removal F n U),
  Params F n Q V U p j₀ J t → (∀ z ∈ baseSizes p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (baseSizes p G.r (V * J) G.ℓ t).card ≤ t ^ 3
def PreBounds : Prop := ∀ {A : Host} {n : ℕ} {S₀ : Lev A.d₀ n} {S : Window A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : Removal A.F n U} {Ω : Spanning A.F}, Pre S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.mg ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.lost ∧ S.lost ≤ 24 * J ^ 5 ∧ S.tr ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.Rm ∧ (S.Rm : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def LiftUnits : Prop := ∀ {A : Host} {n : ℕ} {S₀ : Lev A.d₀ n} {S : Window A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : Removal A.F n U} {Ω : Spanning A.F}, Pre S₀ S b C Q V U p j₀ J t G Ω → (mkLift S V U J t).Units
def BaseLifts : Prop := ∀ {A : Host} {n : ℕ} {S₀ : Lev A.d₀ n} {S : Window A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : Removal A.F n U} {Ω : Spanning A.F}, Pre S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ baseSizes p G.r (V * J) G.ℓ t, (mkLift S V U J t).Base z
def RemovalFits : Prop := ∀ {A : Host} {n : ℕ} {S₀ : Lev A.d₀ n} {S : Window A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : Removal A.F n U} {Ω : Spanning A.F}, Pre S₀ S b C Q V U p j₀ J t G Ω →
  Fits (mkLift S V U J t) G (6 * n * (p + 1) ^ n)
def ScaleUnitInequalities : Prop := ∀ {A : Host} {n : ℕ} {S₀ : Lev A.d₀ n} {S : Window A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : Removal A.F n U} {Ω : Spanning A.F}, Pre S₀ S b C Q V U p j₀ J t G Ω → (mkCtx S Q V U j₀ J t Ω).Nums
def ScaleVariableLifts : Prop := ∀ {A : Host} {n : ℕ} {S₀ : Lev A.d₀ n} {S : Window A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : Removal A.F n U} {Ω : Spanning A.F}, Pre S₀ S b C Q V U p j₀ J t G Ω →
  (mkCtx S Q V U j₀ J t Ω).HasOne ∧ (mkCtx S Q V U j₀ J t Ω).Express
def SlopeLaws : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : Template) (s : WittJets.Scale) (m : ℕ) (J : ℝ),
  E.MachineQ.Hyp T s m → OnePlace T → sumLevel (slopeExp T.n) (slopeFactor T.n m) F ≤ J →
    SlopeLawsAt F T s m (slopeFactor T.n m) J

end AbcNumberFields.DegreeFree.Layer.Bounded
