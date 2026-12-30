module

public import AbcConjecture.Foundations.Heights.Transfer.LimitData
public import AbcConjecture.Foundations.Heights.RealPlace.IsometricEmbedding
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderClasses

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights
open HCone

namespace Setup
variable {R : Regime} (S : Setup R)

abbrev SubobjectSeq : Type := ℕ → S.A.M.Sub Unit

theorem exists_ultra : ∃ (N : Type) (_ : RkLat N), Nonempty (RkLat.IsUltra R.U (fun _ => S.A.M.Sub Unit) N) :=
  RkLat.exists_ultra R.U _ 1 fun _ => S.A.mass.le

def SubobjectUltraproduct : Type := S.exists_ultra.choose

instance : RkLat S.SubobjectUltraproduct := S.exists_ultra.choose_spec.choose

def ultra : RkLat.IsUltra R.U (fun _ => S.A.M.Sub Unit) S.SubobjectUltraproduct := S.exists_ultra.choose_spec.choose_spec.some

abbrev cls : LatticeHom S.SubobjectSeq S.SubobjectUltraproduct := S.ultra.cls

theorem cls_sup (T T' : S.SubobjectSeq) : S.cls (T ⊔ T') = S.cls T ⊔ S.cls T' := S.cls.map_sup' _ _

theorem cls_inf (T T' : S.SubobjectSeq) : S.cls (T ⊓ T') = S.cls T ⊓ S.cls T' := S.cls.map_inf' _ _

def out (T : S.SubobjectUltraproduct) : S.SubobjectSeq := (S.ultra.surj T).choose

theorem cls_out (T : S.SubobjectUltraproduct) : S.cls (S.out T) = T := (S.ultra.surj T).choose_spec

def divByLambda (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def emb (x : S.X) : Fil S.SubobjectUltraproduct := S.ultra.lim (S.divByLambda (S.rep x))

structure Tm (T : S.SubobjectSeq) : Prop where
  word : ∀ i, S.A.Word (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def centeredIndicator (T : S.SubobjectSeq) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • Fil.ind (T i)).addConst (-(⌊(S.lam i : ℝ) * FiniteLengthSystem.lg (T i)⌋ : ℤ))

open Classical in
def cl (T : S.SubobjectSeq) : S.X := if h : ∃ x : S.X, S.Rep (S.centeredIndicator T) x.1 then h.choose else 0

def dg (T : S.SubobjectSeq) : ℝ := ulim R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : Regime) : LimitPlaceIndex := .inf (u₀ R)

def bν (x z : S.X) : ℝ := S.data.auxiliaryFunction₃ (P₀ R) x (S.data.ν (P₀ R) z)

def Psi (z : S.X) (T : S.SubobjectSeq) : ℝ := S.dg T + S.bν (S.cl T) z

def Tight (z : S.X) (T : S.SubobjectSeq) : Prop := S.Tm T ∧ S.Psi z T = 0

def iota (T T' : S.SubobjectSeq) : ℝ :=
  ulim R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.supDef ℓ (T i) (T' i)) / (S.lam i * R.J i)

def lenAt (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ supp m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.bar ℓ U) ((S.A.pl ℓ).T.win (φ * m.factorization ℓ) (S.A.bar ℓ U'))).toReal

def len (u : ℕ → ℕ) (g : ℝ) (T T' : S.SubobjectSeq) : ℝ :=
  ulim R.U fun i => S.lenAt (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev SubobjectFamilyModPrime : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure SeqReducesTo (T : S.SubobjectSeq) (V : S.SubobjectFamilyModPrime) : Prop where
  tm : S.Tm T
  near : Tendsto (fun p : ℕ × Nat.Primes => ValLat.d1 (S.A.red p.2 (T p.1)) (V p)) R.mostP (𝓝 0)

end Setup

def Comonotone {L : Type*} [RkLat L] (y y' : Fil L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end AbcFoundations.Heights
