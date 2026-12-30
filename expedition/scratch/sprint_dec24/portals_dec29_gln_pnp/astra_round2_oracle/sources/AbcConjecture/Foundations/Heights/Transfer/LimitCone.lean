module

public import AbcConjecture.Foundations.Heights.Transfer.TameClasses

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
def X : Type := S.Tame
instance : BoxCone S.X := BoxCone.ofSub S.Tame S.tame_zero S.tame_smul S.tame_box
instance : MulAction GroupSeq S.X where
  smul g x := ⟨S.ultralimitSMul g x.1, S.ultralimitSMul_mem_tame g x.1 x.2⟩
  one_smul x := Subtype.ext (S.ultralimitSMul_one x.1)
  mul_smul g h x := Subtype.ext (S.ultralimitSMul_mul g h x.1)
def D (x : S.X) : ℝ := S.ClassHeight x.1
def bdd (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.Bdd a}
def clip (a : ℝ≥0) (x : S.X) : S.X := ⟨S.ultralimitClip a x.1, Bdd.tame (S.ultralimitClip_mem_bounded_of_tame a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem rep_rep (x : S.X) : S.Rep (S.rep x) x.1 := x.2.1.choose_spec
def Red (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := Reduces S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → IntVariableSeq) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.Hat Z E ∧ S.Red x fun p => S.ζ p (E p) a then h.2.choose else 0
def tri (x y z : S.A.M.F) : S.A.M.F := hI S.A.mass (N3 ℚ) ![x, y, z] (0, 1)
def LimitTripleNorm (x y z : S.X) : ℝ := ulim R.U fun i => HCone.nrm (S.tri (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def finiteIncrement (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  ulim R.U fun i => S.A.gain (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure LimPlace : Type 1 where
  B : Type
  [mB : MetricSpace B]
  [cB : Hadamard B]
  [aB : MulAction GroupSeq B]
  [iB : IsIsometricSMul GroupSeq B]
  ν : S.X → B
  auxiliaryFunction₃ : S.X → B → ℝ
attribute [instance] LimPlace.mB LimPlace.cB LimPlace.aB LimPlace.iB
variable {S}
structure LimPlace.Laws (v : S.LimPlace) : Prop where
  ν_g : ∀ (g : GroupSeq) x, v.ν (g • x) = g • v.ν x
  ν_lip : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  ν_nrm : ∀ x, dist (v.ν x) (v.ν 0) = nrm x
  b_concave : ∀ x, Hadamard.GConcave (v.auxiliaryFunction₃ x)
  b_base : ∀ x, v.auxiliaryFunction₃ x (v.ν 0) = 0
  b_smul : ∀ (t : ℝ≥0) x p, v.auxiliaryFunction₃ (t • x) p = t * v.auxiliaryFunction₃ x p
  b_g : ∀ (g : GroupSeq) x p, v.auxiliaryFunction₃ (g • x) (g • p) = v.auxiliaryFunction₃ x p
  b_lip : ∀ x y p q, (v.auxiliaryFunction₃ x p - v.auxiliaryFunction₃ y p) - (v.auxiliaryFunction₃ x q - v.auxiliaryFunction₃ y q) ≤ dist x y * dist p q
  inner_le_busemann : ∀ x z, ip x z ≤ v.auxiliaryFunction₃ x (v.ν z)
  dist_ν_sq : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + nrm x ^ 2 - 2 * v.auxiliaryFunction₃ x p
variable (S)
def supp (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev Pts := ℕ → ∀ ℓ, S.A.X ℓ
def weightedDistSq (u : ℕ → ℕ) (n n' : S.Pts) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ supp (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def BdPts (u : ℕ → ℕ) (n : S.Pts) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).vol (n i ℓ) = 0) ∧ ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.weightedDistSq u n (fun _ _ => Chain.o) i ≤ C
variable {S}
structure FinLink (u : ℕ → ℕ) (v : S.LimPlace) (pt : S.Pts → v.B) : Prop where
  surj : ∀ p, ∃ n, S.BdPts u n ∧ pt n = p
  dist_pt : ∀ n n', S.BdPts u n → S.BdPts u n' →
    Tendsto (S.weightedDistSq u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  smul_pt : ∀ (g : GroupSeq) n, S.BdPts u n → S.BdPts u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  ν_pt : ∀ (x : S.X) y, S.Rep y x.1 →
    S.BdPts u (fun i ℓ => (S.A.pl ℓ).nu (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).nu (((u i).factorization ℓ : ℝ≥0) • y i)
  busemann_pt : ∀ (x : S.X) y n, S.Rep y x.1 → S.BdPts u n → Tendsto (fun i =>
    (∑ ℓ ∈ supp (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.auxiliaryFunction₃ x (pt n)))
structure InfLink (u : ℕ → ℕ) (v : S.LimPlace) : Prop where
  bInf : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0), S.Rep y x.1 → S.Rep y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), HarderNarasimhan.IsIntegerLabel (y i) (ρ i) ∧ HarderNarasimhan.IsIntegerLabel (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ c * S.lam i ∧
      (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i => S.d.bInf (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.auxiliaryFunction₃ x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.Rep y x.1 → S.Rep y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), HarderNarasimhan.IsIntegerLabel (y i) (c * S.lam i) ∧ HarderNarasimhan.IsIntegerLabel (y' i) (c * S.lam i) ∧
      S.d.colInf (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.auxiliaryFunction₃ x n + v.auxiliaryFunction₃ z n - e ≤ v.auxiliaryFunction₃ (x ⊞ z) n
end Setup

end AbcFoundations.Heights
