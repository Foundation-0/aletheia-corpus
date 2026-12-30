import AbcConjecture.Foundations.WittJets.ExactJets.Existence.IntervalTiling

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum

structure Big (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  log_le : Real.log J ≤ t
  J_ge : 20 ≤ J
  b_ge : 20 ≤ b
  t_ge : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  pow_C : t ^ C ≤ J
  pow_b : t ^ (10 * (b + 30)) ≤ J

structure ScaleData {A : Arith} (d : Degree A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.HeightLaws c₀
  hBig : Big n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n
  tiled : Tiled d b C J (windows (1 / 2) (eta J) (Real.log J ^ b)) ζ
  beside : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    WittJets.ExactSetup.Beside (eta J) (windows (1 / 2) (eta J) (Real.log J ^ b)) (lamOf b J) (ζ' P) (ζ P)

namespace ScaleData
variable {A : Arith} {d : Degree A} {n : ℕ}
def t (W : ScaleData d n) : ℝ := Real.log W.J
def Λ (W : ScaleData d n) : Finset ℝ := windows (1 / 2) (eta W.J) (Real.log W.J ^ W.b)
end ScaleData

def T0 : ℝ := 10 ^ 30
def big {A : Arith} (d : Degree A) (n : ℕ) : Filter (ScaleData d n) := Filter.principal {W | T0 ≤ W.t}

class Bd (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end AbcNumberFields.E
