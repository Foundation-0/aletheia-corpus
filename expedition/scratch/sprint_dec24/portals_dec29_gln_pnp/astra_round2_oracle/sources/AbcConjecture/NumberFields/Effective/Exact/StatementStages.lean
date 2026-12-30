import AbcConjecture.NumberFields.Effective.Exact.StatementCurveLemma

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone
open AbcFoundations.WittJets (LatticeWord)

def cd {A : Arith} (q : Nat.Primes) (z x : A.M.F) : ℝ := (A.pl q).b z ((A.pl q).nu x) - ip x.ctr z.ctr

def T8 : Prop := ∀ (A : Arith) (g : GG Name) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  Steps.lenAt A m φ (mvS A g U) (mvS A g U') = Steps.lenAt A m φ U U'

def G1 : Prop := ∀ (A : Arith) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).nu x) + ip T.ctr Θ.ctr - nrm T.ctr * √(2 * cd q Θ x) ≤ (A.pl q).b T ((A.pl q).nu (x ⊞₂ Θ))

def G2 : Prop := ∀ (A : Arith) (_ : Degree A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.Fin' w → A.Fin' Θ →
  HarderNarasimhan.IsIntegerLabel w R → HarderNarasimhan.IsIntegerLabel Θ R → 0 < N →
  cd q (m • Θ) (m • w) ≤ m * (A.col q ((N : ℝ≥0) • w) Θ + m * nrm Θ.ctr ^ 2 / (2 * N))

def ExactFifthStageOfSecond : Prop := C2 → C5
def ExactSixthStageOfFirstFifth : Prop := C1 → C5 → C6

structure Out : Prop where
  c6 : C6
  t1 : T1
  t2 : T2
  t3 : T3
  t4 : T4
  t5 : T5
  t6 : T6
  t8 : T8
  g1 : G1
  g2 : G2

theorem out_of (c1 : C1) (c2 : C2) (c5 : ExactFifthStageOfSecond) (c6 : ExactSixthStageOfFirstFifth) (t1 : T1) (t2 : T2) (t3 : T3) (t4 : T4) (t5 : T5) (t6 : T6)
    (t8 : T8) (g1 : G1) (g2 : G2) : Out :=
  ⟨c6 c1 (c5 c2), t1, t2, t3, t4, t5, t6, t8, g1, g2⟩

end AbcNumberFields.E.Exact
