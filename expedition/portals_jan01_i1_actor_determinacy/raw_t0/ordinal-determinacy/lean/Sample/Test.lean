import Sample.Queries

namespace VerificationMaster.Sample
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

def lt (x a b : Z) := pt x a ∈ pt x b
def neg (x a b : Z) := ∀ i ∈ left x, i ∈ un x b ↔ i ∉ un x a
def void (x t : Z) := ¬ ∃ i ∈ left x, ∀ a ∈ t, i ∈ un x a
def across (x a b c : Z) := ∀ i ∈ left x, i ∈ un x b ↔ pair (pt x a) i ∈ bin x c
def down (x a b c : Z) := ∀ i ∈ left x, i ∈ un x b ↔ pair i (pt x a) ∈ bin x c

def check (x j a b c t : Z) :=
  (j = natZ 0 ∧ lt x a b) ∨ (j = natZ 1 ∧ neg x a b) ∨ (j = natZ 2 ∧ void x t) ∨
  (j = natZ 3 ∧ across x a b c) ∨ (j = natZ 4 ∧ down x a b c)

def test (x y : Z) := check x (left y) (left (left (right y))) (right (left (right y)))
  (left (right (right y))) (right (right (right y)))

theorem test_pred (m : ModelsZF D) : Pred₂ D test := by
  have l := left_fn m
  have r := right_fn m
  have n0 := natZ_mem m 0
  have n1 := natZ_mem m 1
  have n2 := natZ_mem m 2
  have n3 := natZ_mem m 3
  have n4 := natZ_mem m 4
  unfold Pred₂ test check lt neg void across down pt un bin
  model

theorem test_ask (n : ℕ) : test x (ask n a b y s) ↔ check x (natZ n) a b y s := by
  simp only [test,ask,left_pair,right_pair]

structure Copy (D T K x M F : Z) : Prop where
  zf : ModelsZF D
  theta : Theta D T
  k : K ∈ T
  m : IsMeasure D K M
  f : F ∈ D
  good : AE M fun i => ev F i ∈ tuples D T ∧ left (ev F i) ∈ i
  eq : ∀ y ∈ tests D, AE M fun i => test (ev F i) y ↔ test x y

end
end VerificationMaster.Sample
