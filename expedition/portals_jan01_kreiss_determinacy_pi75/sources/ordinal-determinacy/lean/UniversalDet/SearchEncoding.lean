import UniversalDet.SearchSyntax
import UniversalDet.SearchSeed
import UniversalDet.SearchPair

/-!
# Pure syntax for stationary failure

The tuple c has sixteen parameters in order. They are the support, alphabet,
valid pairs, conditions, extension, dense openness, incidence, positive and
negative verdicts, coordinate decisions, two internal sequence spaces, ω,
zero, the payoff, and the tested family of countable subsets. Each table is
a set of rows using left-associated Kuratowski pairs.
-/

namespace UniversalDet.Search.Code
noncomputable section
open ZFSet

abbrev Parameters := Fin 16 → Z
abbrev El := UniversalDet.Letter
variable {α : Type}

def signIndex (s : Bool) : Fin 16 := if s then 7 else 8

/-- Each letter of the alphabet is literally in the support. -/
def tables (c : Parameters) (sub : c 1 ⊆ c 0) : Tables (El (c 1)) (El (c 0)) where
  code := fun y => ⟨y.val,sub y.property⟩
  valid := fun r t => ZFSet.pair r.val t.val ∈ c 2
  condition := fun r q => ZFSet.pair r.val q.val ∈ c 3
  below := fun r q p => ZFSet.pair (ZFSet.pair r.val q.val) p.val ∈ c 4
  denseOpen := fun r d => ZFSet.pair r.val d.val ∈ c 5
  hits := fun d p => ZFSet.pair d.val p.val ∈ c 6
  verdict := fun r t p s => ZFSet.pair (ZFSet.pair r.val t.val) p.val ∈ c (signIndex s)
  reads := fun r t p n y =>
    ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair r.val t.val) p.val) (natZ n)) y.val ∈ c 9

def trace (c : Parameters) (a : Z) : Set (El (c 0)) := {z | z.val ∈ a}

def payoff (c : Parameters) : Set (Play (El (c 1))) := {x | playZ x ∈ c 14}

def wrong (c : Parameters) (x : Z) (s : Bool) := ¬ (x ∈ c 14 ↔ s = true)

def test (c : Parameters) (a r t x p : Z) (s : Bool) : Prop :=
  ZFSet.pair r t ∈ c 2 ∧
  (∀ n ∈ c 12, ∃ q ∈ a, ZFSet.pair n q ∈ p ∧ ZFSet.pair r q ∈ c 3 ∧
    (∃ y ∈ a, ZFSet.pair n y ∈ x ∧ ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair r t) q) n) y ∈ c 9) ∧
    ∀ i ∈ n, ∃ z ∈ a, ZFSet.pair i z ∈ p ∧ ZFSet.pair (ZFSet.pair r q) z ∈ c 4) ∧
  (∀ D ∈ a, ZFSet.pair r D ∈ c 5 → ∃ n ∈ c 12, ∃ q ∈ a, ZFSet.pair n q ∈ p ∧ ZFSet.pair D q ∈ c 6) ∧
  ∃ q ∈ a, ZFSet.pair (c 13) q ∈ p ∧ ZFSet.pair (ZFSet.pair r t) q ∈ c (signIndex s)

def failure (c : Parameters) (a : Z) (s : Bool) :=
  ∃ r ∈ a, ∃ t ∈ a, ∃ x ∈ c 10, ∃ p ∈ c 11, test c a r t x p s ∧ wrong c x s

def allFail (c : Parameters) : Prop :=
  ∀ a ∈ c 15, failure c a true ∨ failure c a false

namespace Syntax
open Clause
private abbrev up (a : α) := some a
private abbrev pop (c : Fin 16 → α) := some ∘ c

private def previous (c : Fin 16 → α) (a r p n q : α) : Clause α :=
  Clause.all n (ex (up a) (conj (two (up none) none (up (up p)))
    (three (up (up r)) (up (up q)) none (up (up (c 4))))))

private def output (c : Fin 16 → α) (a r t x n q : α) : Clause α :=
  ex a (conj (two (up n) none (up x))
    (five (up r) (up t) (up q) (up n) none (up (c 9))))

private def atLevel (c : Fin 16 → α) (a r t x p n : α) : Clause α :=
  ex a (conj (two (up n) none (up p)) (conj (two (up r) none (up (c 3)))
    (conj (output (pop c) (up a) (up r) (up t) (up x) (up n) none)
      (previous (pop c) (up a) (up r) (up p) (up n) none))))

private def dense (c : Fin 16 → α) (a r p d : α) : Clause α :=
  imp (two r d (c 5)) (ex (c 12) (ex (up a)
    (conj (two (up none) none (up (up p))) (two (up (up d)) none (up (up (c 6)))))))

private def verdict (c : Fin 16 → α) (a r t p : α) (s : Bool) : Clause α :=
  ex a (conj (two (up (c 13)) none (up p))
    (three (up r) (up t) none (up (c (signIndex s)))))

def body (c : Fin 16 → α) (a r t x p : α) (s : Bool) : Clause α :=
  conj (two r t (c 2))
    (conj (Clause.all (c 12) (atLevel (pop c) (up a) (up r) (up t) (up x) (up p) none))
      (conj (Clause.all a (dense (pop c) (up a) (up r) (up p) none)) (verdict c a r t p s)))

def incorrect (c : Fin 16 → α) (x : α) (s : Bool) : Clause α :=
  if s then (Clause.mem x (c 14)).neg else Clause.mem x (c 14)

def fails (c : Fin 16 → α) (a : α) (s : Bool) : Clause α :=
  let d := pop (pop (pop (pop c)))
  ex a (ex (up a) (ex (up (up (c 10))) (ex (up (up (up (c 11)))) (conj
    (body d (up (up (up (up a)))) (up (up (up none))) (up (up none)) (up none) none s)
    (incorrect d (up none) s)))))

def stationaryTest : Clause (Fin 16) :=
  Clause.all 15 (disj (fails some none true) (fails some none false))

theorem body_sem (c : Fin 16 → α) (a r t x p : α) (s : Bool) (v : α → Z) :
    (body c a r t x p s).sem v = test (v ∘ c) (v a) (v r) (v t) (v x) (v p) s := rfl

theorem incorrect_sem (c : Fin 16 → α) (x : α) (s : Bool) (v : α → Z) :
    (incorrect c x s).sem v ↔ wrong (v ∘ c) (v x) s := by
  cases s <;> simp [incorrect,Clause.mem,Clause.neg,wrong]

theorem fails_sem (c : Fin 16 → α) (a : α) (s : Bool) (v : α → Z) :
    (fails c a s).sem v ↔ failure (v ∘ c) (v a) s := by
  simp only [fails, Clause.ex, Clause.conj, body_sem, incorrect_sem]
  rfl

theorem stationaryTest_sem (v : Parameters) : stationaryTest.sem v ↔ allFail v := by
  simp only [stationaryTest,Clause.all,Clause.disj,fails_sem]
  rfl

end Syntax

/-- Transfer all the bad local tests at once through a genuine elementary map.
The quantified support in the target may now include elements outside j's range. -/
theorem transfer {M N : Z} {S : Z → Prop} {j : Z → Z} (e : Elementary S M N j)
    (hm : M.IsTransitive) (hn : N.IsTransitive) {c : Parameters} (hc : InModel M c) :
    allFail c ↔ allFail (j ∘ c) :=
  (Syntax.stationaryTest_sem c).symm.trans
    ((Clause.transfer e hm hn Syntax.stationaryTest c hc).trans
      (Syntax.stationaryTest_sem (j ∘ c)))

end
end UniversalDet.Search.Code
