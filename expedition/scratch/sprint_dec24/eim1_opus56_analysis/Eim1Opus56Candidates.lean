/-! Candidate theorems from EIM1_OPUS56_INDEPENDENT_ANALYSIS.md. Lean 4 core only, no Mathlib. -/
namespace Eim1Opus56

/-- Rope/beat identity: the two private waits at a rendezvous sum to the public beat. -/
theorem wait_beat (x y : Int) :
    (max x y - x) + (max x y - y) = (x - y).natAbs := by omega

/-- Swapping the parties keeps the public beat and swaps the waits. -/
theorem beat_blind_to_order (x y : Int) :
    (x - y).natAbs = (y - x).natAbs ∧ max x y - x = max y x - x := by omega

/-- Beat plus one's own wait determines the signed offset. -/
theorem own_wait_resolves (x y x' y' : Int)
    (hb : (x - y).natAbs = (x' - y').natAbs)
    (hw : max x y - x = max x' y' - x') : x - y = x' - y' := by omega

/-- One use of a max channel cannot carry two nontrivial messages without error. -/
theorem one_talker (a₁ a₂ b₁ b₂ : Int) (ha : a₁ < a₂) (hb : b₁ < b₂) :
    max a₂ b₁ = max a₂ b₂ ∨ max a₁ b₂ = max a₂ b₂ := by omega

/-- Serial and parallel composition of waiting relays `x ↦ max a (x+b)` stay in the family. -/
theorem relay_serial (a b a' b' x : Int) :
    max a' (max a (x + b) + b') = max (max a' (a + b')) (x + (b + b')) := by omega
theorem relay_parallel (a b a' b' x : Int) :
    max (max a (x + b)) (max a' (x + b')) = max (max a a') (x + max b b') := by omega

/-- A relay erases exactly the inputs at or below its bell `a - b`. -/
theorem relay_kernel (a b x y : Int) :
    max a (x + b) = max a (y + b) ↔ x = y ∨ (x ≤ a - b ∧ y ≤ a - b) := by omega

/-- Two singers running the same rule on the same beat history never change their offset. -/
theorem symmetric_singers (f : Nat → Nat → Int) (x y : Nat → Int)
    (hx : ∀ n, x (n+1) = x n + f n (x n - y n).natAbs)
    (hy : ∀ n, y (n+1) = y n + f n (y n - x n).natAbs) :
    ∀ n, x n - y n = x 0 - y 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    have h : (x k - y k).natAbs = (y k - x k).natAbs := by omega
    rw [hx, hy, h]; omega

def fib : Nat → Nat × Nat          -- (F n, F (n+1))
  | 0 => (0, 1)
  | n+1 => let p := fib n; (p.2, p.1 + p.2)

/-- Arithmetic core of the ten-minute theorem. -/
theorem ten_minute_core (q : Nat) :
    (q ∣ (fib 24).1 ∧ q ∣ (fib 23).1 - 1) ↔ q ∣ 144 := by
  rw [← Nat.dvd_gcd_iff]
  have : Nat.gcd (fib 24).1 ((fib 23).1 - 1) = 144 := by decide +kernel
  rw [this]

/-- `0 ≤ u + v√5`, decided over the integers. -/
def nonneg (u v : Int) : Bool :=
  if 0 ≤ u then (0 ≤ v || 5*v*v ≤ u*u) else (0 ≤ v && u*u ≤ 5*v*v)
/-- One letter of the clock on `(a + bφ)/q`; `true` = 晚 (two years). -/
def letter (q : Int) (s : Int × Int) : Bool × (Int × Int) :=
  let a := s.1 + q; let b := s.2 - q
  if nonneg (2*a + b) b then (true, (s.1 + s.2, s.1 + 2*s.2 - q)) else (false, (s.2, s.1 + s.2))
def run (q : Int) : Nat → Int × Int → List Bool × (Int × Int)
  | 0, s => ([], s)
  | n+1, s => let r := letter q s; let t := run q n r.2; (r.1 :: t.1, t.2)
def age (w : List Bool) : Nat := w.foldl (fun n b => n + if b then 2 else 1) 0

theorem russell_1930_returns :
    (run 16 16 (13,0)).2 = (13,0) ∧ age (run 16 16 (13,0)).1 = 24 := by decide +kernel
theorem hooke_2250_returns :
    (run 144 16 (137,0)).2 = (137,0) ∧ age (run 144 16 (137,0)).1 = 24 := by decide +kernel

/-- Vow code: three parity checks as bit masks over 7-bit words (bit i = position i). -/
def par (n : Nat) : Bool := (List.range 7).foldl (fun b i => b != n.testBit i) false
def syn (x : Nat) : Bool × Bool × Bool := (par (x &&& 29), par (x &&& 58), par (x &&& 116))
def err (x : Nat) : Option Nat := (List.range 7).find? (fun i => syn (2^i) == syn x)
def cw (x : Nat) : Nat := match err x with | none => x | some i => x ^^^ 2^i
/-- With the second message aboard, a single misreading is detected or destroys both messages. -/
theorem vow_fragile : ∀ x : Fin 128, ∀ j : Fin 7, err x.val ≠ none →
    err (x.val ^^^ 2^j.val) = none ∨
    ((cw (x.val ^^^ 2^j.val)) % 16 ≠ cw x.val % 16 ∧ err (x.val ^^^ 2^j.val) ≠ err x.val) := by
  decide +kernel

end Eim1Opus56
open Eim1Opus56 in
#print axioms wait_beat
#print axioms Eim1Opus56.one_talker
#print axioms Eim1Opus56.relay_kernel
#print axioms Eim1Opus56.symmetric_singers
#print axioms Eim1Opus56.ten_minute_core
#print axioms Eim1Opus56.russell_1930_returns
#print axioms Eim1Opus56.vow_fragile
