import Formality.Protocol
import Formality.Records

/-!
# The watch and the three equations

Each site has one equation. Under the hypothesis that n is odd, each equation
forces opposite parities on the two adjacent links. The existing protocol
closes both cases for the parity of w at Murph.

Run `lake env lean examples/Watch.lean` after `lake build`.
-/

namespace Watch

open Formality.Triangle

/-- A link carries false for even and true for odd. -/
def parity (z : Int) : Bool := decide (z % 2 = 1)

def murph (w x n : Int) : View :=
  ⟨decide (n % 2 = 0), decide (w + x = n), parity w, parity x⟩

def tars (x y n : Int) : View :=
  ⟨decide (n % 2 = 0), decide (x + y = n + 2), parity x, parity y⟩

def cooper (y w n : Int) : View :=
  ⟨decide (n % 2 = 0), decide (y + w = n + 4), parity y, parity w⟩

private theorem opposite {a b n : Int}
    (same : (a + b) % 2 = n % 2) (odd : n % 2 ≠ 0) :
    parity a ≠ parity b := by
  by_cases p : a % 2 = 1
  · have q : b % 2 ≠ 1 := by omega
    simp [parity, p, q]
  · have q : b % 2 = 1 := by omega
    simp [parity, p, q]

theorem murph_local (w x n : Int) : Local (murph w x n) := by
  simp only [Local, murph, decide_eq_true_eq, decide_eq_false_iff_not]
  intro equation odd
  exact opposite (by omega) odd

theorem tars_local (x y n : Int) : Local (tars x y n) := by
  simp only [Local, tars, decide_eq_true_eq, decide_eq_false_iff_not]
  intro equation odd
  exact opposite (by omega) odd

theorem cooper_local (y w n : Int) : Local (cooper y w n) := by
  simp only [Local, cooper, decide_eq_true_eq, decide_eq_false_iff_not]
  intro equation odd
  exact opposite (by omega) odd

def ring (w x y n : Int) : World
  | .a => murph w x n
  | .b => tars x y n
  | .c => cooper y w n

theorem compatible (w x y n : Int) : Compatible (ring w x y n) := by
  intro i
  cases i with
  | a => exact ⟨murph_local w x n, rfl, rfl⟩
  | b => exact ⟨tars_local x y n, rfl, rfl⟩
  | c => exact ⟨cooper_local y w n, rfl, rfl⟩

/-- The joint rule discharges both branches of the return proof at Murph. -/
theorem even_by_relay (w x y n : Int)
    (m : w + x = n) (t : x + y = n + 2) (c : y + w = n + 4) :
    n % 2 = 0 := by
  have active : ∀ i, (ring w x y n i).premise = true := by
    intro i
    cases i with
    | a => exact decide_eq_true m
    | b => exact decide_eq_true t
    | c => exact decide_eq_true c
  exact of_decide_eq_true (Formality.Protocol.target_by_split (compatible w x y n) active)

/-- An observer with all three equations can also add them. -/
theorem even_by_addition (w x y n : Int)
    (m : w + x = n) (t : x + y = n + 2) (c : y + w = n + 4) :
    n % 2 = 0 := by
  have sum : 2 * (w + x + y) = 3 * n + 6 := by omega
  clear m t c
  omega

/-- Any two equations allow n = 7. Exactly the omitted equation fails. -/
theorem missing_equation (missing : Site) :
    ∃ w x y : Int, (ring w x y 7 .a).target = false ∧
      ∀ i, (ring w x y 7 i).premise = decide (i ≠ missing) := by
  cases missing with
  | a => exact ⟨6, 4, 5, by decide, by intro i; cases i <;> decide⟩
  | b => exact ⟨4, 3, 7, by decide, by intro i; cases i <;> decide⟩
  | c => exact ⟨4, 3, 6, by decide, by intro i; cases i <;> decide⟩

/-- Every even n works, so the three equations leave its value undetermined. -/
theorem every_even_works (k : Int) :
    ∃ w x y : Int, w + x = 2 * k ∧ x + y = 2 * k + 2 ∧ y + w = 2 * k + 4 :=
  ⟨k + 1, k - 1, k + 3, by omega⟩

/-! ## Which argument did TARS use?

At tick three Murph either has all three citations or has received nothing.
The two private arguments below lead to the same public citations. This
models access to a record separately from the cost proved in Deadline.lean.
-/
namespace Arrival

inductive Method where
  | addition | parity
  deriving DecidableEq

structure Run where
  method : Method
  delivered : Bool

def packet : List Site := [.a, .b, .c]

def view (r : Run) : List Site := if r.delivered then packet else []

def Valid : Prop :=
  ∀ w x y n : Int, w + x = n → x + y = n + 2 → y + w = n + 4 → n % 2 = 0

/-- The mathematical justification is available in either case. -/
theorem valid_by (m : Method) : Valid := by
  cases m with
  | addition => exact even_by_addition
  | parity => exact even_by_relay

def ProvedByThree (r : Run) : Prop := r.delivered = true ∧ Valid

/-- This record establishes successful delivery of a valid certificate. -/
theorem verdict : Formality.Records.Forces view ProvedByThree packet := by
  intro r received
  refine ⟨?_, valid_by r.method⟩
  cases h : r.delivered <;> simp_all [view, packet]

/-- Every method remains possible after receiving that very packet. -/
theorem possible (m : Method) :
    ∃ r, view r = packet ∧ ProvedByThree r ∧ r.method = m :=
  ⟨⟨m, true⟩, rfl, ⟨rfl, valid_by m⟩, rfl⟩

theorem method_hidden :
    ¬ ∃ decode : List Site → Method, ∀ r, view r = packet → decode (view r) = r.method := by
  rintro ⟨decode, correct⟩
  have ha : decode packet = .addition := correct ⟨.addition, true⟩ rfl
  have hp : decode packet = .parity := correct ⟨.parity, true⟩ rfl
  cases ha.symm.trans hp

/-- A later log can identify the method without changing the certificate. -/
def later (r : Run) : List Site × Method := (view r, r.method)

theorem method_revealed : ∃ decode : List Site × Method → Method, ∀ r, decode (later r) = r.method :=
  ⟨Prod.snd, fun _ => rfl⟩

end Arrival
end Watch
