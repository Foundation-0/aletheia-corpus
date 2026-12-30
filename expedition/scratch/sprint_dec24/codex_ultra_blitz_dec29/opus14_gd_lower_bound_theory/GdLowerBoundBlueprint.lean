/-
  Blueprint only: NOT compiled in this run (no Lean process was started).
  Target: Lean 4.37.1, `Init` only (no Mathlib).  Exponents are integers over a common denominator,
  so x0 > 0 is the block duration exponent and every rational inequality is cleared.
-/
namespace GdLowerBound

/-- Barrier at d = 6 (g* = 12/25).  Hypotheses are the eight LP rows of the report, Section 4. -/
theorem barrier_d6 (g rho0 om nu dl rl omP xlP rlP x0 : Int)
    (hconn : 5 * g + dl - rl - 4 * nu ≤ 0) (hgap : rl ≤ dl) (hplat : nu ≤ om)
    (hstage : x0 + 5 * om ≤ 5 * rho0) (hplatP : rho0 ≤ omP)
    (hstageP : xlP + 5 * omP ≤ 5 * rlP) (hnest : x0 ≤ xlP) (hgapP : rlP ≤ x0) :
    25 * g ≤ 12 * x0 := by omega

/-- Hence exponent 2 (g = x0/2) is infeasible in the family at d = 6. -/
theorem no_alpha_two_d6 (g rho0 om nu dl rl omP xlP rlP x0 : Int) (hx : 0 < x0)
    (htwo : x0 ≤ 2 * g)
    (hconn : 5 * g + dl - rl - 4 * nu ≤ 0) (hgap : rl ≤ dl) (hplat : nu ≤ om)
    (hstage : x0 + 5 * om ≤ 5 * rho0) (hplatP : rho0 ≤ omP)
    (hstageP : xlP + 5 * omP ≤ 5 * rlP) (hnest : x0 ≤ xlP) (hgapP : rlP ≤ x0) : False := by
  omega

/-- Barrier at d = 5 (g* = 6/16). -/
theorem barrier_d5 (g rho0 om nu dl rl omP xlP rlP x0 : Int)
    (hconn : 4 * g + dl - rl - 3 * nu ≤ 0) (hgap : rl ≤ dl) (hplat : nu ≤ om)
    (hstage : x0 + 4 * om ≤ 4 * rho0) (hplatP : rho0 ≤ omP)
    (hstageP : xlP + 4 * omP ≤ 4 * rlP) (hnest : x0 ≤ xlP) (hgapP : rlP ≤ x0) :
    16 * g ≤ 6 * x0 := by omega

/-- A scan: `none` = rule 3 (one ordinary leaf), `some k` = a hit skipping k leaves. -/
def total : List (Option Nat) → Nat
  | [] => 0
  | none :: t => 1 + total t
  | some k :: t => k + total t

def skipped : List (Option Nat) → Nat
  | [] => 0
  | none :: t => skipped t
  | some k :: t => k + skipped t

/-- Lemma 11 counting core: total progress is at most #scans + skipped. -/
theorem total_le (l : List (Option Nat)) : total l ≤ l.length + skipped l := by
  induction l with
  | nil => simp [total, skipped]
  | cons a t ih =>
    cases a with
    | none => simp only [total, skipped, List.length_cons]; omega
    | some k => simp only [total, skipped, List.length_cons]; omega

/-- With q queries and the output scanned, success (total = N) forces N - q - 1 skipped leaves. -/
theorem skipped_ge (l : List (Option Nat)) (N q : Nat) (hN : total l = N) (hq : l.length ≤ q + 1) :
    N - q - 1 ≤ skipped l := by
  have h := total_le l
  omega

end GdLowerBound
/- Follow-on (needs reals/measure theory, hence Mathlib): one-query bounds, Hoelder estimate, small-gradient lemma. -/
