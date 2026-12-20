import Erdos700

/-!
# Five distinct prime factors in Erdős 700(a)

The first possible largest prime is 37. The first possible product is 21630.
For each other product in either range a certificate gives one index and
two prime factors omitted by its binomial coefficient.
-/

namespace Erdos700
namespace Five

open Finset

private def carry (n k p j : ℕ) : Bool :=
  Nat.ble (p ^ j) (k % (p ^ j) + (n - k) % (p ^ j))

private def seen (n k p h : ℕ) : Bool :=
  (List.range' 1 h).any (carry n k p)

private def part (n k p : ℕ) : ℕ :=
  if seen n k p 16 then p else 1

private def score (n k c d e : ℕ) : ℕ :=
  part n k 2 * part n k 3 * part n k c * part n k d * part n k e

private def segment (n c d e start len : ℕ) : Bool :=
  (List.range' start len).all (fun k => Nat.ble (n / e) (score n k c d e))

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

example : segment 48174 7 31 37 2 4096 = true := by decide +kernel
#check Nat.Coprime.of_dvd_left
#check Nat.Coprime.of_dvd_right
#check Nat.Coprime.of_dvd
#check Nat.Prime.dvd_iff_one_le_factorization
#check Nat.Coprime.mul_dvd_of_dvd_of_dvd
#check Nat.gcd_mul_left
#check Nat.coprime_mul_iff_left
#check List.any_eq_true
#check List.range'_1_concat
#check Nat.add_mul_div_left
#check Nat.lt_of_not_ge
#check List.mem_range'_1
#check Bool.and_eq_true
#check Nat.Coprime.coprime_mul_left
#check Nat.mul_dvd_mul
#check Nat.mul_dvd_mul_left
