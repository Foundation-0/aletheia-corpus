import Erdos700
open Finset Erdos700
#check Nat.lt_pow_of_log_lt
#check Nat.Prime.coprime_iff_not_dvd
#check Nat.coprime_primes
#check Nat.Coprime.mul_dvd_of_dvd_of_dvd
#check Nat.Coprime.mul_left
#check Nat.Coprime.mul_right
#check Nat.Coprime.dvd_of_dvd_mul_right
#check Nat.primeFactors_mul
#check Nat.Prime.primeFactors
#check Nat.primeFactors_one
#check Nat.mem_primeFactors
#check Nat.log_lt_of_lt_pow
#check Nat.factorization_choose
#check Nat.Prime.factorization_pos_of_dvd
#check List.prod_cons
#check List.prod_ne_zero
#check Nat.prime_iff
#check Nat.prime_of_mem_primeFactors
#check Nat.le_of_dvd
#check Nat.Prime.dvd_of_dvd_prod
#check Nat.prime_dvd_prime_iff_eq
#check Nat.primeFactorsList_prod
set_option maxRecDepth 8000 in
example : #{i ∈ Ico 1 7 | 23 ^ i ≤ 305509 % 23 ^ i + (71677177 - 305509) % 23 ^ i} = 0 := by decide +kernel
