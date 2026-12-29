# A380592 prime congruence in Lean 4.37.1: report

**Result.** The congruence is proved as stated, for every prime `p` (2 and 3 included) and every `k ≥ 1`, from the combinatorial definition of `a(n)`. No sharpening was needed.

```lean
theorem prime_congruence (p k : Nat) (hp : Prime p) (hk : 1 ≤ k) :
    a (p * k) % p = if (p : Int) ∣ (-2) ^ k - 1 then 0 else a k % p
```

**Corrections to the brief**
- The brief gives `a(3) = 57`. The value is **27** (OEIS, brute force and the Lean kernel agree). `a_three : a 3 = 27`.
- The guard script has no `--pool-wait` option. I used `--wait-seconds`.
- `leanchecker` needs `lake env` in front. Without it, it exits 1 with "Could not find any oleans".

**Edge cases** (all 23 pairs with `pk ≤ 12`, `p` from 2 to 12, tested before proving; no failure at a prime)
- `p = 2`: never the zero branch, so `a(2k) ≡ a(k) (mod 2)` (`parity`). `p = 3`: always the zero branch, so `3 ∣ a(3k)` (`three_dvd_a`).
- `k = 1`, `p ≠ 3`: `a(p) ≡ 1 (mod p)` (`a_prime`).
- `k = 0` fails for every prime, since `a(0) = 1` (`fails_at_zero`). Composite `p = 4`, `k = 1` fails, since `a(4) = 1083 ≡ 3` (`fails_for_four`).
- `p ∣ (-2)^k - 1` and `p ∣ 2^k - (-1)^k` agreed in every tested case (numerical check only, not a Lean theorem).

**Other main theorems**
- `orbit_reduction`: `a(pk) ≡ #{level tables fixed by all k block rotations} (mod p)`.
- `card_fixed`: that number is exactly `a(k) · Σ_{h<p} (2^h · C(p-1,h))^k`, for any `p ≥ 1` and `k ≥ 1`.
- `level_build`, `equal_scores_iff`, `inner_sum`: collapse of fixed tables. These cover and extend `Blocks.lean`.
- `total_points_bounds`, `common_score_bounds`: total in `[2n(n-1), 3n(n-1)]`, common score in `[2(n-1), 3(n-1)]`.
- `score_eq_sum_gain`, `card_unique`: the score and the count do not depend on how they are set up.

**Non-vacuity, in the kernel from the same `a`:** `a 0 = 1`, `a 1 = 1`, `a 2 = 3`, `a 3 = 27` (all 729 tables), `a 4 = 1083` (proved merge of score distributions).

**Package.** `A380592Congruence` with submodules `Finite`, `Orbit`, `Table`, `Block`, `Pattern`, `Modular`, `Main`, `FourTeams`, plus `AxiomAudit`. 184 theorems and 57 definitions and instances in source. `packages = []`.

**Checks** (isolated copy, since deleted)
- `lake build --wfail`: rc 0, 13 s from clean.
- `leanchecker --fresh A380592Congruence` and `--fresh AxiomAudit`: rc 0 each, about 55 s in parallel.
- `#print axioms` on 50 theorems: 38 `[propext, Quot.sound]`, 10 `[propext]`, 2 none. `prime_congruence`: `[propext, Quot.sound]`.
- Sweep of all 558 constants in the library: nothing beyond `propext` and `Quot.sound`. Full listing in `work/axiom_audit.txt`.
- Prose gate on `README.md`: 0 failures, 0 warnings. `SHA256SUMS`: 14 files, all match.

**Not done:** the optional no-draw symmetry theorem, and the values `a(5)` to `a(12)`, which remain computed rather than formally proved. No priority is claimed for the congruence; I did not search the literature.
