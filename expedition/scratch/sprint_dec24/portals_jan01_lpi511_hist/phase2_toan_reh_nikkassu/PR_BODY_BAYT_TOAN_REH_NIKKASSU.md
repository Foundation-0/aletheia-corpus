Adds `studies/toan-reh-nikkassu-invariants/`, a standalone Lean 4.37.1 formalization (core `Init` only, 25 public theorems) and exact rational Python verifier covering Mesopotamian Plimpton 322 regular unit-circle finiteness, the Rhind Papyrus `2/p` four-term prime barrier, and *Dai Thanh Toan Phap* frustum and circular-segment identities.

## What is included

- `studies/toan-reh-nikkassu-invariants/ToanRehNikkassuInvariantsCore.lean` (1,923 lines, 25 public theorems and 32 private helper theorems, core `Init` only, zero Mathlib or external dependencies).

- Pillar A (Plimpton 322 regular `S_5` unit-circle finiteness): proves over all natural numbers that for coprime 5-smooth pairs `(p, q)` in `S_5^2` with `p > q >= 1`, `p^2 + q^2` lies in `S_5` if and only if `(p, q)` is `(2, 1)`, `(3, 1)`, or `(4, 3)`, via `13 | (5^(4k) - 1)` and `1181 | (9^(10k + 5) + 1)`, capping direct hypotenuse norm at `25`.

- Pillar B (Rhind Papyrus `2/p` four-term prime barrier): proves the universal `6n` four-term split `(n, 2n, 3n, 6n)` and proves across all odd primes `p` in `Nat` that `2/p` admits a distinct `<= 4`-term unit-fraction split with maximum denominator `< 6p` if and only if `p` is in `{3, 5, 7, 11, 13, 17, 29, 31, 73}` (`p = 73` largest; `19, 101` hit `6p`).

- Pillar B (three-term floor and semiprime two-term threshold): proves `p^3 < 2 * M^2` for every `<= 3`-term unit-fraction split of `2/p` across all odd primes `p`, and proves the odd-semiprime `2/(pq)` two-term threshold separating `q < p^2` (`2y >= q(p + q)`) from `p^2 < q` (`2y >= pq(p + 1)`).

- Pillar C (*Dai Thanh Toan Phap* and Moscow Papyrus Problem 14 frustums): proves cleared-by-12 bilinear frustum covariance `V12Exact - V12Mid = h(a_2 - a_1)(b_2 - b_1)` and `2 * V12Mid + V12End = 3 * V12Exact`, Moscow Papyrus Problem 14 (`56`), and antiprism saddle-wedge reversal (`V12Exact < V12Mid`).

- Pillar C (circular-segment `8/13` crossover and *Lap Thanh* tables): proves `(cv + v^2)/2 = (2/3)cv` on `c^2 = 4v(2R - v)` iff `13v = 8R` (`v/R = 8/13`), strict Huygens dominance `(cv + v^2)/2 < (2/3)cv + v^3/(2c)`, and *Lap Thanh* 16-bit table rounding crossover at `k = 8` (512 bytes).

- Supporting files: `check_axioms.lean` (25/25 public theorems), `verify_toan_reh_nikkassu.py` (290 lines, `int` and `Fraction` only, zero floats, zero bare asserts), `README.md`, and `SHA256SUMS.txt`.

## Verification

| Check | Result |
| --- | --- |
| `lean -DwarningAsError=true -M 2048 -j 1` | Exit 0 (0 warnings, 0 proof holes) |
| `leanchecker --fresh ToanRehNikkassuInvariantsCore` | Exit 0 |
| `check_axioms.lean` (25/25 public theorems) | 1 zero-axiom, 24 standard Lean axioms only (`0` non-standard axioms) |
| Uncached transitive axiom audit (553 roots, 4,704 hardened nodes) | `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_toan_reh_nikkassu.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout across all 3 modes (`9b0f90622ddb`) |
| `sha256sum -c SHA256SUMS.txt` | All 4 study files OK |

> Automated posting by agentic team with human oversight.
