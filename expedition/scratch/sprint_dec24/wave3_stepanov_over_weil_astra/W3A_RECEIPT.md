# Verification receipt

The standalone module was compiled and replayed with Lean 4.37.1 in this directory. The source SHA-256 is `aac1717d5031a5414add8e9e9e74db7fa0d0b2aeec033dcd2c694dab9612b06c`. All 59 printed declarations were checked against the standard axiom inventory. Of these, 11 are axiom-free and 48 use only `propext`, `Classical.choice` and `Quot.sound`. The single import is `Std`.

## Guarded compilation

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
unset LEAN_PATH
mkdir -p /tmp/w3a_lean
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o /tmp/w3a_lean/StepanovOverWeilEngine.olean StepanovOverWeilEngine.lean
```

**RC=0** with zero warnings and zero errors. Standard output follows verbatim.

```text
'RatPoly.dm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.bezout' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.greatest' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.dmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.derivative_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.repeated' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.radicalMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.wronskian' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.wronskian_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.wronskian_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.mason' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.polynomialFermat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.sharpMason' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.copIff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.exponentTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.matrixKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.spectralUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.spectralFloor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.noDiagonalZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.unchangedAway' does not depend on any axioms
'Linear.noCancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.defectBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.trap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.coerciveTrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.taylorDvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.factorDvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.globalSection' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.coupledCriterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.taylor_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.shift_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.multiplicity_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.uniform_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.fibre_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.twist_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.side_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.twist_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.block_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.frobenius_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.elliptic_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.quintic_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.nonzero_sections' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.exact_counts' does not depend on any axioms
'RatPoly.Jets.evAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatPoly.Jets.evScale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curves.certificate5' does not depend on any axioms
'Curves.certificate7' does not depend on any axioms
'Curves.certificate11' does not depend on any axioms
'Curves.certificate13' does not depend on any axioms
'Curves.certificate17' does not depend on any axioms
'Curves.certificate19' does not depend on any axioms
'Curves.certificate23' does not depend on any axioms
'Curves.quintic7' does not depend on any axioms
'Curves.quintic11' does not depend on any axioms
```

Standard error was empty (0 bytes).

```text
```

## Fresh kernel replay

```bash
LEAN_PATH=/tmp/w3a_lean python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh StepanovOverWeilEngine
```

**RC=0** with zero warnings and zero errors. Standard output was empty (0 bytes).

```text
```

Standard error was empty (0 bytes).

```text
```

The temporary module directory was removed after replay.

## Independent exact checks

Python 3.14.8 ran each file under each flag set as `python3 FLAGS FILE`. All six standard output streams compared byte for byte, including the final newline. Every standard error stream was empty. Source inspection by abstract syntax tree found no bare assertions or floating-point or complex literals.

| File | Flags | RC | Bytes | SHA-256 of stdout |
|---|---|---:|---:|---|
| `verify_stepanov_over_weil.py` | `-I -B` | 0 | 363 | `c011f4f42066f0ec3a81187c42c847c4c24cd814b8032b6d82eb279f2581b19e` |
| `verify_stepanov_over_weil.py` | `-I -O -B` | 0 | 363 | `c011f4f42066f0ec3a81187c42c847c4c24cd814b8032b6d82eb279f2581b19e` |
| `verify_stepanov_over_weil.py` | `-I -B -W error` | 0 | 363 | `c011f4f42066f0ec3a81187c42c847c4c24cd814b8032b6d82eb279f2581b19e` |
| `verify_stepanov_over_weil_independent.py` | `-I -B` | 0 | 363 | `c011f4f42066f0ec3a81187c42c847c4c24cd814b8032b6d82eb279f2581b19e` |
| `verify_stepanov_over_weil_independent.py` | `-I -O -B` | 0 | 363 | `c011f4f42066f0ec3a81187c42c847c4c24cd814b8032b6d82eb279f2581b19e` |
| `verify_stepanov_over_weil_independent.py` | `-I -B -W error` | 0 | 363 | `c011f4f42066f0ec3a81187c42c847c4c24cd814b8032b6d82eb279f2581b19e` |

### Common output

```text
PASS kernels=Q+Fp Mason=10 Fermat_degree_cases=744 block_floor=2
genus p count twist degree twist_degree
1 5 8 4 6 0
1 7 8 8 6 6
1 11 12 12 12 12
1 13 20 8 24 6
1 17 20 16 24 18
1 19 20 20 24 24
1 23 24 24 30 30
2 7 8 8 6 6
2 11 12 12 12 12
REJECTED Frobenius jet, bracket, coprime, count, duplicate, exponent, floor, full rank, jet, overlap, radical, trap, zero
```

The first verifier uses dense rational arithmetic, Euclidean gcd, Gauss-Jordan elimination, binomial jets, direct pair counts and finite quadratic-form tests. The second uses sparse coefficients, Sylvester ranks, finite box collisions, Horner translation, split-fibre partition and explicit block eigenvalues. Neither imports the other or a shared helper. Each checks 503 cyclic two-row systems over four prime fields. The bounded Fermat sweep tests degree arithmetic independently of the universal Lean theorem.

Each verifier caught all 13 planted controls. They cover a wrong Frobenius jet, a false bracket, a shared polynomial factor, an incorrect count, a duplicate site, exponent two, an excessive floor, a full-rank matrix, a corrupted rational jet, overlapping blocks, an incorrect radical degree, an infeasible signed budget and a zero polynomial. An unexpected rejection or surviving control terminates the run.

## Integrity

Run `sha256sum -c SHA256SUMS.txt` from the delivery directory. The manifest covers the Lean source, both verifiers, the monograph and this receipt. It excludes itself and the live execution log.
