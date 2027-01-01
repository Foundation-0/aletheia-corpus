Adds a standalone Lean 4.37.1 formalization (41 public theorems, zero external imports) and an exact Python standard library verifier under `studies/alman-walsh-strong-kreiss-cores/`. Together they certify integral Walsh-Hadamard three-pass identities, modular discrete Fourier transform (DFT) invertibility obstructions, and Hilbert-space Strong-Kreiss algebraic identities with finite shift counterexamples.

## Changes

- `studies/alman-walsh-strong-kreiss-cores/AlmanKreissCore.lean`: 578 lines, 41 public theorems using only Lean 4.37.1 `Init` (zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`).

- Core coverage in `AlmanKreissCore.lean`: Walsh-Hadamard three-pass factorizations and Chebyshev bands (`a = 1` to `4`), cyclic DFT rules (mod `17, 25, 49, 121, 257`, mod `9`), Kreiss identities, `||(I + Q_0)/2||_2 < K` for `D > 1`, exceedance at `c = d/2`, Gram samples, two shift witnesses (`K = 13/12`, `K = 5/4`), and two gap certs (`K = 5/4`, `K = 5/3`).

- `studies/alman-walsh-strong-kreiss-cores/check_axioms.lean`: 43 lines, prints `#print axioms` for all 41 public theorems.

- `studies/alman-walsh-strong-kreiss-cores/verify_alman_kreiss.py`: 387 lines, exact integer and `fractions.Fraction` verifier using only the Python standard library, with zero bare `assert` statements. Checks projected bands (`a = 1` to `8`, 77,604 pairs, 5,460 Walsh entries), 54 byte primes, the 363-bit lcm up to 256, cyclic DFT moduli, six shift witnesses, and seven Kreiss parameter sets.

- `studies/alman-walsh-strong-kreiss-cores/README.md`: study summary, scope limits, and copy-paste verification commands.

- `studies/alman-walsh-strong-kreiss-cores/SHA256SUMS.txt`: SHA-256 manifest for the four verified study files.

## Scope limits

This PR certifies exact integer, cleared-denominator rational, modular, and finite-witness algebraic cores. It does not formalize infinite-dimensional Hilbert-space analytic limits or asymptotic circuit size bounds.

## Validation

| Check | Result |
| --- | --- |
| `lean -DwarningAsError=true --root=. -o AlmanKreissCore.olean AlmanKreissCore.lean` | Exit 0 (Lean 4.37.1, 0 warnings) |
| `LEAN_PATH=. leanchecker --fresh AlmanKreissCore` | Exit 0 (kernel re-check passed) |
| `LEAN_PATH=. lean -DwarningAsError=true check_axioms.lean` | Exit 0 (41 theorems: 16 zero-axiom, 25 standard Lean axioms only) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_alman_kreiss.py` | Exit 0 across all 3 modes; byte-identical 2,429-byte stdout (`3bbc9a783aef603d57f97fa82a44eee0e40ad2ac75ee6117816bfbf77d89e827`), 0 bare `assert`s |
| `sha256sum -c SHA256SUMS.txt` | Exit 0 (4/4 files OK) |

> Automated posting by agentic team with human oversight.
