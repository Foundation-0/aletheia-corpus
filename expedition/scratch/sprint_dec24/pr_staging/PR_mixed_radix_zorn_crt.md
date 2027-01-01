Adds `studies/mixed-radix-zorn-crt/`, a pure-`Init` Lean 4.37.1 formalization (96 theorems) and three standalone Python standard library engines for mixed-radix residue-number arithmetic combining a hardware `2^8` channel (`m0 = 256`) with odd moduli, Hurwitz `D_4/(2)` nilpotency obstructions, and Zorn split-octonion algebra modulo `2` and `256`.

## Changes

- `studies/mixed-radix-zorn-crt/MixedRadixZornCrt.lean`: 1,141 lines, 96 theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Proves coprimality of `2^k` with every odd modulus, Garner mixed-radix reconstruction, balanced representative recovery, bitmask equivalence (`x & 0xFF = x mod 256`), and the Hurwitz `O_{D_4}/(2)` nilpotent sandwich obstruction ruling out `F_4` and `M_2(F_2)`.

  - Proves Zorn norm multiplicativity, simplicity of `Zorn(F_2)`, Artin-Hensel quadratic lifting (`3e^2 - 2e^3`), and the sharp INT32 cutoff (`131056 * 128^2 < 2^31` versus `131072 * 128^2 = 2^31`) with dual conservation across split ranks `1, 2, 4, 8, 16`.

  - Applied Lean 4.37.1 `Init`-only syntax cleanups (`Int.dvd_mul_of_dvd_left`/`right` arity, `let` instead of `set`, explicit `zero` unfolds in `one_mul`/`mul_one`, and `Classical.byContradiction`) so the file compiles cleanly under `-DwarningAsError=true`.

- `studies/mixed-radix-zorn-crt/verify_mixed_radix_crt.py`: 484 lines, standalone Python verifier with zero bare `assert` statements checking `F_4` reducedness, Zorn norm and homomorphism identities, Artin-Hensel lifting, and INT32 accumulator bounds.

- `studies/mixed-radix-zorn-crt/mixed_radix_zorn_crt.py`: 1,433 lines, standalone mixed-radix `2^8` plus odd-prime CRT and Zorn matrix-multiplication engine verifying 64-bit and 180-bit exact arithmetic with zero discrepancies.

- `studies/mixed-radix-zorn-crt/hypercomplex_rns_layers.py`: 1,886 lines, standalone footprint and accumulator-rank verifier comparing split-algebra RNS layers (`Spin(6)` / `Cl(0,6)` and Zorn `E_8`) against dense baselines.

- `studies/mixed-radix-zorn-crt/README.md` and `SHA256SUMS.txt`: Study overview, reproducible commands, and file checksums.

## Scope limits

- Covers exact integer mixed-radix CRT, modular algebraic obstructions, and CPU-verified Python arithmetic engines; does not claim GPU kernel timings or modify existing repository files.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true -R . -o MixedRadixZornCrt.olean MixedRadixZornCrt.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh MixedRadixZornCrt` | 0 | 0 bytes stdout, 0 bytes stderr |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_mixed_radix_crt.py` | 0 | Byte-identical stdout across all 3 modes (`status=PASS`, empty stderr) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `mixed_radix_zorn_crt.py` & `hypercomplex_rns_layers.py` | 0 | Byte-identical stdout across all 3 modes (`discrepancies=0`, `status pass`, empty stderr) |

> Automated posting by agentic team with human oversight.
