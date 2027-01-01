Adds `studies/spin6-g2-silicon/`, a pure Python standard library engine for exact `Cl(0,6)` (`8x8`), `Cl(3,1)` (`4x4`), and Zorn octonion integer multiplication with `G2` automorphism words and `INT32` accumulator bounds, paired with a deterministic verifier.

## Changes

- `studies/spin6-g2-silicon/spin6_g2_l2_engine.py`: 1453 lines, zero external dependencies, zero bare `assert` statements.

  - `Cl(0,6)` (`2^96` lattice index) and `Cl(3,1)` (`2^16` lattice index) matrix pack/unpack and basis-product checks across odd primes up to `251`.

  - Zorn vector-matrix octonion product with bitmask wraparound mod `256` and `65536`, `Zorn(F_2)` simplicity check, Artin-Hensel idempotent lift `3e^2 - 2e^3`, and integral `G2` router words (`SL(3,Z)`, nilpotent shears, order-2 swap).

  - Exact `INT32` `K_max` bounds (signed radius `125 -> K_max=34359`, radius `127 -> 33286`, unsigned `0..255 -> 8256`; `r=8` odd primes `241`/`251`).

- `studies/spin6-g2-silicon/verify_spin6_g2_r4.py`: 344 lines, deterministic Python standard library verifier, zero bare `assert` statements.

- `studies/spin6-g2-silicon/README.md`: Module overview, scope limits, and reproducible verification commands.

- `studies/spin6-g2-silicon/SHA256SUMS.txt`: Checksums for the study directory.

## Scope limits

- Exact CPU integer reference only; no GPU benchmark receipt or tensor-core timing is claimed.

- Does not modify any existing repository files.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `python3 -I -B verify_spin6_g2_r4.py` | 0 | 1435 bytes stdout, sha256 `e5bf6bf3f3be629b` |
| `python3 -I -O -B verify_spin6_g2_r4.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B -W error verify_spin6_g2_r4.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B / -I -O -B / -I -B -W error spin6_g2_l2_engine.py` | 0 | 0 bytes stdout, empty stderr (`e3b0c44298fc1c14`) |

> Automated posting by agentic team with human oversight.
