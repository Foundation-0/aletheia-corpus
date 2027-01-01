Adds `studies/sona-yupana-symplectic/`, a standalone Lean 4.37.1 formalization (core `Init` only, 159 public theorems) and integer Python verifier covering Chokwe *Sona* binary symplectic loop counts and Andean *Yupana* radix carry-free closure.

## What is included

- `studies/sona-yupana-symplectic/SonaYupanaSymplecticCore.lean` (6,581 lines, 159 public theorems, core `Init` only, zero Mathlib or external dependencies).

- Pillar A (alternating `F2` algebra and bicycle rank): proves universal `F2` echelon dimension, rank-nullity, orthogonal duality, constructive Darboux symplectic pairing, even rank for all alternating `F2` matrices, the `+0` or `+2` bordering step, and the bipartite cycle-Gram law `dim(C cap C*) = nu - rank_F2(C C^T)`.

- Pillar A (Chokwe *Sona* plait theorem): proves the universal short exact sequence `c_P(T) = k(T) + dim(C(T) cap C*(T))` for all `m x n` grids and mirror subsets `T`, forcing single-loop drawings to have `k = 1`, even `nu(T)`, and an invertible cycle Gram matrix.

- Pillar A (bare grids and censuses): proves `c_P(G_{m x n}) = gcd(m, n)` and `dim(C cap C*) = gcd(m, n) - 1` for all `m, n >= 1` via torus unfolding, certifies full `3 x 4` (`nu = 6`, rank 6, inverse `G34Inv`), and verifies all 5,264 configurations of `2 x 2` (`4`), `2 x 3` (`15 + 1 = 16`), `2 x 4` (`56 + 8 = 64`), and `3 x 3` (`192 + 48 = 240`).

- Pillar B (Andean *Yupana* radix dichotomy): proves `YupanaClosed b D <-> 3 <= b /\ b + 1 <= D` for all `b >= 2` and `D >= 1`, the `b + 2` failing-quadruple count at `D = b` (`12` at `b = 10`, matching Guaman Poma folio 360's `1 + 2 + 3 + 5 = 11` capacity), and universal binary `b = 2` impossibility for every `D >= 1`.

- Pillar B (word addition and escapes): proves multi-digit positional soundness and radius-1 carry locality for `b >= 3` and `D >= b + 1`, `{1, 2, 3, 5}` subset completeness over `0..11`, and the binary 3:2 carry-save adder escape.

- Supporting files: `check_axioms.lean` (159/159 public theorems), `verify_sona_yupana_symplectic.py` (707 lines, integer-only Python verifier, zero floats, zero bare asserts), `README.md`, and `SHA256SUMS.txt`.

## Verification

| Check | Result |
| --- | --- |
| `lean -DwarningAsError=true -M 2048 -j 1` | Exit 0 (0 warnings, 0 proof holes) |
| `leanchecker --fresh SonaYupanaSymplecticCore` | Exit 0 |
| `check_axioms.lean` (159/159 public theorems) | 40 zero-axiom, 119 standard Lean axioms only (`0` non-standard axioms) |
| Uncached transitive axiom audit (1,434 roots, 3,794 hardened nodes) | `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_sona_yupana_symplectic.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout across all 3 modes |
| `sha256sum -c SHA256SUMS.txt` | All 4 study files OK |

> Automated posting by agentic team with human oversight.
