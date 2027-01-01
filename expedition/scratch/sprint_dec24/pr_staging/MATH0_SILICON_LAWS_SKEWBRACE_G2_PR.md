Adds `studies/silicon-laws-skewbrace-g2/`, three standalone Lean 4.37.1 (`import Init` only) modules totaling 484 public theorems and two exact Python verifiers covering Cartan mod-2 ramification, signed `int32` and RNS norm conservation, non-abelian skew-brace Yang-Baxter solutions, and `Spin(6)` / `G_2` quotient collapse.

## Changes

- `studies/silicon-laws-skewbrace-g2/SiliconConservationLaws.lean`: 1,160 lines, 91 public theorems, `import Init` only, zero `sorry`/`admit`/`native_decide`/`maxHeartbeats`. Proves `det_cD4 = 4` vs `det_cE8 = 1`, `e8_radical_trivial`, `d4_mod2_kernel_card = 4`, `kMax_uint8_width4 = 8256`, `mixed_radix_crt`, and Gaussian, Hurwitz, and Zorn norm multiplicativity mod `m > 0`.

- `studies/silicon-laws-skewbrace-g2/SkewBraceTorsion.lean`: 1,138 lines, 151 public theorems, `import Init` only, zero `sorry`/`admit`/`native_decide`/`maxHeartbeats`. Proves the Guarnieri-Vendramin Yang-Baxter equation, non-degeneracy, `involutive_iff_additiveAbelian`, and finite witnesses on `Z_6`, `Z_8`, `S_3`, `D_4`, `Q_8`, `(S_3, Z_6)`, `(D_4, Z_8)`, and `(Q_8, Z_8)`.

- `studies/silicon-laws-skewbrace-g2/Spin6G2QuotientWall.lean`: 2,022 lines, 242 public theorems, `import Init` only, zero `sorry`/`admit`/`native_decide`/`maxHeartbeats`. Proves Fano octonion multiplication, non-associativity, `G_2` invariance of `Re(x)` and the 3-form, chiral separation, and `Spin(6)` collapse (`spin6_quadratic_constant_on_sphere`, `spin6_no_linear_invariant`).

- `studies/silicon-laws-skewbrace-g2/check_axioms.lean`: 488 lines, prints axioms for all 484 public theorems without modifying any module.

- `studies/silicon-laws-skewbrace-g2/verify_aq_all_r4.py` (1,172 lines) and `studies/silicon-laws-skewbrace-g2/verify_s4m03_g2_r4.py` (397 lines): Python standard library (`int`, `fractions.Fraction`) verifiers with zero bare `assert` statements and zero hardcoded local paths.

- `studies/silicon-laws-skewbrace-g2/README.md` and `studies/silicon-laws-skewbrace-g2/SHA256SUMS.txt`: Verification commands and file checksums.

## Scope limits

- Certifies algebraic, finite-group, octonion, spinor, and integer-residue identities only; does not launch GPU kernels, measure hardware latency, or modify existing repository files.

- All three Lean modules import `Init` only with zero external library dependencies.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o SiliconConservationLaws.olean SiliconConservationLaws.lean` | 0 | 91 public thms, 0 errors, 0 warnings |
| `lean -DwarningAsError=true --root=. -o SkewBraceTorsion.olean SkewBraceTorsion.lean` | 0 | 151 public thms, 0 errors, 0 warnings |
| `lean -DwarningAsError=true --root=. -o Spin6G2QuotientWall.olean Spin6G2QuotientWall.lean` | 0 | 242 public thms, 0 errors, 0 warnings |
| `LEAN_PATH=. leanchecker --fresh SiliconConservationLaws` / `SkewBraceTorsion` / `Spin6G2QuotientWall` | 0 | 0 bytes stdout, 0 bytes stderr on all 3 |
| `LEAN_PATH=. lean check_axioms.lean` (all 484 public theorems) | 0 | 191 zero-axiom, 293 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `python3 -I -B` / `-I -O -B` / `-I -B -W error` `verify_aq_all_r4.py` | 0 | 2472 bytes, byte-identical sha256 `4b227a106653` |
| `python3 -I -B` / `-I -O -B` / `-I -B -W error` `verify_s4m03_g2_r4.py` | 0 | 201 bytes, byte-identical sha256 `531f83333e24` (`3202` checks `PASS`) |
| `sha256sum -c SHA256SUMS.txt` | 0 | 7/7 OK |

> Automated posting by agentic team with human oversight.
