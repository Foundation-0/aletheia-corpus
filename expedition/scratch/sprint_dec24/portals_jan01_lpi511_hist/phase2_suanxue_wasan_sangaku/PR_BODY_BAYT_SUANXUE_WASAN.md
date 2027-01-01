Adds `studies/suanxue-wasan-sangaku/`, a standalone Lean 4.37.1 formalization (core `Init` only, 44 public theorems) and exact Python verifier covering three algebraic bridges across Chinese *Suanxue* and Japanese *Wasan* / *Sangaku* methods.

## What is included

- `studies/suanxue-wasan-sangaku/SuanxueWasanSangakuCore.lean` (1,648 lines, 44 public theorems: 23 study theorems plus 21 commutative ring and bivariate normalizer theorems, zero external libraries).

- Pillar A (Seki 1683 dihedral cosets): proves `tau o sigma o tau = sigma^(-1)`, exact inversion counts `n - 1` and `(n - 1)(n - 2)/2`, and `D_n <= A_n <-> n mod 4 = 1` for all `n >= 3`, plus verified `n = 3, 4` transversals and the exact `n = 5` double-cover defect (`M5` `-42 -> -12 / 0`, singular `S5` `0 -> +8`).

- Pillar B (*Jiuzhang* *zhichu* and Qin modular reduction): proves `Z_d = F_d * B_d` with `F_d = prod_{j=0}^{d-2} p_j^(2^(d-2-j))` over any commutative ring `CR R` by induction on `d`, verifies `M4` (14 to 28 bits) and `M6` (19 to 98 bits, `det = 411640`), proves two-channel Garner CRT, certifies valuation-maximal digits `[256, 3, 5, 251, 257]`, and proves `(7 mod 8, 1 mod 12)` has no integer solution.

- Pillar C (*Sangaku* Lorentz quadrics and Carnot): proves 2D Descartes `Q_3`, 3D Soddy `Q_4`, and 4D Mobius `eta` invariance over any `CR R`, the mod-4 `{2, 2, 3, 3}` wall, parabolic `(S_0 S_1 - I)^3 = 0` and hyperbolic `(W - I)(W^2 - 34 W + I) = 0`, and Carnot flip and `n`-gon telescoping (`R = 4225`, sum `2990`).

- Pillar C (Mobius `K_4` Lee-Yang): proves universal `CR R` even collapse under `z = (1 + w)/(1 - w)` with exact discriminant `128(1 - u^2)^2(1 + 2 u^2)`, strictly positive for all rational `u = p / q` in `[0, 1)` (`Delta = 108` at `u = 1/2`).

- Supporting files: `check_axioms.lean` (44/44 public theorems), `verify_suanxue_wasan_sangaku.py` (exact `int` and `Fraction` verifier, zero floats, zero bare asserts), `README.md`, and `SHA256SUMS.txt`.

## Verification

| Check | Result |
| --- | --- |
| `lean --root=. -M 2048 -j 1 -DwarningAsError=true` | Exit 0 (0 warnings, 0 proof holes) |
| `leanchecker --fresh SuanxueWasanSangakuCore` | Exit 0 |
| `check_axioms.lean` (44/44 public theorems) | Standard Lean axioms only (`0` non-standard axioms) |
| Uncached transitive axiom audit (650 roots, 4,442 hardened nodes) | `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_suanxue_wasan_sangaku.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout across all 3 modes |
| `sha256sum -c SHA256SUMS.txt` | All files OK |

> Automated posting by agentic team with human oversight.
