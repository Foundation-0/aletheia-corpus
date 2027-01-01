# Phase-2 Lean 4.37.1 Staging (2027 Trophy PR #6): `SkewMajorityAndSignedTribonacci`

Stage a clean, self-contained, pure-`Init` Lean `4.37.1` study for `Foundation-0/math0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_coevolve/math0_pr_stage` formalizing the TWO cross-family-cleared theorems from `../astra_guillotine/ASTRA_GUILLOTINE_W2C.md` (and reusing/auditing `../astra_guillotine/verify_w2c_guillotine.py`):

## Mathematical Content to Formalize in `studies/skew-majority-signed-tribonacci/SkewMajoritySignedTribonacci.lean` (`import Init` ONLY, `0` `sorry`/`admit`/`axiom`)
1. **Part I — Skew-Majority Spin-Edge Coevolution Universal 8-Cycle (`W2C-1`):**
   - For any finite graph with real/integer skew-symmetric weights $B$ ($B_{ij} = -B_{ji}$, $B_{ii} = 0$, tie-free signed row sums), define spin update $y_i = \mathrm{sgn}((Bx)_i)$ and edge flip $C_{ij} = -B_{ij}$ if $y_i < 0 \land y_j < 0$, else $B_{ij}$.
   - Prove the exact row-wise swap identity $(C\mathbf{1}, Cy)$ vs $(B\mathbf{1}, By)$, the exact Lyapunov gain $L(C, y) - L(B, x) = \|By\|_1 + x^T B y \ge 0$ using skew-symmetry $x^T B x = 0$, the equilibrium law $\mathrm{sgn}(By) = -x$, and the exact 8-state local orbit $(x, y, u) \mapsto (y, -x, u)$ (if $y>0$) or $(y, u, -x)$ (if $y<0$) yielding the universal waveform `++-++---` and exact full period 16 iff some edge has phase gap $\pm 2 \bmod 8$, else 8!
   - Also certify the out-of-scope counterexample (circulant first row `(0, 2, -1)` fixing all `+`).
2. **Part II — Odd-Order Discontinuous Tribonacci-Branch 100%-Periodicity (`W2C-2`):**
   - For EVERY odd $d \ge 3$ ($n = d+1$ even), consider the discontinuous recurrence $x_{t+1} = s(x_t) \sum_{j=0}^{d-1} (-1)^j x_{t-j}$ (with $s(x) = +1$ if $x > 0$, $-1$ if $x \le 0$) over any linearly ordered commutative ring (or `Int`/`Rat`!).
   - Formalize the prepended zero-alternating-sum $n$-tuple $(a_0, \dots, a_{n-1})$, the cyclic piecewise-linear coordinate system $z_i = a_i - 2\max(z_{i-1}, 0)$ (existence & uniqueness whenever any $a_j \le 0$), and prove the **Exact Magnitude-Rotation Invariance Theorem**: the discontinuous step merely rotates the magnitudes $|z_i|$ cyclically while flipping ONLY the sign of $z_0$ (preserving $z_1$ identically, even at equality!).
   - Deduce **Strict Invertibility** and the **Universal 100%-Periodicity & Zero-Transient Theorem** for ALL odd $d \ge 3$ (`transient = 0`, `period <= n * 2^n`, pigeonhole on sign-annotated cyclic shifts of magnitudes!).
   - Certify the exact $d=3$ counterexamples to naive universal divisibility: newest-first `(-1, -1, -1)` has period `9` (not divisible by 4) and `(0, -1, -1)` has period `16` with non-identity linear product!

## Verification & Public-Hygiene Gates (ALL MANDATORY!)
- **MUST wrap ALL `lean`/`leanchecker` calls with `host_resource_guard.py --pool lean`, NEVER call `leanchecker --help`/`-h`!**
- Compile cleanly:
  `ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- lean -DwarningAsError=true -o /tmp/SkewMajoritySignedTribonacci.olean SkewMajoritySignedTribonacci.lean`
- Verify standalone `leanchecker --fresh` (`LEAN_PATH=/tmp`) via `host_resource_guard.py --pool lean`, and run `#print axioms` confirming `0` `sorryAx` or custom axioms!
- Copy `../astra_guillotine/verify_w2c_guillotine.py` into `studies/skew-majority-signed-tribonacci/verify_skew_tribonacci.py` (clean any internal tags/comments so leak scan = `0`!) and verify R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `0` floats, byte-identical stdout).
- Write `studies/skew-majority-signed-tribonacci/README.md` and `math0_pr_stage/PR_BODY.md` strictly following `apros`: British English, plain ASCII punctuation ONLY (no Unicode em-dashes, smart quotes, or arrows in prose), ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-*`, `Wave-*`, `W2C-*`, `N0`/`N1`/`N2`), ZERO AI vendor/model/CLI names.
- Include at the top of `PR_BODY.md`:
  `> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.`
- Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH `README.md` and `PR_BODY.md` until **`0/0` PASS**!
- Generate `studies/skew-majority-signed-tribonacci/SHA256SUMS.txt` (`3/3 OK`), run leak scan (`0` hits), and write `STAGE_RECEIPT.md` (`<=40L`) in `math0_pr_stage/`.
