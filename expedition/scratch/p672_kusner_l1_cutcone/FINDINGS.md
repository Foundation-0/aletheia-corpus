# P672 (arXiv:2612.20038 Kusner l1 Equidistant Conjecture) — Exact Sign-Pair Cut-Cone Obstruction Findings

- **Oracle:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p672_kusner_l1_cutcone/verify_p672_kusner_l1.py` (`int`/`Fraction` only, 0 floats, 0 bare asserts; `93/93` checks `all_checks_passed: true`).
- **3x `-I` Parity Receipt:** `P672_KUSNER_L1_CERT.json` bit-identical SHA-256 `fc445ef4fb74675e024f123c712845b769415ba849646c6372a3255d9edf846f` under `python3 -I -B`, `-I -O -B`, `-I -B -W error`.
- **Law-4 Honest Verdict (`U-3` threshold-lowering probe: NEGATIVE / OBSTRUCTION):**
  1. **Translation-invariance defect:** The sign-pair kernel $K(x,y)$ is NOT translation-invariant, with exact defect $\frac{1}{2}\chi_{a+b}(x)(\chi_a + \chi_b - \chi_c - \chi_d)(z)$ verified across all 256 pairs (`A1`–`A6`).
  2. **Off-diagonal degeneracy:** $K(x,y) = 0$ for $x \neq y$ in every tested affine tuple and in the independent case.
  3. **Exact $\{-1,+1\}^d$ Gram-rank ceiling:** Any $\pm 1$-valued sign-pair construction collapses $\ell_1$ distance to squared $\ell_2$ distance ($\|u-v\|_1 = \frac{1}{2}\|u-v\|_2^2$), strictly capping $N \le d + 1$ at every nesting depth ($d=2\to 3$, $d=4\to 5$, $d=6\to 7$, $d=8\to 9$; strictly worse than the cross-polytope $2d$).
  4. **Walsh simplex sharpness:** For $t = 1..5$, Walsh simplices attain $N = 2^t$, $d = 2^t - 1$ ($\lambda = 2^t$, ratio $2^t/(2^t-1) \to 1$), and ternary coordinates remain capped at $N \le 2d+1$ (cut support $\ge N-1$).
  5. **Structural takeaway:** Proves *why* exceeding Kusner's $2d$ linear bound in $\ell_1$ (as in Chalmers–Ziegler `arXiv:2612.20038` at $d = 2^{183}-1$) structurally requires **non-uniform rational cut-cone weights / multi-level coordinates** rather than pure $\pm 1$ affine sign-pair nesting.
