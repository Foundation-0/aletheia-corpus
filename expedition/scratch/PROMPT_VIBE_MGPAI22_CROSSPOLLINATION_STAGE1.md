You are an exact-number-theory and discrete-geometry researcher building a Stage-1 exact-$\mathbb{Z}/\mathbb{Q}$ cross-pollination & independent verification study bridging `mgpai22/math` (`hexagon-forms`, `gori-six`, `groemer-disks`) with exact lattice/Gram/Pfaffian operators.

### Strict Hygiene Constraints
- Pure Python stdlib ONLY (`fractions.Fraction`, `math`, `json`, `hashlib` — ZERO external libraries, ZERO floats, ZERO bare `assert` statements).
- Do NOT modify any files inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal` (read-only portal reference!).
- Create ALL deliverables inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_crosspollination_stage1/`.
- ZERO internal project IDs (`HWI-*`, `LPI-*`, `EXP-*`, `SOP-*`, `CS-*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/vendor names inside generated code/JSON/Markdown deliverables.

### Scientific & Cross-Pollination Objectives
Inspect the exact definitions in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/hexagon-forms/` (`hexagon.py`, `lean/HexagonForms.lean`, `REVIEW.md`) and `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/gori-six/` (`checks/certificate.py`, `lean/GoriSix.lean`, `REVIEW.md`), then build an **independent zero-shared-code exact-$\mathbb{Z}/\mathbb{Q}$ verifier & extension probe** (`verify_mgpai22_crosspollination.py`) proving and testing FOUR concrete mathematical bridges:

1. **Exact Constructive Dickson Seed & Local-Obstruction Tomography for `hexagon-forms` ($x^2 + 3 y^2 + 3 z^2 = D$):**
   - For EVERY positive integer $D \le 2000$ with $D \equiv 0, 3 \pmod 4$ and $9 \nmid D$:
     * Determine by exact integer enumeration whether $D$ is represented by $x^2 + 3 y^2 + 3 z^2$, and record the minimal exact triple $(x, y, z)$.
     * Verify whether ANY admissible $D \le 2000$ fails to be represented (testing Dickson's theorem empirically over all admissible $D \le 2000$, AND explicitly testing the excluded residues $D \equiv 2 \pmod 3$, $9 \mid D$, and $D \equiv 1, 2 \pmod 4$ to confirm exact sharpness of the local obstructions at $p = 2, 3$!).
     * Test **primitive representation** ($\gcd(x, y, z) = 1$) vs **imprimitive seed**: identify the exact set of admissible $D \le 2000$ where $D = x^2 + 3y^2 + 3z^2$ has NO primitive diagonal solution yet has an imprimitive one (and verify that `mgpai22`'s `Lift` step still produces a primitive quaternion seed!).
   - Verify the **Plücker 6-minor relation** and exact **norm-gcd preservation** (`gcd(A, B, C) == gcd(target)`) independently across all admissible $D \le 200$ using pure integer quaternion algebra on $\langle 1, \eta, i, i\eta \rangle$ (`η² = -3`, `i² = -1`, `iη = -ηi`) with ZERO shared code from `hexagon.py`!
   - Independently verify the exact **Hurwitz class-number mass identity** (`weight(D) * |All(D)| = 6 * H(D)`) for ALL admissible $D \le 120$ using exact reduced binary quadratic forms (`|B| <= A <= C`, `B^2 - 4AC = -D`, with exact automorphism counts `2, 4, 6`).

2. **Exact-$\mathbb{Q}$ Pfaffian $\leftrightarrow$ Gram/Cayley–Menger Identity for `gori-six`:**
   - Formally verify in exact-$\mathbb{Z}/\mathbb{Q}$ the algebraic identity $\det(Q) = \mathrm{Pf}(Q)^2$ for general rational $6 \times 6$ skew-symmetric matrices $Q$ (across exact integer test families including Gori's three $2 \times 2$-block normal form and arbitrary non-block skew perturbations), AND verify the sign-reversal law under coordinate permutations $\mathrm{Pf}(P Q P^\top) = \det(P) \mathrm{Pf}(Q)$!
   - Independently re-verify a deterministic sample of `gori-six`'s exact base-8 polynomial certificates (or its exact 6-weight normal-coordinate inequality in `GoriSix.lean`) in pure-stdlib `Fraction` arithmetic, plus test exact **matched-null / mutant perturbations** (violating the skew symmetry or sign hypothesis) to verify tightness of the normal-coordinate bound!

3. **Exact-$\mathbb{Q}(\sqrt{3})$ Algebraic Arithmetic for `groemer-disks` Sharp Universal Radius $R = (1 + \sqrt{3})/2$ and Lattice Limit $G = \sqrt{3}/(2(1 + \sqrt{3} - \sqrt{7}))$:**
   - Implement exact field arithmetic in $\mathbb{Q}(\sqrt{3})$ (pairs $(a, b) \in \mathbb{Q}^2$ representing $a + b\sqrt{3}$, exact sign decision without floats via rationalized norm inequalities!) and $\mathbb{Q}(\sqrt{3}, \sqrt{7})$.
   - Verify in exact algebraic arithmetic (ZERO floats!):
     * $R = (1 + \sqrt{3})/2$ satisfies the exact minimal polynomial $4 R^2 - 4 R - 2 = 0$, $R^2 = 1 + \sqrt{3}/2$, and exact strict ordering $1366/1000 < R < 1367/1000$ (`1.366025... < 1.37`).
     * The `groemer-disks/lattice` sharp threshold $G = \sqrt{3}/(2(1 + \sqrt{3} - \sqrt{7}))$: compute its exact rationalized representation in $\mathbb{Q}(\sqrt{3}, \sqrt{7})$ and its exact minimal quartic polynomial over $\mathbb{Z}$!
     * Verify exact angular-defect / perimeter formulas for $n = 1..19$ (and the proposed $n = 121$ Groemer value $74 + 203\sqrt{3} + \pi$ algebraic part $74 + 203\sqrt{3}$ vs hexagonal shell count $3k^2 + 3k + 1$ at $k=6 \implies 127$ vs $121 = 127 - 6$, exact corner removal!).

4. **Concrete Contribution Assessment (`CONTRIBUTION_CANDIDATES.md`):**
   - Based on exact empirical findings from Parts 1–3, write a short, brutally honest assessment (`<=60` lines) of which single contribution to `mgpai22/math` is genuinely **non-redundant, verifiable, and high-value** (checking carefully against `PROGRESS.md` and `REVIEW.md` so we NEVER duplicate anything already solved in `mgpai22/math`!).

### Deliverables
Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_crosspollination_stage1/`:
1. `verify_mgpai22_crosspollination.py` (pure stdlib, ZERO floats, ZERO bare `assert`, outputs `MGPAI22_CROSSPOLLINATION_CERT.json` with deterministic `cert_sha256`).
2. `MGPAI22_CROSSPOLLINATION_CERT.json`
3. `CONTRIBUTION_CANDIDATES.md`
4. Run 3x parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) and confirm identical `cert_sha256` and `failures=0`.
5. Run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_crosspollination_stage1 --safety-scan` and confirm PASS (`0` violations).
6. Write concise key=value receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_crosspollination_stage1_receipt.txt`:
   - `TOTAL_CHECKS=<int>`
   - `FAILURES=<int>`
   - `CERT_SHA256=<hex>`
   - `DICKSON_ADMISSIBLE_TESTED=<int>`
   - `DICKSON_COUNTEREXAMPLES=<int>`
   - `DICKSON_IMPRIMITIVE_ONLY_COUNT=<int>`
   - `HURWITZ_MASS_D_MAX=<int>`
   - `PFAFFIAN_GRAM_IDENTITY=PASS`
   - `GROEMER_QSQRT3_EXACT=PASS`
   - `BEST_PR_TARGET=<one crisp sentence>`
   - `PY_3X_PARITY=PASS`
   - `AUDIT_CHECK=PASS`
