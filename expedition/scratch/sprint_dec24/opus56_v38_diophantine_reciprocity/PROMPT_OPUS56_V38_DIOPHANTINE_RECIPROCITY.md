You are a frontier pure-mathematics formalizer building a landmark, 100% self-contained **Lean 4.37.1 (`Init`-only, ZERO Mathlib, ZERO external dependencies)** + exact Python bilateral verification monument for **`Foundation-0/math0`**:

**Study:** *Exact Diophantine Geometry, Continued Fractions, Pell Equations, Quadratic Reciprocity, and Gaussian/Eisenstein Prime Splitting*
**Target deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/deliverable/`
**Target final receipt:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/OPUS56_V38_REPORT.md`

---

### MANDATORY RULES (ZERO EXCEPTIONS)
1. **CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).** NEVER touch the GPU!
2. **Lean `v4.37.1` (`Init`-only):**
   - `lean/lean-toolchain` MUST be `leanprover/lean4:v4.37.1`.
   - `lean/lakefile.toml` MUST have ZERO external packages/dependencies.
   - ZERO `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, or `partial` in any theorem/proof!
   - Build MUST pass `lake build --wfail` (`0` warnings) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v DiophantineReciprocity` (`exit 0`)!
   - Generate `lean/PrintAxioms.lean` printing `#print axioms` for EVERY single public `theorem`/`lemma` in the entire project, save output to `data/lean_axioms_receipt.txt`, and confirm ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or empty `[]`) — ZERO `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`!
   - **CRITICAL:** DELETE `deliverable/lean/.lake/` completely BEFORE generating `deliverable/SHA256SUMS`!
3. **Python Exactness & CodeQL Hygiene:**
   - Exact integer/rational arithmetic ONLY (`0` floats anywhere!).
   - `0` bare `assert` statements, `0` shadowed nested loop variables, `0` `shell=True`/`pickle`/`eval`/`exec`/`yaml.load`, `0` `__pycache__`/`*.pyc`.
   - Must run identically in all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) with byte-identical stdout!
4. **Prose (`apros`) & Clean-Room Hygiene:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Write `deliverable/README.md` and `deliverable/FINDINGS.md` in clean Raz prose (`verify_apros_gate.py <file> --dupes --strict` MUST report `0` errors and `0` warnings on BOTH!).
   - ZERO `/home/` host paths, ZERO internal IDs (`OPUS56*`, `V38`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`), ZERO model/vendor/CLI/agent names, ZERO em dashes (`—`) anywhere in `deliverable/`!
   - Note: `Foundation-0/math0` ignores `*.log` in root `.gitignore`, so save all receipts/logs under `data/` with `.txt` or `.json` extensions (NOT `.log`!).

---

### FIVE UNIFIED MATHEMATICAL PILLARS (PROVE EVERYTHING FROM FIRST PRINCIPLES!)

#### Pillar 1 — Exact Continued-Fraction Convergents, `SL_2(Z)` Matrix Laws & Best Approximations (`ContinuedFractions.lean`)
- Define exact finite continued fraction recurrences $(p_n, q_n)$ and their $2\times 2$ unimodular matrix representation $\prod \begin{pmatrix} a_k & 1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} p_n & p_{n-1} \\ q_n & q_{n-1} \end{pmatrix}$.
- Prove the fundamental determinant identity $p_n q_{n-1} - p_{n-1} q_n = (-1)^{n-1}$ (for all $n \ge 0$), exact coprimality $\gcd(p_n, q_n) = 1$, strict monotonicity of denominators $q_{n+1} \ge q_n$, alternating bracket inequality around any rational $x = [a_0; a_1, \dots, a_m]$, and the exact error identity $|p_n/q_n - p_{n-1}/q_{n-1}| = 1/(q_n q_{n-1})$ (stated cleanly in exact integers over $\mathbb{Z}$!).
- Prove the **Exact Lagrange Best-Approximation & Semiconvergent Comparison Theorem** (for any rational $r/s$ strictly closer than a convergent, $s$ must clear the exact denominator barrier) AND exact periodic palindrome identities for quadratic irrationals $\sqrt{d}$!

#### Pillar 2 — Pell & Negative-Pell Group Structure, Infinite Families & Obstructions (`Pell.lean`)
- Prove the exact **Brahmagupta–Bhaskara Composition Law** on $x^2 - d y^2 = k$: $(x_1 x_2 + d y_1 y_2)^2 - d (x_1 y_2 + y_1 x_2)^2 = (x_1^2 - d y_1^2)(x_2^2 - d y_2^2)$.
- Prove exact group/monoid closure on Pell solutions ($k = 1$), exact squaring map sending negative Pell ($k = -1$) to positive Pell ($k = 1$), strict growth & infinitude of positive Pell solutions from ANY nontrivial fundamental solution $(x_1, y_1)$ with $x_1 > 1, y_1 > 0$ (for all non-square $d > 1$!).
- Prove **UNIVERSAL NEGATIVE-PELL OBSTRUCTIONS:**
  1. If $4 \mid d$, then $x^2 - d y^2 = -1$ has NO integer solution!
  2. If any prime $q \equiv 3 \pmod 4$ divides $d$, then $x^2 - d y^2 = -1$ has NO integer solution!
  3. Prove non-existence of nontrivial Pell solutions when $d = m^2$ is a perfect square!
- Certify in the Lean kernel exact fundamental solutions AND exact minimality (no smaller positive $y < y_1$ works where feasible, plus exact equation verification) for a rich showcase of $d$, including **$d \in \{2, 3, 5, 6, 7, 10, 11, 13, 14, 17, 19, 21, 29, 41, 46, 53, 61\}$** — explicitly certifying the famous giant fundamental solution for **$d = 61$**:
  - Negative Pell: $29718^2 - 61 \cdot 3805^2 = -1$
  - Positive Pell: $1766319049^2 - 61 \cdot 226153980^2 = 1$ (derived cleanly by Brahmagupta squaring from the negative-Pell witness — zero brute-force timeout!).

#### Pillar 3 — Complete `Init`-Only Proof of the Law of Quadratic Reciprocity (`QuadraticReciprocity.lean`)
- Build the complete elementary number theory foundation from scratch in `Init`-only Lean 4.37.1:
  - Prime divisibility, Euclid's lemma, Bezout / modular inverses in $(\mathbb{Z}/p\mathbb{Z})^\times$, Fermat's Little Theorem, Wilson's Theorem $(p-1)! \equiv -1 \pmod p$, and **Euler's Criterion** $a^{(p-1)/2} \equiv \left(\frac{a}{p}\right) \pmod p$ for odd primes $p$!
- Prove **Gauss's Lemma** cleanly via the sign-flip count of $\{k a \bmod p : 1 \le k \le (p-1)/2\}$.
- Prove BOTH **Supplementary Laws**:
  1. First Supplementary Law: $\left(\frac{-1}{p}\right) = (-1)^{(p-1)/2}$ (so $-1$ is a square mod $p$ iff $p \equiv 1 \pmod 4$ for odd prime $p$).
  2. Second Supplementary Law: $\left(\frac{2}{p}\right) = (-1)^{(p^2-1)/8}$ (so $2$ is a square mod $p$ iff $p \equiv \pm 1 \pmod 8$).
- Prove the **Full Law of Quadratic Reciprocity** via Eisenstein's exact lattice-point rectangle counting (clean integer bijection / sum over $1 \le k \le (p-1)/2$ of $\lfloor k q / p \rfloor$ + $\sum_{1 \le j \le (q-1)/2} \lfloor j p / q \rfloor = \frac{p-1}{2}\frac{q-1}{2}$!):
  $$\left(\frac{p}{q}\right)\left(\frac{q}{p}\right) = (-1)^{\frac{p-1}{2}\cdot\frac{q-1}{2}}$$
  for ALL distinct odd primes $p \ne q$!!
- Bonus exact bridge: connect Quadratic Reciprocity directly to **Pillar 2** (exact proof that $x^2 - d y^2 = -1$ fails whenever $q \mid d$ for prime $q \equiv 3 \pmod 4$ uses the First Supplementary Law directly!).

#### Pillar 4 — Gaussian Integers $\mathbb{Z}[i]$ & Eisenstein Integers $\mathbb{Z}[\omega]$: Exact Norms, Euclidean Division, Prime Splitting & Obstructions (`GaussianEisenstein.lean`)
- Define $\mathbb{Z}[i]$ (`a + b i`, norm $N(a,b) = a^2 + b^2$) and $\mathbb{Z}[\omega]$ (`a + b ω` with $\omega^2 + \omega + 1 = 0$, norm $N(a,b) = a^2 - ab + b^2$ or $a^2 + ab + b^2$ — state convention explicitly and consistently!).
- Prove exact ring axioms, exact norm multiplicativity $N(z w) = N(z) N(w)$ (giving Brahmagupta–Fibonacci two-square identity & Loeschian $a^2 + ab + b^2$ composition identity!), exact units (`4` Gaussian units $\pm 1, \pm i$; `6` Eisenstein units), and **explicit constructive Euclidean division with strict norm descent $N(r) < N(b)$** in BOTH $\mathbb{Z}[i]$ and $\mathbb{Z}[\omega]$!
- Prove **Fermat's Two-Square Theorem** (using Pillar 3 First Supplementary Law + Euclidean GCD in $\mathbb{Z}[i]$!):
  - Every prime $p \equiv 1 \pmod 4$ is a sum of two integer squares $p = a^2 + b^2$, and $2 = 1^2 + 1^2$.
  - **Obstruction:** No integer $n \equiv 3 \pmod 4$ is a sum of two squares, and every prime $p \equiv 3 \pmod 4$ remains irreducible in $\mathbb{Z}[i]$!
- Prove **Euler's Loeschian / Eisenstein Prime Splitting Theorem** (using Pillar 3 Quadratic Reciprocity for $\left(\frac{-3}{p}\right) = 1 \iff p \equiv 1 \pmod 3$ + Euclidean GCD in $\mathbb{Z}[\omega]$!):
  - Every prime $p \equiv 1 \pmod 3$ satisfies $p = a^2 + ab + b^2$ for integers $a, b$ (and $3 = 1^2 + 1\cdot 1 + 1^2$).
  - **Obstruction:** No integer $n \equiv 2 \pmod 3$ is of the form $a^2 + ab + b^2$, and every prime $p \equiv 2 \pmod 3$ remains irreducible in $\mathbb{Z}[\omega]$!
- Prove exact **Sum-of-Two-Squares Multiplicity & Legendrian/3-Square $4^a(8b+7)$ Obstruction** (every $n \equiv 7 \pmod 8$ is impossible as $x^2 + y^2 + z^2$, and by infinite descent $4^a(8b+7)$ is impossible as a sum of 3 squares for ALL $a, b \in \mathbb{N}$!).

#### Pillar 5 — Bilateral Exact Certificate Verifier + Random Mutant Parity Harness (`Certificates.lean` + `src/verify.py`)
- Design a clean, tagged exact integer certificate checker implemented identically in BOTH Lean 4.37.1 (`Certificates.lean`, with formal soundness theorems linking every accepted certificate back to Pillars 1–4!) AND pure stdlib integer Python (`src/verify.py`):
  - Certificate kinds:
    1. `cf_convergent` (continued-fraction quotients + claimed $(p_n, q_n)$ + unimodular determinant sign)
    2. `pell_positive` / `pell_negative` (discriminant $d$, solution $(x, y)$, composition power check)
    3. `neg_pell_obstruction` (discriminant $d$, explicit witness $4 \mid d$ OR explicit prime divisor $q \equiv 3 \pmod 4$ with primality witness!)
    4. `quadratic_reciprocity_witness` (odd primes $p, q$, Legendre symbols, Eisenstein sum parity)
    5. `gaussian_split` / `eisenstein_split` (prime $p$, exact norm factorization witness)
    6. `sum_of_squares_obstruction` (2-square mod-4 obstruction OR 3-square $4^a(8b+7)$ obstruction)
  - Exact typed fault codes for rejected/malformed certificates!
- Build a suite of `>= 60` stored certificates (accepted + tampered + malformed) in `data/certificates.json` AND run **`>= 600` random mutations** cross-checked for **100% Lean kernel == Python parity INCLUDING exact fault code** (save exact parity summary to `data/mutation_parity.json`!).

---

### PACKAGING & FINAL CHECKS
1. Run `lake build --wfail`, `lake env "$HOME/.local/bin/leanchecker" --fresh -v DiophantineReciprocity`, and `lake env lean PrintAxioms.lean > ../data/lean_axioms_receipt.txt`.
2. Run `src/verify.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout!
3. Run `verify_apros_gate.py --dupes --strict` on `deliverable/README.md` and `deliverable/FINDINGS.md` (`0/0` on both).
4. DELETE `deliverable/lean/.lake/` completely, verify `0` `__pycache__`, `0` `/home/` paths, `0` internal IDs, `0` em dashes, generate `deliverable/SHA256SUMS` and verify `sha256sum -c --status SHA256SUMS`!
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/OPUS56_V38_REPORT.md` (`<= 45` lines) with exact theorem counts, axiom audit summary, mutant parity counts, 3-mode stdout SHA-256, `SHA256SUMS` count & digest, and `apros` results!
