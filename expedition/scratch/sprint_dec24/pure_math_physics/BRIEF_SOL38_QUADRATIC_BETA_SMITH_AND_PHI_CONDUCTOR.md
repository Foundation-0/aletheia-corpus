# Package Verified Bundle: Exact Two-Smith-Factor Periodic Orbit Count for Quadratic Beta-Maps and Exact Conductor Return Penalty

## Authoritative Inputs (Read In Full First!)
1. Primary proofs (§7, lines 113–130; §12, lines 171–178):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/PROOFS.md`
2. Exact verifier scripts in the same folder:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/clocks.py`
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/core.py`
   (Inspect ONLY to verify exact conventions, algebraic definitions, and concrete test values — DO NOT copy any internal IDs, repo names, model names, or private notes into the public bundle!)
3. Mandatory external writing skill (READ BEFORE writing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Target Directory & Exact 9 Public Files
Write a completely self-contained, public-ready study bundle in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quadratic_beta_smith_and_phi_conductor_laws/`

Containing EXACTLY these 9 files (zero extra files, zero `__pycache__`, zero `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_quadratic_beta_laws.py`
4. `independent_oracle.py`
5. `mutate_quadratic_beta_laws.py`
6. `verify_bundle.py`
7. `CERTIFICATES.json`
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mathematical Content to Prove & Independently Verify (100% Exact `int` / `fractions.Fraction`, Zero Floats!)
1. **Honest Attribution and Scope (MANDATORY):**
   - Explicitly credit classical foundations: Rényi (1957) / Parry (1960) on $\beta$-expansions, Schmidt (1980) on periodic $\beta$-expansions for Pisot numbers (specifically quadratic units $\beta^2 = m\beta + 1$), Ito–Takahashi / Thurston / Praggastis Rauzy-fractal / natural-extension domains for quadratic Pisot $\beta$-maps, Smith normal form (Smith 1861), and Wall (1960) / Pisano periods for Fibonacci/Lucas sequences modulo integers.
   - Explicitly state the exact scope of both parts proved and checked here, with ZERO repo/org names or internal IDs in public prose (`README.md` and `MANUSCRIPT.md`).
2. **Part I — Complete Classification of All Periodic Quadratic States via Two Smith Factors:**
   - Fix any integer $m \ge 1$ and let $\beta > 1$ satisfy $\beta^2 = m\beta + 1$, with Galois conjugate $\bar{\beta} = -c = -1/\beta = m - \beta \in (-1, 0)$ ($c = \beta - m = 1/\beta$), and ring of integers $R = \mathbb{Z}[\beta]$.
   - For any integer denominator $q \ge 1$, consider the greedy $\beta$-map $T_\beta(x) = \beta x - \lfloor \beta x \rfloor$ on the invariant lattice $q^{-1} R \cap [0, 1)$.
   - Prove cleanly in `MANUSCRIPT.md` (and verify algebraically over exact integer coordinates $(a, b) \in \mathbb{Z}^2$ representing $(a + b\beta)/q$ using exact integer sign comparisons against $0, c, 1, -\beta, 1-\beta$ — ZERO floats!!):
     - **Natural-Extension Attractor Domain $\Omega$:** For $x \in [0, 1)$ with Galois conjugate $y = \bar{x}$, define the exact two-rectangle domain:
       $$\Omega = \big([0, c) \times (-\beta, 1)\big) \;\cup\; \big([c, 1) \times (1-\beta, 1)\big).$$
       Prove that under digit $d = \lfloor \beta x \rfloor \in \{0, 1, \dots, m\}$, the conjugate moves as $y' = -c y - d$, that the strip $[-\beta, 1]$ maps into itself and contracts distances by factor $c = 1/\beta < 1$ on every step, and that a point $x \in q^{-1}R \cap [0, 1)$ is **purely periodic** under $T_\beta$ **if and only if** $(x, \bar{x}) \in \Omega$! (Pay careful attention to boundary endpoints — check exact strict vs non-strict inequalities in `PROOFS.md` §7 and `clocks.py`!)
     - **Exact Bijection onto the Quotient Torus $q^{-1}R / R$:** Prove that every coset of $R$ in $q^{-1}R$ has a UNIQUE representative in $\Omega$: two distinct representatives differing by $a + b\beta \in R$ have conjugate difference $a - bc$, giving $|b|(\beta + c) < \beta + 2$, forcing $|b| \le 1$, and checking $b = 0$ and $|b| = 1$ explicitly rules out any duplicate!
     - **Two-Smith-Factor Fixed-Point Formula:** Write $\beta^n - 1 = a_n + b_n \beta$ ($a_n, b_n \in \mathbb{Z}$), $g_n = \gcd(a_n, b_n)$, and $D_n = |N(\beta^n - 1)| = |a_n^2 + m a_n b_n - b_n^2|$. For every $n \ge 1$, the multiplication-by-$(\beta^n - 1)$ matrix in basis $(1, \beta)$ has rows $(a_n, b_n)$ and $(b_n, a_n + m b_n)$, whose exact Smith normal form has invariant factors $g_n$ and $D_n / g_n$. Therefore the exact number of period-$n$ fixed states of $T_\beta$ on $q^{-1}R \cap [0, 1)$ is:
       $$\#\mathrm{Fix}(n, q) = \gcd(q, g_n)\,\gcd\!\left(q, \frac{D_n}{g_n}\right),$$
       while the purely rational section $q^{-1}\mathbb{Z} \cap [0, 1)$ contributes only $\gcd(q, g_n)$!
     - Verify explicitly the key witness $m=1, n=4, q=5$ (Smith factors $1, 5 \implies 5$ fixed states total vs only $1$ rational fixed state!), plus broad exhaustive exact lattice enumeration across $(m, n, q)$ grids (e.g. $m \in \{1, 2, 3, 4\}$, $n = 1..8$, $q = 1..15$, plus direct comparison with exact $T_\beta^n$ orbit-walking in integer coordinates!).
3. **Part II — Exact Conductor Return Penalty in $\mathbb{Z}[\varphi]$ (`PROOFS.md` §12):**
   - Read lines 171–178 of `PROOFS.md` and the corresponding verifier code in `clocks.py` / `core.py` IN FULL to get the exact definitions of $t$, $d$, $h$, $q$, $f$, $F_{hd}$, and the ambient return period vs conductor return period in $\mathbb{Z}[\varphi]$!
   - Prove cleanly in `MANUSCRIPT.md` why writing $t^d = A + B\varphi$ with $q \mid B$, $f \mid B$ (check exact divisibility hypotheses in `PROOFS.md` §12!), and $A \equiv 1 \pmod q$ makes a return at $d r$ occur iff $q f$ divides the $\varphi$-coefficient of $(A + B\varphi)^r$, yielding the exact conductor return period / penalty:
     $$d \cdot \frac{f}{\gcd\!\left(f,\; F_{hd}/q\right)}$$
     (Check the EXACT statement, divisibility conditions, and edge cases in `PROOFS.md` §12 and `clocks.py` — do NOT guess or alter a single hypothesis!).
   - Verify exhaustively over a wide exact grid of $(h, q, f)$ (including cases where $\gcd(f, F_{hd}/q) = 1$, partial cancellation, and full cancellation $\gcd = f$, plus exact power-iteration in $\mathbb{Z}[\varphi] / (qf)\mathbb{Z}[\varphi]$ verifying exact minimal return index!).

## Hardened Verification Engineering (Pre-Bake ALL 5 Rules + ALL Opus Audit Lessons!)
1. **Zero-Shared-Code Independent Oracle (`independent_oracle.py`):**
   - Define "primary verifier" and "independent oracle" clearly on first use in `README.md` and `MANUSCRIPT.md`.
   - Primary engine (`verify_quadratic_beta_laws.py`) uses exact quadratic-ring integer coordinates, Smith normal form invariant factors, and exact conductor divisibility; independent oracle (`independent_oracle.py`) independently enumerates all $q^2$ cosets of $q^{-1}R/R$, directly simulates exact integer $T_\beta$ orbits without relying on the Smith formula, computes kernel size directly over $(\mathbb{Z}/q\mathbb{Z})^2$ by exhaustive enumeration / Smith-independent row reduction, and independently walks the exact cyclic order in $(\mathbb{Z}/(qf)\mathbb{Z})[\varphi]$!
2. **Paired Source-Logic Mutations + Dynamic Crash Accounting (`mutate_quadratic_beta_laws.py`):**
   - At least 14 strictly paired semantic mutations (28+ total), where EVERY `(primary, oracle)` pair injects the EXACT SAME conceptual mathematical fault in both engines, ALL rejected by live mathematical checks in pure-math mode (separate from certificate-tamper refusals!).
   - Certificate-tamper suite: 14+ altered certificates rejected by BOTH engines (`UTF-8` strict, no BOM discrepancy).
   - Dynamic crash controls: ALL 6+ exception classes (`OSError`, `ValueError`, `TypeError`, `KeyError`, `IndexError`, `RuntimeError`, and if `SyntaxError` is included, inject `raise SyntaxError("control")` inside the math probe so it genuinely reaches math execution!) at BOTH math stage AND certificate stage across BOTH engines (24+ crash controls!), confirming `crash_as_kill == 0` AND verifying via a live self-check that scoring a crash as a kill reports `crash_as_kill > 0` and fails!
3. **Self-Contained Hardened `verify_bundle.py` (Zero Known Audit Pitfalls!):**
   - **NO `ast.Pow` or `pow`** anywhere in bundle Python code (use integer loops / bit shifts / repeated squaring!).
   - **Only `from fractions import Fraction`** (ban `import fractions` so re-exported `fractions.math`/`fractions.operator` cannot bypass!).
   - **Ban float parsing in `json.loads`** (pass `parse_float=reject_float` and enforce it in AST scanner + live negative control!).
   - **Ban `truediv`, `float`, `complex`, `round`, `Decimal`, `eval`, `exec`, `getattr`, `__import__`, chained float-producing `os.stat` attrs**, with live negative controls for EVERY closed bypass!
   - **NO private/internal label deny-list in public `verify_bundle.py`** (only generic hygiene: reject absolute host user-home paths and control-byte corruption!).
   - Pure-path `TMPDIR`/`TEMP`/`TMP` containment guard NEVER creating any file inside `--root`, with a live negative control verifying zero files created.
   - Unresolved-component `os.lstat` walk on root, ancestors, and all bundle files independently in ALL 4 entrypoints.
   - Clean distinct exit codes/labels (`10` `MATH-REJECT`, `11` `CERT-REJECT`, `12` `GUARD-REJECT`, `13` `TIMEOUT`), generous timeouts (`60s` child / `300s` outer) with proper kill/reap on timeout, real `-O` parity checked inside `verify_bundle.py`, binary CRLF + digest-mismatch + malformed-line manifest controls, and ZERO hardcoded constant receipt metrics!
4. **3-Mode Parity, RO Copy, `apros`, Hygiene:**
   - Exact 9 files, `PYCACHE=0`, zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names.
   - `verify_apros_gate.py --dupes --strict` == `0` failures and `0` warnings on BOTH `README.md` and `MANUSCRIPT.md`.
   - 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root . --check` AFTER final reseal: exit `0`, empty stderr, byte-identical stdout, fast runtime (target `< 15s`!).
   - Fresh `0444/0555` RO copy in `/dev/shm/ro_test_quadratic_beta` matching exact stdout SHA-256 and empty stderr, then cleaned up (`chmod -R u+w` then `rm -rf`).
   - Write concise `<= 22`-line receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QUADRATIC_BETA_CONDUCTOR_PKG_RECEIPT.md`
