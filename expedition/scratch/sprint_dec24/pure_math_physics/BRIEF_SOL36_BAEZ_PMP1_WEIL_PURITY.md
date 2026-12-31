# Package Verified Bundle: Minimal Power-Trace Characterization of Weil Purity via Dual Hankel Quadratic Forms

## Authoritative Inputs (Read In Full First!)
1. Primary proof (§13, lines 179–188):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/PROOFS.md`
2. Supporting exact scripts and analyses (read ONLY to check conventions, smooth-model witnesses, and exact polynomials — DO NOT copy any internal IDs, model names, or private notes into the public bundle!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_baez_pmp1/astra_pmp1_exact.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_baez_pmp1/sanity_pmp1.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_baez_pmp1/ASTRA_BAEZ_PMP1_ANALYSIS.md`
3. Mandatory external writing skill (READ BEFORE writing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Target Directory & Exact 9 Public Files
Write a completely self-contained, public-ready study bundle for `Foundation-0/math0` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/baez_pmp1_minimal_trace_weil_purity/`

Containing EXACTLY these 9 files (zero extra files, zero `__pycache__`, zero `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_weil_purity_hankel.py`
4. `independent_oracle.py`
5. `mutate_weil_purity_hankel.py`
6. `verify_bundle.py`
7. `CERTIFICATES.json`
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mathematical Content to Prove & Independently Verify (100% Exact `int` / `fractions.Fraction`, Zero Floats!)
1. **Honest Attribution and Scope (MANDATORY):**
   - Explicitly credit classical roots: Hermite's quadratic form for real-rootedness and Hermite–Sylvester/Schur–Cohn/Chebyshev-substitution localization of roots on $[-2\sqrt{q}, 2\sqrt{q}]$ for palindromic/self-reciprocal polynomials, and John Baez's PMP1 framing of Weil polynomial purity from Frobenius traces.
   - Explicitly scope what this bundle proves and verifies: the sharp minimal trace-count theorem showing that for any monic real degree-$2g$ $q$-palindromic polynomial $P(X) = X^{2g} P(q/X)/q^g$ ($q > 0$), the first $g$ power traces $(s_1, \dots, s_g)$ sharply and uniquely determine Weil purity ($|z|=\sqrt{q}$ for all complex roots $z$ of $P$) via positive semidefiniteness of the two exact $g \times g$ rational Hankel matrices $H^{(0)}_{ij} = u_{i+j}$ and $H^{(1)}_{ij} = 4q\, u_{i+j} - u_{i+j+2}$, including exact handling of repeated roots and boundary roots $y = \pm 2\sqrt{q}$, plus exact arithmetic witnesses (finite-field genus-$g$ Weil polynomials / smooth models from `astra_pmp1_exact.py` / `sanity_pmp1.py` — regenerated from first principles, NEVER hardcoded as "regenerated" if fixed!).
2. **Exact Algebraic Reduction & Theorem Proof in `MANUSCRIPT.md`:**
   - Prove that any monic real degree-$2g$ polynomial satisfying $P(X) = X^{2g} P(q/X)/q^g$ ($q > 0$) factors uniquely as $P(X) = X^g Q(X + q/X)$ for a monic real degree-$g$ polynomial $Q(Y)$, and that all roots $z \in \mathbb{C}$ of $P$ satisfy $|z| = \sqrt{q}$ iff all roots $y \in \mathbb{C}$ of $Q$ are real and satisfy $y^2 \le 4q$ (i.e. $y \in [-2\sqrt{q}, 2\sqrt{q}]$).
   - Prove that the first $g$ power sums $s_1, \dots, s_g$ of $P$ uniquely determine the elementary symmetric polynomials $e_1, \dots, e_g$ of $P$ (Newton's identities), hence ALL coefficients of $P$ (by $q$-palindromicity $e_{2g-k} = q^{g-k} e_k$), hence all coefficients of $Q(Y)$, hence ALL power sums $u_0, u_1, \dots, u_{2g}$ of $Q$ (explicitly prove the binomial/Chebyshev relation $u_m = \sum_{j=0}^m \binom{m}{j} q^j s_{m-2j}$ or via $Q$'s Newton recurrence directly — verify BOTH formulas agree identically!).
   - Prove the Dual Hankel PSD Equivalence (including repeated roots!):
     - Let $y_1, \dots, y_r$ be the distinct roots of $Q$ with positive integer multiplicities $m_1, \dots, m_r$ ($\sum m_a = g$).
     - For any real vector $c = (c_0, \dots, c_{g-1})$ and $f(Y) = \sum_{i=0}^{g-1} c_i Y^i$:
       $c^\top H^{(0)} c = \sum_{a=1}^r m_a f(y_a)^2$ and $c^\top H^{(1)} c = \sum_{a=1}^r m_a (4q - y_a^2) f(y_a)^2$.
     - Prove ($\Rightarrow$): if all $y_a \in [-2\sqrt{q}, 2\sqrt{q}] \subset \mathbb{R}$, both forms are visibly $\ge 0$ for all $c \in \mathbb{R}^g$ (with exact rank $= r$ for $H^{(0)}$, and exact rank $= |\{a : y_a^2 < 4q\}|$ for $H^{(1)}$).
     - Prove ($\Leftarrow$): if $Q$ has a non-real conjugate pair $y_1 = \alpha + i\beta, y_2 = \alpha - i\beta$ ($\beta \ne 0$), Lagrange interpolation on the distinct roots yields a real polynomial $f$ of degree $\le r - 1 \le g - 1$ with $f(y_1) = i$, $f(y_2) = -i$, and $f(y_a) = 0$ for $a \ge 3$, giving $c^\top H^{(0)} c = m_1(-1) + m_2(-1) = -2m_1 < 0$! And if all roots are real but some $|y_1| > 2\sqrt{q}$, real Lagrange interpolation with $f(y_1) = 1$ and $f(y_a) = 0$ ($a \ge 2$) gives $c^\top H^{(1)} c = m_1(4q - y_1^2) < 0$!
     - Be 100% explicit about handling repeated roots (where $H^{(0)}$ is singular PSD, NOT strictly PD): verify exact rational PSD using exact symmetric Bunch–Kaufman / congruent diagonalization over $\mathbb{Q}$ (exact rational $P^\top H P = D$ with $2\times 2$ pivot support when diagonal is zero and off-diagonal nonzero, confirming ZERO negative eigenvalues and exact inertia `(n_pos, n_zero, n_neg)` with `n_neg == 0`!) — AND cross-check via exact Sturm / square-free GCD root-counting over $\mathbb{Q}[Y]$ in `independent_oracle.py` so the two engines use genuinely independent exact mathematical methods!
3. **Sharpness (Minimality of $g$ Traces):**
   - Prove AND explicitly construct exact rational witness pairs for every genus $g \in \{1, 2, 3, 4, 5\}$ (plus general constructive proof for all $g \ge 1$) showing that $g - 1$ power traces NEVER determine Weil purity:
     - Family A (non-real pair failure, $H^{(0)}$ indefinite): pairs sharing $(s_1, \dots, s_{g-1})$ with identical $q$, where one is Weil-pure and one fails $H^{(0)} \succeq 0$.
     - Family B (real escape $|y| > 2\sqrt{q}$ failure, $H^{(0)} \succeq 0$ but $H^{(1)}$ indefinite): pairs sharing $(s_1, \dots, s_{g-1})$ where both have all-real $Q$-roots, one inside $[-2\sqrt{q}, 2\sqrt{q}]$ and one outside!
   - Also test boundary and degenerate cases:
     - Repeated roots inside $(-2\sqrt{q}, 2\sqrt{q})$ (e.g. $Q(Y) = (Y - 1)^2 (Y + 1)$ or $(Y)^g$ — singular PSD where naive leading-principal-minor $> 0$ checks fail, proving why full inertia/congruence is essential!).
     - Boundary roots $y = \pm 2\sqrt{q}$ (i.e. $z = \pm \sqrt{q}$, e.g. $q=4$ giving $y = \pm 4$, where $H^{(1)}$ is singular PSD with rank $< r$!).
     - Smooth-model / finite-field Weil polynomial witnesses regenerated cleanly (e.g., exact rational/integer Weil polynomials for $g = 1, 2, 3, 4$, including any exact `162` smooth models from `sanity_pmp1.py` / `astra_pmp1_exact.py` if fast and self-contained to regenerate directly from first principles without external dependencies!).

## Hardened Verification Engineering (Pre-Bake ALL 5 Rules + Audit Lessons!)
1. **Zero-Shared-Code Independent Oracle (`independent_oracle.py`):**
   - Primary engine (`verify_weil_purity_hankel.py`): computes $Q$ via palindromic reduction + Newton power sums $u_m$ + exact rational congruence diagonalization (`inertia(H^(0))` and `inertia(H^(1))`, `n_neg == 0`) + checks Newton-Chebyshev power-sum identity.
   - Independent oracle (`independent_oracle.py`): independently extracts $Q$ via polynomial division / Chebyshev basis, computes $u_m$ directly from the companion matrix trace $\operatorname{Tr}(C_Q^m)$, checks PSD via exact characteristic polynomial / Descartes sign rule on $\det(\lambda I - H)$ (all roots $\ge 0$ iff coefficients alternate in sign after factoring $\lambda^k$!) AND independently verifies exact real-root count of square-free $Q_{\text{sf}}(Y)$ on $[-2\sqrt{q}, 2\sqrt{q}]$ via exact rational Sturm sequences (handling $q$ both square and non-square via $Y^2 \le 4q$ / Sturm on $Q_{\text{sf}}$ and $R(t)$ where $Q_{\text{sf}}(Y)Q_{\text{sf}}(-Y) = \tilde{Q}(Y^2)$ on $[0, 4q]$!) — ZERO shared helper modules, ZERO hardcoded answers!
2. **Paired Source-Logic Mutations + Dynamic Crash Separation (`mutate_weil_purity_hankel.py`):**
   - At least 12 paired source-logic mutations (24+ total: 12+ on primary verifier, 12+ on independent oracle), ALL verified in pure-math mode (separate from certificate-tamper refusals!), covering: palindromic reconstruction, Newton power-sum recurrence, $H^{(0)}$ entry formula, $H^{(1)}$ $4q$-shift sign/factor, PSD inertia check, repeated-root handling, boundary $y=\pm 2\sqrt{q}$ handling, sharpness pair checks, Sturm / companion-trace checks.
   - Certificate-tamper suite: 12+ tampered `CERTIFICATES.json` cases rejected by BOTH engines.
   - Dynamic `crash_as_kill` accounting: explicitly test ALL 6 exception classes (`OSError`, `ValueError`, `TypeError`, `KeyError`, `IndexError`, `RuntimeError`) at BOTH math stage AND certificate stage (12+ crash controls), confirming `crash_as_kill == 0` AND verifying via a live self-check that a crash treated as kill WOULD report `crash_as_kill > 0` and fail!
3. **Self-Contained Hardened `verify_bundle.py` (Closing ALL Known Guard Pitfalls!):**
   - Pure-path `TMPDIR`/`TEMP`/`TMP` containment guard: NEVER creates a probe file inside `--root`; validates unresolved components via `os.lstat` + resolved containment check, with a live negative control confirming rejection and zero files created inside `--root`.
   - Unresolved-component `os.lstat` symlink/path walk on root, all ancestors, and all bundle files independently in ALL 4 entrypoints (never importing guard code from `--root`!).
   - Clean exit/label separation between `MATH REJECT`, `TIMEOUT`, and `GUARD REJECT`.
   - Binary CRLF manifest rejection + exact 9-file inventory check + `8/8` SHA-256 verification.
   - Hardened allowlist AST exactness scanner closing ALL bypasses (`float`/`complex` calls, literals, type annotations, `Decimal`, `round`, `math` float funcs, `truediv` `/` outside `Fraction` constructors or disallow raw `/` entirely in favor of `Fraction(a, b)` / `//`, negative/non-int `**`, `eval`/`exec`/`getattr`/`__import__`), with live negative controls for EVERY bypass class!
4. **3-Mode Parity, RO Copy, `apros`, Hygiene:**
   - Exact 9 files, `PYCACHE=0`, zero `/home/` paths, zero internal IDs, zero model/vendor names.
   - `verify_apros_gate.py --dupes --strict` == `0` failures and `0` warnings on BOTH `README.md` and `MANUSCRIPT.md`.
   - 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with exit `0`, empty stderr, byte-identical stdout, fast runtime (target `< 15s`!), plus `0444/0555` RO copy in `/dev/shm` matching the exact stdout SHA-256, cleaned up afterward.
   - Write concise `<= 22`-line receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/BAEZ_PMP1_WEIL_PURITY_PKG_RECEIPT.md`
