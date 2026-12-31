# Package Verified Bundle: Exact 2-Adic Valuation and Non-Vanishing Beyond Parity for Krawtchouk Polynomial Coefficients

## Authoritative Inputs (Read In Full First!)
1. Primary proof (§5, lines 89–102):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/PROOFS.md`
2. Exact verifier script in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/`
   (Inspect all files in `astra93_fallback_batch3/` that verify §5, AND check `play2_open_frontier/opus56_krawtchouk_zero` if present under `$HOME/Projects/expedition/scratch/sprint_dec24/` ONLY to verify exact Krawtchouk convention `coeff A B k` = coefficient of `x^k` in `(1-x)^A (1+x)^B` and the offset-7 zero examples — DO NOT copy any internal IDs, Lean paths, or private notes into the public bundle!)
3. Mandatory external writing skill (READ BEFORE WRITING `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory & Exact 9 Public Files
Write a completely self-contained, public-ready study bundle for `Foundation-0/math0` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/krawtchouk_zeros_exact_2adic_valuation/`

Containing EXACTLY these 9 files (zero extra files, zero `__pycache__`, zero `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_krawtchouk_2adic.py`
4. `independent_oracle.py`
5. `mutate_krawtchouk_2adic.py`
6. `verify_bundle.py`
7. `CERTIFICATES.json`
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mathematical Content to Prove & Independently Verify (100% Exact Arithmetic, Zero Floats!)
Define explicitly: for integers $A, B \ge 0$ and $n = A + B$, the binary Krawtchouk coefficient $K(A, B, k) = [x^k](1-x)^A (1+x)^B = \sum_{j=0}^{k} (-1)^j \binom{A}{j}\binom{B}{k-j}$.
Prove completely in `MANUSCRIPT.md` and independently verify over exact `int` / `fractions.Fraction`:
1. **Main Exact 2-Adic Valuation Theorem (All $r \ge 1$, Beyond Parity):**
   - Let $n = A + B$, $r = v_2(n) \ge 1$, and $1 \le A \le k \le n$ with $A < 2^r$. Suppose at least one of $A, k$ is odd, and let $\delta = 1 + v_2(A) + v_2(k) - r$.
   - Prove that whenever $\delta \ne 0$:
     $$v_2(K(A, B, k)) = v_2\!\binom{n}{k} + \min(0, \delta)$$
     and in particular $K(A, B, k) \ne 0$ (strictly nonzero, ruling out integral Krawtchouk zeros across the entire infinite 2-adic parameter family!).
   - Prove every step cleanly via the binomial expansion $(1+x)^n (1 - \frac{2x}{1+x})^A$, dividing by $\binom{n}{k}$ to obtain normalized terms $T_j = (-2)^j \frac{\binom{A}{j}\binom{k}{j}}{\binom{n}{j}}$:
     - $v_2(T_0) = 0$, $v_2(T_1) = \delta$,
     - For every $j \ge 2$ with $T_j \ne 0$:
       $$v_2(T_j) - v_2(T_1) = j - 1 - v_2(j) + v_2\!\binom{A-1}{j-1} + v_2\!\binom{k-1}{j-1} - v_2\!\binom{n-1}{j-1}.$$
     - Since $2^r \mid n$, $n - 1$ ends in $r$ trailing binary `1`-bits, so by Kummer's theorem $\binom{n-1}{j-1}$ is odd for every $1 \le j \le A < 2^r$ ($v_2(\binom{n-1}{j-1}) = 0$)!
     - For $j = 2$: $j - 1 - v_2(j) = 0$, and because at least one of $A, k$ is odd, at least one of $A-1, k-1$ is even, so $\binom{A-1}{1}\binom{k-1}{1} = (A-1)(k-1)$ is even ($v_2 \ge 1$), giving $v_2(T_2) \ge v_2(T_1) + 1$!
     - For $j \ge 3$: $j - 1 > v_2(j)$ strictly (proved for all integers $j \ge 3$: $2^{v_2(j)} \le j$, and for $j \ge 3$, $v_2(j) \le j - 2$), giving $v_2(T_j) \ge v_2(T_1) + 1$!
     - Hence $\min_{j \ge 0} v_2(T_j) = \min(0, \delta)$ is UNIQUELY attained (at $j=0$ when $\delta > 0$, at $j=1$ when $\delta < 0$), proving the exact valuation formula and strict non-vanishing!
2. **Power-of-Two Specialization & Immediate Corollary:**
   - When $n = 2^r$ (and $1 \le A \le k < 2^r$, at least one of $A, k$ odd), show exact region where $\delta = 1 + v_2(A) + v_2(k) - r \ne 0$, and analyze the exact boundary $\delta = 0$ (where $v_2(T_0) = v_2(T_1) = 0$ can cancel — exhibit exact $\delta = 0$ examples including both zero and nonzero cases if they exist, e.g., check $n = 2^r$ and general $n$!).
3. **Sharpness, Boundary Controls & Exact Integer Zero Witnesses:**
   - Exhaustively verify the exact theorem across a wide finite box of $(n, A, k)$ (e.g., all $n \le 64$ with $r = v_2(n) \ge 1$, plus large power-of-two/high-$r$ witnesses up to $n = 256$ or $512$) confirming `0` counterexamples and exact equality $v_2(K(A,B,k)) = v_2(\binom{n}{k}) + \min(0, \delta)$ on EVERY qualifying triple!
   - Explicitly test and display necessity of EVERY hypothesis:
     (a) What happens when BOTH $A$ and $k$ are even (the `both-even` tie at $j=1,2$: exhibit explicit triples where $v_2(T_2) = v_2(T_1)$ and the formula breaks or zeros occur!),
     (b) What happens when $\delta = 0$ (the $j=0,1$ tie: exhibit explicit triples where $v_2(K) > v_2(\binom{n}{k})$, including exact zeros such as $K(2,2,2)$ or odd-$A$ zero if any, e.g., check exact zeros!),
     (c) What happens when $A \ge 2^r$ (where Kummer's oddness of $\binom{n-1}{j-1}$ fails!),
     (d) Verify explicit nontrivial integral Krawtchouk zeros (including any offset-7 / classic zeros from `PROOFS.md` §5, e.g., check `K(A,B,k) = 0` directly in exact integer arithmetic!) and verify that EVERY genuine zero violates at least one hypothesis of the theorem!
   - State scope honestly: clearly note what remains open (the both-even tie and $\delta = 0$ cancellation locus).

## Hardened Engineering & Verification Requirements (Pre-Bake ALL 5 Audit Rules!)
1. **Zero-Shared-Code Independent Oracle (`independent_oracle.py`):**
   - `independent_oracle.py` MUST NOT import from `verify_krawtchouk_2adic.py` or share any helper implementation!
   - Primary (`verify_krawtchouk_2adic.py`) computes $K(A,B,k)$ via exact alternating binomial convolution $\sum_j (-1)^j \binom{A}{j}\binom{B}{k-j}$ and verifies the Kummer/normalized-term valuation inequalities term by term.
   - Independent oracle (`independent_oracle.py`) computes $K(A,B,k)$ via **independent polynomial multiplication** of $(1-x)^A(1+x)^B$ (or the 3-term Krawtchouk recurrence $k K_k = (n-2A) K_{k-1} - (n-k+2) K_{k-2}$!) and independently verifies $v_2(K(A,B,k))$ via bit-count / Legendre's formula $v_2(m!) = m - s_2(m)$ without sharing a single helper function!
2. **Paired Mutation & Crash-Control Suite (`mutate_krawtchouk_2adic.py`):**
   - Run ALL source-logic mutations in **pure-math mode** (so mutants are killed by LIVE mathematical checks, NOT SHA-256 or certificate comparison!).
   - Pair `>= 24` semantic source-logic mutations across BOTH `verify_krawtchouk_2adic.py` and `independent_oracle.py` (real mathematical logic mutations only — NO literal-arithmetic-only toy mutants!). `100%` kill rate, zero survivors!
   - Separate `>= 12` tampered `CERTIFICATES.json` cases refused by BOTH primary and oracle independently (with per-engine rejection reasons checked!).
   - Dedicated `>= 12` crash controls (`OSError`, `SyntaxError`, `NameError`, `TypeError`, `ZeroDivisionError`, `ImportError` across BOTH primary and oracle + certificate-stage crash separation), with `crash_as_kill` genuinely measured dynamically (NEVER a hardcoded constant!) and equal to `0`!
3. **Path, Symlink, TMPDIR, Manifest & Hardened AST Exactness Guards (ALL 4 Entrypoints!):**
   - Walk and `os.lstat` EVERY path component of the absolute, unresolved path BEFORE `.resolve()` in ALL 4 entrypoints (`verify_krawtchouk_2adic.py`, `independent_oracle.py`, `mutate_krawtchouk_2adic.py`, `verify_bundle.py`).
   - Validate `TMPDIR`/`TEMP`/`TMP` purely via unresolved + resolved containment checks WITHOUT writing a single byte inside `--root` even briefly!
   - Read `SHA256SUMS.txt` in binary mode (`rb`), rejecting CRLF (`\r\n`), duplicates, missing/extra files; enforce exact 8-entry coverage.
   - Hardened AST exactness scanner over ALL 4 `.py` files: strictly reject `float`, `complex`, `Float` literals, `eval`, `exec`, `compile`, `getattr`, `setattr`, `__import__`, `importlib`, `builtins`, `vars`, `globals`, `locals`, `__float__`, `numpy`, `scipy`, `sympy`, `decimal`, `statistics`, and ANY `math.*` outside exact integer ops (`isqrt`, `gcd`, `lcm`, `comb`, `perm`, `factorial`), including aliased imports!
   - Include live negative controls testing: symlinked `--root`, **symlinked parent directory component**, symlinked bundle file, `TMPDIR`-inside-root, CRLF manifest, and AST violations (float literal, `eval`, aliased `math.sqrt`, `getattr`).
   - Set coverage assertion floors in `verify_bundle.py` equal to the ACTUAL exact counts!
4. **3-Mode Parity, RO Copy, `apros 0/0`, Zero Leaks:**
   - Run and verify:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/kraw_m1.out 2> /dev/shm/kraw_m1.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/kraw_m2.out 2> /dev/shm/kraw_m2.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/kraw_m3.out 2> /dev/shm/kraw_m3.err`
     - ALL 3 exit `0`, BYTE-IDENTICAL stdout SHA-256, EMPTY stderr, `sha256sum -c SHA256SUMS.txt` `8/8` OK! Remove `/dev/shm/kraw_m*.{out,err}`.
   - Test read-only execution (`cp -a` to `/dev/shm/kraw_ro_test`, `chmod 0444` files, `chmod 0555` dir, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/kraw_ro_test/verify_bundle.py --check`, verify exit `0` + identical stdout digest + empty stderr, then `chmod -R u+w && rm -rf /dev/shm/kraw_ro_test`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Zero `/home/` paths, zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `EXP-Q`, `R4`, `CS-`, `KG-`, `P0`/`P1`/`P2`), zero em/en dashes (`—`/`–`) or spaced `--` in prose, `PYCACHE=0`!
   - Target `< 20s` per `--check` run!

## Receipt Requirement
Write a concise `<= 22`-line receipt (exact theorem & finite verification box counts, necessity/zero witnesses, mutant/tamper/crash/guard counts, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/KRAWTCHOUK_2ADIC_PKG_RECEIPT.md`
