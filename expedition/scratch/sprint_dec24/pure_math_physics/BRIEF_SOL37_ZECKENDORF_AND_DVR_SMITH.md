# Package Verified Bundle: Exact r-Family Carry-Free Zeckendorf Maxima and Arbitrary-Rank DVR Smith Truncated-Content Loss

## Authoritative Inputs (Read In Full First!)
1. Primary proofs (§10, lines 145–160; §11, lines 161–170):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/PROOFS.md`
2. Exact verifier script in the same folder:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/clocks.py`
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/core.py`
   (Inspect ONLY to verify exact conventions, formulas, and test cases — DO NOT copy any internal IDs, repo names, model names, or private notes into the public bundle!)
3. Mandatory external writing skill (READ BEFORE writing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Target Directory & Exact 9 Public Files
Write a completely self-contained, public-ready study bundle in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/zeckendorf_r_family_and_dvr_smith_bounds/`

Containing EXACTLY these 9 files (zero extra files, zero `__pycache__`, zero `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_zeckendorf_smith.py`
4. `independent_oracle.py`
5. `mutate_zeckendorf_smith.py`
6. `verify_bundle.py`
7. `CERTIFICATES.json`
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mathematical Content to Prove & Independently Verify (100% Exact `int` / `fractions.Fraction`, Zero Floats!)
1. **Honest Attribution and Scope (MANDATORY):**
   - Explicitly credit classical foundations: Zeckendorf's theorem (1972; Lekkerkerker 1952) on unique non-adjacent Fibonacci representations, independent sets on path graphs $P_m$ counted by Fibonacci numbers $F_{m+2}$, and Smith normal form over principal ideal domains / discrete valuation rings (Smith 1861; standard invariant-factor theory).
   - Explicitly state the exact scope of both parts proved and checked here, with ZERO repo/org names or internal IDs in public prose (`README.md` and `MANUSCRIPT.md`).
2. **Part I — $r$-Family Jointly Carry-Free Zeckendorf Size Region and Exact Maximum ($r \ge 2$):**
   - Define legal Zeckendorf words on the $n+1$ Fibonacci bit positions $F_2, F_3, \dots, F_{n+2}$ (so the full window $[0, F_{n+2})$ corresponds to independent sets on the path $P_{n+1}$ of length $n+1$, counted by $F_{n+3}$ — CHECK exact indexing in `PROOFS.md` §10 and `clocks.py`/`core.py` carefully so $F_0=0, F_1=1, F_2=1, F_3=2, \dots$ and $|S_i| \le F_{a_i+1}$ match 100% consistently!).
   - Define **jointly carry-free** for $r \ge 2$ labelled families $S_1, \dots, S_r$: every choice $(x_1, \dots, x_r) \in S_1 \times \dots \times S_r$ has pairwise disjoint supports with no adjacent active bits (so the integer sum $x_1 + \dots + x_r$ is the exact bitwise union of their Zeckendorf representations with ZERO carries and remains a legal Zeckendorf word in $[0, F_{n+2})$!).
   - Prove the **Exact Size Region Theorem** in the full window $[0, F_{n+2})$: nonempty families $(S_1, \dots, S_r)$ are jointly carry-free iff their sizes satisfy the exact region $\exists$ integers $a_i \ge 0$ with $\sum_{i=1}^r a_i = n + 1$ and $|S_i| \le F_{a_i + 1}$ (check exact boundary $a_i$ / path-compression lemma and prove BOTH necessity via touched-site disjointness + non-adjacency separation on the path AND sufficiency via contiguous block placement!).
   - Prove the **Exact Maximum Product & Sumset Theorem**: for $n + 1 \ge 2r$, all family sizes $|S_i| \ge 2$, and EVERY prefix cutoff $N$ satisfying $F_{n+1} < N \le F_{n+2}$, the maximum product $\prod_{i=1}^r |S_i|$ AND maximum sumset cardinality $|S_1 + \dots + S_r|$ equal:
     $$2^{r-1} F_{n + 4 - 2r}$$
     Prove the discrete convexity/exchange step completely: replacing any two block sizes $a, b > 2$ by $2, a+b-2$ strictly increases the Fibonacci product by $F_{a-2} F_{b-2}$ (verify exact Fibonacci identity $F_3 F_{a+b-1} - F_{a+1} F_{b+1} = F_{a-2} F_{b-2}$ or exact index convention from `PROOFS.md` §10 via d'Ocagne / addition formula!), AND prove the cutoff placement putting the $r-1$ two-site blocks at the bottom/top so every sum stays strictly $< N$ even at the sharpest cutoff $N = F_{n+1} + 1$!
   - Verify exhaustively on exact finite windows (e.g., all feasible $(n, r)$ up to small $n$ via exact enumeration / branch-and-bound / DP + explicit extremal witness constructions + sharpness controls showing failure when $N \le F_{n+1}$ or when $|S_i|=1$ is allowed!).
3. **Part II — Arbitrary-Rank DVR Smith-Exponent Truncated-Content Loss:**
   - Let $M$ be a nonsingular $r \times r$ matrix over a discrete valuation ring $(R, \pi)$ (concretely modeled over $\mathbb{Z}_{(p)}$ / exact $p$-adic valuations $v_p$ for primes $p \in \{2, 3, 5, 7\}$) with ordered Smith exponents $0 \le e_1 \le e_2 \le \dots \le e_r$.
   - Fix truncation depth $n \ge 0$ and define truncated exponents $h_i = \min(n, e_i)$ for $i = 1, \dots, r$.
   - Read the exact statement in `PROOFS.md` §11 carefully! Prove for independent / primitive column bases (or unimodular change of basis / target content drop $\delta$ — follow the EXACT theorem statement & hypotheses in `PROOFS.md` §11!) that the exact maximum achievable truncated-content loss at depth $n$ across ALL arbitrary ranks $r \ge 1$ is:
     $$\min\!\left(\delta,\; r h_r - \sum_{i=1}^r h_i\right)$$
     (Prove BOTH the universal upper bound via Smith coordinates: replacing $e_i$ by $h_i$ preserves truncated content, primitivity bounds every column's truncated content by $h_r$, and column-sum bounds yield $r h_r - \sum_{i=1}^r h_i$; AND exact attainability via explicit constructive unimodular $r \times r$ matrices $U \in \operatorname{GL}_r(\mathbb{Z})$ achieving the bound identically across ranks $r = 1, 2, 3, 4, 5, 6$ and multiple primes $p$ and depths $n$, including both regimes $\delta \le r h_r - \sum h_i$ and $\delta > r h_r - \sum h_i$!).

## Hardened Verification Engineering (Pre-Bake ALL 5 Rules + ALL Recent Audit Lessons!)
1. **Zero-Shared-Code Independent Oracle (`independent_oracle.py`):**
   - Primary engine (`verify_zeckendorf_smith.py`) and independent oracle (`independent_oracle.py`) use genuinely distinct algorithms (e.g., for Part I: dynamic programming / block-exchange + explicit carry-free sumset enumeration vs independent Zeckendorf-decoding + graph independent-set / integer-sum injectivity check; for Part II: Smith-coordinate direct construction + exact $p$-adic valuation via matrix factorizations vs independent exact $\det(U) = \pm 1$ via Bareiss/fraction-free Gaussian elimination + direct column-GCD $v_p$ computation!).
   - Define "primary verifier" and "independent oracle" clearly on first use in `README.md` and `MANUSCRIPT.md`.
2. **Paired Source-Logic Mutations + Dynamic Crash Accounting (`mutate_zeckendorf_smith.py`):**
   - At least 14 strictly paired semantic mutations (28+ total), where EVERY `(primary, oracle)` pair injects the EXACT SAME conceptual mathematical fault in both engines, ALL rejected by live mathematical checks in pure-math mode (separate from certificate-tamper refusals!).
   - Certificate-tamper suite: 14+ altered certificates rejected by BOTH engines (`UTF-8` strict, no BOM discrepancy!).
   - Dynamic crash controls: ALL 6 exception classes (`OSError`, `ValueError`, `TypeError`, `KeyError`, `IndexError`, `RuntimeError`, or 7 incl. `SyntaxError` via runtime `raise SyntaxError("control")` inside the math function so it genuinely reaches math execution!) at BOTH math stage AND certificate stage across BOTH engines (24+ crash controls!), confirming `crash_as_kill == 0` AND verifying via a live self-check that scoring a crash as a kill reports `crash_as_kill > 0` and fails!
3. **Self-Contained Hardened `verify_bundle.py` (Zero Known Audit Pitfalls!):**
   - **NO `ast.Pow` or `pow`** anywhere in bundle Python code (use integer shifts `1 << k`, repeated integer multiplication helpers, etc.)!
   - **Only `from fractions import Fraction`** (ban `import fractions` so re-exported `fractions.math`/`fractions.operator` cannot bypass!).
   - **Ban float parsing in `json.loads`** (pass `parse_float=reject_float` and enforce it in AST scanner + live negative control!).
   - **Ban `truediv`, `float`, `complex`, `round`, `Decimal`, `eval`, `exec`, `getattr`, `__import__`, chained float-producing `os.stat` attrs**, with live negative controls for EVERY closed bypass!
   - **NO private/internal label deny-list in public `verify_bundle.py`** (only generic hygiene: reject absolute host user-home paths and non-ASCII/control-byte corruption where appropriate!).
   - Pure-path `TMPDIR`/`TEMP`/`TMP` containment guard NEVER creating any file inside `--root`, with a live negative control verifying zero files created.
   - Unresolved-component `os.lstat` walk on root, ancestors, and all bundle files independently in ALL 4 entrypoints.
   - Clean distinct exit codes/labels (`10` `MATH-REJECT`, `11` `CERT-REJECT`, `12` `GUARD-REJECT`, `13` `TIMEOUT`), generous timeouts (`60s` child / `300s` outer) with proper kill/reap on timeout, real `-O` parity checked inside `verify_bundle.py`, binary CRLF + digest-mismatch + malformed-line manifest controls, and ZERO hardcoded constant receipt metrics (all measured dynamically!).
4. **3-Mode Parity, RO Copy, `apros`, Hygiene:**
   - Exact 9 files, `PYCACHE=0`, zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names.
   - `verify_apros_gate.py --dupes --strict` == `0` failures and `0` warnings on BOTH `README.md` and `MANUSCRIPT.md`.
   - 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root . --check` AFTER final reseal: exit `0`, empty stderr, byte-identical stdout, fast runtime (target `< 15s`!).
   - Fresh `0444/0555` RO copy in `/dev/shm/ro_test_zeckendorf_smith` matching exact stdout SHA-256 and empty stderr, then cleaned up (`chmod -R u+w` then `rm -rf`).
   - Write concise `<= 22`-line receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ZECKENDORF_SMITH_PKG_RECEIPT.md`
