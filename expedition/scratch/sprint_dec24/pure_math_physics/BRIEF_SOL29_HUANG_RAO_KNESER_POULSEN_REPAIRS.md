# SOL-29 · Package Exact-Arithmetic Repairs & Counterexamples for Huang–Rao Triple Thresholds and Kneser–Poulsen Geometry (`Foundation-0/math0`)

## Primary Sources (Read In Full Before Writing Anything)
1. Exact mathematical findings, repairs, counterexamples, and source paths (Sections 11 and 12, lines 207-226):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md`
2. Exact reference scripts, transcripts & source drafts located in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/`
   (and follow any exact source directory paths cited inside Sections 11 and 12 of `ASTRA94_BATCH4_FULL_REPORT.md` read-only so every theorem, counterexample, and polynomial identity is 100% faithful — keep this new bundle 100% self-contained with zero internal tracking IDs!)
3. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/huang_rao_and_kneser_poulsen_repairs/`

## Mathematical Scope (Self-Contained, Rigorous, Exact Arithmetic ONLY!)
Package, prove in full analytic + algebraic detail, and independently verify in exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY — ZERO `float` anywhere!):
1. **Part I — Repair of the 3-Uniform Intersecting-Family Threshold Proof (Without Saturation):**
   - **Explicit False-Inference Counterexample:** Exhibit the exact 4-point complete 3-uniform family $\binom{[4]}{3}$ (all 4 triples on 4 points): every 3 triples share a common vertex, yet the full family has empty intersection (covering number $\tau = 2$), refuting the faulty Lemma 1 inference cleanly!
   - **Repaired Lemma 1 & Complete Threshold Proof Without Saturation:** Prove cleanly in full combinatorial detail (and verify exhaustively in exact integer arithmetic on small $n$ cases, e.g., $n = 4, 5, 6, 7, \dots$, plus all extremal star/2-cover/3-cover regimes!):
     - Case $\tau = 1$ (common point): yields the exact star bound $\binom{n-1}{2}$.
     - Case $\tau \ge 3$: for any vertex $y$, the triples avoiding $y$ have empty intersection and every pair intersects (verify the exact Hilton–Milner / Frankl / degree-sum bound carefully without assuming saturation!).
     - Case $\tau = 2$ with two-cover $\{x, y\}$ (neither point common): decompose into triples containing $\{x,y\}$ and the nonempty cross-intersecting residual pair families $A$ (triples containing $x$ but not $y$) and $B$ (triples containing $y$ but not $x$), deriving the exact sharp upper bound cleanly with zero unproved saturation assumption!
   - Check EVERY boundary value of $n$ (especially small $n = 3, 4, 5, 6, 7$) and state the exact valid range of $n$ honestly!
2. **Part II — Kneser–Poulsen Explicit Counterexamples & Exact Algebraic Identity:**
   - **Counterexample to the `C1` Converse (in $d = 3$):** Five initial centers $p_i = i e_1$ ($0 \le i \le 4$) vs. five final centers $q_0 = (0,0,0)$, $q_1 = (4,0,0)$, $q_2 = (0,4,0)$, $q_3 = (0,0,4)$, $q_4 = (4,4,4)$:
     - Prove in exact integer arithmetic that EVERY single pairwise squared distance strictly increases ($\|q_i - q_j\|^2 > \|p_i - p_j\|^2$ for all $0 \le i < j \le 4$, computing all 10 exact pairs!).
     - Verify the exact structural obstruction showing why the `C1` converse claim fails (read Section 12 and its cited draft carefully to match the exact statement of `C1` and verify every coordinate/distance/volume/sign!).
   - **Counterexample to the Lemma 3.4 Radial-Pushforward Density Claim:** Centers $\pm e_1$ with squared radii $r^2 = 2$ in the $d = 3, D = 7$ lift: prove algebraically why the separating wall has singular measure / non-existence of a continuous density (exact quadratic equation of the wall, normal / Jacobian vanishing or flat-hyperplane support!).
   - **Exact Ownership Polynomial Cyclic-Sum Identity & Barycentric Nondegeneracy Guard:** Prove and verify in exact symbolic/rational polynomial arithmetic (coefficient-by-coefficient over $\mathbb{Z}$/$\mathbb{Q}$) the cyclic sum of the ownership polynomial from Section 12, AND explicitly verify why the barycentric interpretation requires a nondegenerate triangle (exhibiting an explicit collinear degenerate counterexample where barycentric coordinates fail!).

## Mandatory Verification Architecture & Hygiene Standards (ALL 5 Hardened Rules!)
Build 9 clean public files (NO internal tracking names like `sol29`, `astra94`, `opus55`, `opus58`, `r4`, `lpi` in filenames, code, or prose!):
1. `README.md` — concise, factual overview in Raz's prose (`apros`, zero em/en dashes, zero spaced `--`, zero internal IDs, zero model/CLI names, zero `/home/` paths).
2. `MANUSCRIPT.md` — full self-contained mathematical exposition with exact definitions, theorem/counterexample statements, complete proofs (both Part I and Part II), explicit tables of all 10 squared-distance pairs, exhaustive small-$n$ verification counts, exact polynomial coefficients, and honest scope/prior-art notes (Erdős–Ko–Rado, Hilton–Milner, Bezdek–Connelly / Kneser–Poulsen).
3. `verify_repairs.py` — independent primary exact-arithmetic verifier (`int`, `fractions.Fraction`, `math.isqrt` ONLY), with `--pure-math` mode (skips stored-digest/probe checks so source mutants MUST die via live mathematical rejection!).
4. `independent_oracle.py` — ZERO-shared-code independent oracle re-verifying Part I (independent exhaustive/combinatorial check + exact inequality verification) and Part II (independent exact integer distance/determinant/polynomial coefficient expansion & wall-support check), cross-checking `CERTIFICATES.json`.
5. `mutate_repairs.py` — adversarial mutation & crash-control harness:
   - `semantic_mutants`: `>= 28` paired source-logic mutations (half targeting primary, half targeting oracle — e.g., altering the 4-triple family, weakening the 2-cover cross-intersecting bound, perturbing one of the 5 `C1` final points to break strict distance increase, changing $r^2=2$ in the Lemma 3.4 wall, corrupting an ownership polynomial coefficient, allowing collinear triangles, etc.) — EVERY mutant MUST die via live mathematical rejection in `--pure-math` / oracle math mode (NOT stored-digest diffs!), verified in BOTH engines.
   - `certificate_mutants`: `>= 10` certificate tampering cases refused cleanly by BOTH engines, strictly separated from `semantic_mutants`.
   - `crash_controls`: `OSError` plus 5 distinct exception classes (`ValueError`, `KeyError`, `ZeroDivisionError`, `TypeError`, `RuntimeError`) — `>= 12` injections inside active guarded mathematical code, confirming `crash_as_kill == 0`!
   - AST exactness scan rejecting `float`, `float()`, `int / int`, `int ** negative`, `math.sqrt`, `math.cos`, `math.sin`, `math.exp`, `math.log`, `decimal`, `numpy`, `scipy`, `eval`, `getattr`, `exec`/`compile` outside mutator, plus built-in self-test controls!
6. `verify_bundle.py` — master CLI (`--write` / `--check`, `--root`), enforcing:
   - `os.lstat` symlinked `--root` (and parent path components!) rejection BEFORE `.resolve()` in ALL entrypoints.
   - `TMPDIR`-inside-root refusal, unlisted files/dirs and listed/unlisted dangling symlink refusal, binary `read_bytes` CRLF manifest & payload rejection.
   - Python >= 3.10 and POSIX guard, clean exit codes, zero internal tracking-prefix lists embedded inside public `.py` files!
7. `CERTIFICATES.json` — compact exact integer/rational certificates (counterexample witnesses, small-$n$ exhaustive summaries, polynomial coefficients, zero floats).
8. `BUNDLE_RECEIPT.json` — deterministic summary receipt generated by `--write` and strictly verified by `--check`.
9. `SHA256SUMS.txt` — exact SHA-256 of the other 8 files (`sha256sum -c SHA256SUMS.txt` -> `8/8 OK`).

## Mandatory Final Checks (Run ALL Before Writing Receipt)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check`
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check`
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check`
  -> ALL 3 modes MUST exit `0` with identical stdout SHA-256, empty stderr, and unchanged files!
- Test read-only copy (`chmod 0444` files, `0555` dir in `/dev/shm`), confirm `--check` passes with absolute and relative `--root`, then delete the temporary copy!
- `sha256sum -c SHA256SUMS.txt` (`8/8 OK`).
- `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST exit `0` with `0` failures and `0` warnings!
- Confirm zero `/home/` paths and zero internal tracking IDs in ALL 9 files.

Write a concise `<= 22`-line verification receipt (file inventory, Part I & Part II verified findings, mutant/cert/crash counts, 3-mode stdout SHA-256, `8/8` SHA, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HUANG_RAO_KNESER_POULSEN_PKG_RECEIPT.md`
