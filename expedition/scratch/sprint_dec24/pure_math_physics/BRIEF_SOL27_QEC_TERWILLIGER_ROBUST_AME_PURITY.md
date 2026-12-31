# SOL-27 · Package Exact Quantitative AME Marginal-Impurity Exclusion Bounds (`QEC Terwilliger` 28 Swap Contradictions) for `Foundation-0/math0`

## Primary Sources (Read In Full Before Writing Anything)
1. Exact derivation, formula, rank-three signed-projector control, and replay script reference (Section 7, lines 150-165):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/ASTRA95_BATCH5_FULL_REPORT.md`
2. Exact reference scripts & replay JSON/data in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/`
3. Companion shipped QEC Terwilliger receipt & baseline context (read-only lookup to ensure exact faithfulness to the 28 swap contradictions and parameter conventions — keep this new bundle 100% self-contained with zero internal tracking IDs!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QEC_TERWILLIGER_SHIP_AND_HF_RECEIPT.md`
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_terwilliger_robust_ame_purity_gaps/`

## Mathematical Scope (Self-Contained, Rigorous, Exact Arithmetic ONLY!)
Package, prove in full analytic + algebraic detail, and independently verify in exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY — ZERO `float` anywhere!):
1. **Part I — Quantitative Robust AME Exclusion Theorem (All 28 Swap-Contradiction Parameter Triples $(n, D, t)$):**
   - Derive from first principles the exact shadow / Rains / Krawtchouk swap-polynomial identity for an $n$-qudit pure quantum state of local dimension $D$, relating the shadow coefficients $S_j$ (and reduced-state purities $\operatorname{Tr}(\rho_I^2)$ / excess impurities $r_j$ relative to maximal mixing!) to the signed degree-$t$ / swap polynomial coefficients $c_j$ and slack $s < 0$.
   - Prove rigorously that whenever an exact swap certificate gives $s < 0$ for an assumed $\operatorname{AME}(n, D)$ state (with $k = \lfloor n/2 \rfloor$), ANY pure $n$-qudit state of local dimension $D$ must satisfy the exact quantitative marginal-impurity lower bound:
     $$\max_{1 \le j < n} r_j \ge \frac{-s}{D^{\lfloor n/2 \rfloor} \sum_{j=1}^{n-1} \max(c_j, 0)}$$
     (making the exact definition of $r_j$, $c_j$, $s$, and normalization 100% crystal-clear, verified term-by-term with zero ambiguity, matching all 28 cases in `astra95_opus55_batch5`!).
   - Verify live in exact rational arithmetic ALL 28 swap contradictions (including explicitly highlighting key cases such as $(n, D, t) = (12, 3, 12)$ where $s = -480$, positive interior mass $= 2046$, and the exact resulting rational lower bound on $\max r_j$), reconstructing every signed polynomial from scratch (e.g., via successive linear factors in the primary engine and via independent explicit Krawtchouk/binomial expansion in the oracle!).
2. **Part II — Exact Non-Negative vs. Signed Projector Moment Control (Why Positivity Cannot Be Taken For Granted):**
   - Include and verify in exact arithmetic the rank-3 signed projector moment control showing explicitly that signed projector moments can be negative (specifically, the 12 contributions of $-1/27$ among 216 pairs giving $-1/486$), explaining exactly how the Rains shadow / swap-polynomial positivity theorem avoids that pitfall via true positive-semidefinite shadow inequalities on pure states!
3. **Part III — Independent Cross-Check of Exact Krawtchouk / Shadow Recurrence Consistency:**
   - Cross-check all 28 polynomials' exact positivity/non-negativity hypotheses, boundary evaluations ($j=0, n$), symmetry/duality properties, and non-vacuity (confirming each bound is strictly positive and strictly separates any physical pure state from the ideal maximally mixed $\operatorname{AME}(n,D)$ point $r_j = 0$).
   - Keep scope accounting completely honest (`N0`/`N1`/`N2` terminology avoided in public prose; instead state clearly which $\operatorname{AME}(n,D)$ non-existence cases are classical literature results like $\operatorname{AME}(4,2)$ / Scott / Huber–Gühne–Siewert / Rains shadow bounds, and that this study contributes the explicit self-contained exact-rational quantitative marginal-impurity gap certificates across all 28 swap contradictions!).

## Mandatory Verification Architecture & Hygiene Standards (ALL 5 Hardened Rules!)
Build 9 clean public files (NO internal tracking names like `sol27`, `astra95`, `r4`, `lpi` in filenames, code, or prose!):
1. `README.md` — concise, factual overview in Raz's prose (`apros`, zero em/en dashes, zero spaced `--`, zero internal IDs, zero model/CLI names, zero `/home/` paths).
2. `MANUSCRIPT.md` — full self-contained mathematical exposition with exact definitions, theorem statements, full proofs (Rains shadow / swap polynomial -> quantitative marginal-impurity bound, signed projector moment `-1/486` counterexample control), complete exact rational table of all 28 $(n, D, t)$ purity lower bounds, and honest prior-art / scope accounting.
3. `verify_robust_ame.py` — independent primary exact-arithmetic verifier (`int`, `fractions.Fraction`, `math.isqrt` ONLY), reconstructing all 28 signed polynomials via successive linear factors, with `--pure-math` mode (skips stored-digest/probe checks so source mutants MUST die via live mathematical rejection!).
4. `independent_oracle.py` — ZERO-shared-code independent oracle reconstructing all 28 signed polynomials via an independent algebraic formulation (e.g., direct explicit binomial/Krawtchouk sum + independent matrix/trace check on the rank-3 `-1/486` projector control + direct check of the denominator $\sum \max(c_j,0)$ and bound for all 28 triples), cross-checking `CERTIFICATES.json`.
5. `mutate_robust_ame.py` — adversarial mutation & crash-control harness:
   - `semantic_mutants`: `>= 28` paired source-logic mutations (half targeting primary, half targeting oracle — e.g., flipping sign of $s$, replacing $\max(c_j,0)$ with $\sum c_j$ or $\sum |c_j|$, shifting exponent $\lfloor n/2 \rfloor$, perturbing linear-factor root, corrupting Krawtchouk sign/binomial, skipping a parameter triple, altering the `-1/486` projector matrix, relaxing strict `>` to `>=`, etc.) — EVERY mutant MUST die via live mathematical rejection in `--pure-math` / oracle math mode (NOT stored-digest diffs!), verified in BOTH engines.
   - `certificate_mutants`: `>= 10` certificate tampering cases refused cleanly by BOTH engines, strictly separated from `semantic_mutants`.
   - `crash_controls`: `OSError` plus 5 distinct exception classes (`ValueError`, `KeyError`, `ZeroDivisionError`, `TypeError`, `RuntimeError`) — `>= 12` injections inside active guarded mathematical code, confirming `crash_as_kill == 0`!
   - AST exactness scan rejecting `float`, `float()`, `int / int`, `int ** negative`, `math.sqrt`, `math.cos`, `math.sin`, `math.exp`, `math.log`, `decimal`, `numpy`, `scipy`, plus built-in self-test controls confirming the scanner rejects injected inexact operations!
6. `verify_bundle.py` — master CLI (`--write` / `--check`, `--root`), enforcing:
   - `os.lstat` symlinked `--root` (and parent path components!) rejection BEFORE `.resolve()` in ALL entrypoints.
   - `TMPDIR`-inside-root refusal, unlisted files/dirs and listed/unlisted dangling symlink refusal, binary `read_bytes` CRLF manifest & payload rejection.
   - Python >= 3.10 version guard, clean POSIX/stdlib requirements, zero internal tracking-prefix lists embedded inside public `.py` files!
7. `CERTIFICATES.json` — compact exact rational certificates for all 28 triples and the rank-3 projector control (exact integers / string fractions, zero floats).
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

Write a concise `<= 22`-line verification receipt (file inventory, summary of all 28 bounds including `(12,3,12)`, rank-3 `-1/486` control, mutant/cert/crash counts, 3-mode stdout SHA-256, `8/8` SHA, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QEC_TERWILLIGER_ROBUST_AME_PKG_RECEIPT.md`
