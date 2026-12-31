# SOL-28 · Package Exact Flag-Algebra Quantitative Diamond Stability Upgrade for $G_3$ (`Foundation-0/math0`)

## Primary Sources (Read In Full Before Writing Anything)
1. Exact derivation, uniform 4-subset density upgrade, slack ratio, and replay script references (Section 3, lines 81-101):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/ASTRA95_BATCH5_FULL_REPORT.md`
2. Exact reference scripts & replay artifacts in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/`
3. Companion shipped flag-algebras receipt & baseline study (read-only lookup to ensure 100% faithful canonical masks, PSD flag matrices, and baseline constants — keep this new bundle 100% self-contained with zero internal tracking IDs!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/MATH0_FLAG_ALGEBRAS_SHIP_RECEIPT.md`
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/flag_algebras_g3_diamond_stability/`

## Mathematical Scope (Self-Contained, Rigorous, Exact Arithmetic ONLY!)
Package, prove in full analytic + algebraic detail, and independently verify in exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY — ZERO `float` anywhere!):
1. **Part I — Exact Flag-Algebra Slack Decomposition for $G_3$ on 7-Vertex Models:**
   - Give the complete, self-contained definitions of the 7-vertex graph/orientation/coloring models (matching the exact $G_3$ flag algebra setup in `astra95_opus55_batch5` and `MATH0_FLAG_ALGEBRAS_SHIP_RECEIPT.md`), the canonical masks, extension orbits, positive-semidefinite (PSD) flag matrices (exact integer/rational Cholesky / LDL^T or exact Sylvester/rational congruent decomposition with zero floats!), and the normalized per-model slack $s_M \ge 0$.
   - Verify independently in exact rational arithmetic all 5,040 relabelings ($7! = 5040$) of the canonical 7-vertex models (or exact orbit-weighted sum verified against full $S_7$ enumeration in both engines!) and exact positive-semidefiniteness of the flag-algebra matrices!
2. **Part II — Uniform 4-Subset Quantitative Diamond Stability Upgrade (>10× Penalty Improvement):**
   - Let $c_M$ be the number of diamond 4-sets in a 7-vertex model $M$. Since a uniform 4-subset of a uniform 7-subset is uniform in the host graph, the averaging factor is $\binom{7}{4} = 35$, yielding the pointwise ratio $35 s_M / c_M$ over all models with $c_M > 0$.
   - Prove rigorously in exact rational arithmetic that:
     $$\min_{c_M > 0} \frac{35 s_M}{c_M} = \frac{66534694309}{829440000000} > \frac{10}{125} = \frac{2}{25}$$
     (replacing the previous coarse binary bad-model indicator and increasing the exact diamond stability coefficient by more than tenfold, while verifying explicitly which minimizing model(s) attain equality so the coefficient is proved **maximal** for this pointwise slack comparison with the same PSD matrices!).
   - Derive and certify the combined stability inequality (including the first-block vertex contrast term $\frac{144}{1000 n}\sum_v (p_v - 1/2)^4$ with its exact conditional derivation):
     $$d_{G_3} + \frac{66534694309}{829440000000}\, d_\diamond + \frac{144}{1000 n}\sum_v \left(p_v - \frac{1}{2}\right)^4 \le \frac{7}{64} + O\!\left(\frac{1}{n}\right).$$
3. **Honest Scope Accounting:**
   - Explicitly state that the coefficient $66534694309/829440000000$ is maximal for pointwise slack comparison using the fixed certified PSD flag matrices (making NO false global optimality or finite-$n$ uniqueness claim!).
   - Pin exact relationship to the earlier shipped flag-algebra study honestly without internal tracking IDs.

## Mandatory Verification Architecture & Hygiene Standards (ALL 5 Hardened Rules!)
Build 9 clean public files (NO internal tracking names like `sol28`, `astra95`, `r4`, `lpi` in filenames, code, or prose!):
1. `README.md` — concise, factual overview in Raz's prose (`apros`, zero em/en dashes, zero spaced `--`, zero internal IDs, zero model/CLI names, zero `/home/` paths).
2. `MANUSCRIPT.md` — full self-contained mathematical exposition with exact definitions, PSD certification, averaging proof ($\binom{7}{4}=35$), exact minimizing-model witness, first-block contrast derivation, exact inequality, and honest scope limits.
3. `verify_flag_diamond.py` — independent primary exact-arithmetic verifier (`int`, `fractions.Fraction`, `math.isqrt` ONLY), with `--pure-math` mode (skips stored-digest/probe checks so source mutants MUST die via live mathematical rejection!). Keep runtime fast and clean (optimize exact integer arithmetic so full `--check` completes well under 45 seconds!).
4. `independent_oracle.py` — ZERO-shared-code independent oracle independently verifying PSDness (using a distinct exact method from primary, e.g., exact Bareiss / Sylvester principal minors vs exact rational $LDL^\top$), independently checking canonical masks / diamond counts $c_M$ / extension products / slacks $s_M$, independently certifying the exact minimum $66534694309/829440000000$ and first-block contrast term, and cross-checking `CERTIFICATES.json`.
5. `mutate_flag_diamond.py` — adversarial mutation & crash-control harness:
   - `semantic_mutants`: `>= 28` paired source-logic mutations (half targeting primary, half targeting oracle — e.g., perturbing PSD matrix entry to break positive-semidefiniteness, corrupting $\binom{7}{4}=35$, shifting `66534694309` by `+1`, perturbing $c_M$ diamond count, corrupting the $7/64$ bound or `144/1000` contrast term, altering a signed bit effect, dropping a minimizing model, etc.) — EVERY mutant MUST die via live mathematical rejection in `--pure-math` / oracle math mode (NOT stored-digest diffs!), verified in BOTH engines.
   - `certificate_mutants`: `>= 10` certificate tampering cases refused cleanly by BOTH engines, strictly separated from `semantic_mutants`.
   - `crash_controls`: `OSError` plus 5 distinct exception classes (`ValueError`, `KeyError`, `ZeroDivisionError`, `TypeError`, `RuntimeError`) — `>= 12` injections inside active guarded mathematical code, confirming `crash_as_kill == 0`!
   - AST exactness scan rejecting `float`, `float()`, `int / int`, `int ** negative`, `math.sqrt`, `math.cos`, `math.sin`, `math.exp`, `math.log`, `decimal`, `numpy`, `scipy`, plus built-in self-test controls confirming the scanner rejects injected inexact operations!
6. `verify_bundle.py` — master CLI (`--write` / `--check`, `--root`), enforcing:
   - `os.lstat` symlinked `--root` (and parent path components!) rejection BEFORE `.resolve()` in ALL entrypoints.
   - `TMPDIR`-inside-root refusal, unlisted files/dirs and listed/unlisted dangling symlink refusal, binary `read_bytes` CRLF manifest & payload rejection.
   - Python >= 3.10 version guard, clean POSIX/stdlib requirements, zero internal tracking-prefix lists embedded inside public `.py` files!
7. `CERTIFICATES.json` — compact exact integer/rational certificates (PSD matrices, canonical model slack/diamond summary, minimizing witness, zero floats).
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

Write a concise `<= 22`-line verification receipt (file inventory, exact slack ratio & minimizing witness, contrast bound, runtime, mutant/cert/crash counts, 3-mode stdout SHA-256, `8/8` SHA, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FLAG_ALGEBRAS_G3_DIAMOND_PKG_RECEIPT.md`
