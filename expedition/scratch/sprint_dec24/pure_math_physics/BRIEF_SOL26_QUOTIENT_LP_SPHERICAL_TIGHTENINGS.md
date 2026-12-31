# SOL-26 · Package Exact-Arithmetic Spherical-Code LP Separation & Dim-5 Local Cap Tightenings for `Foundation-0/quotient-lp-bounds`

## Primary Sources (Read In Full Before Writing Anything)
1. Exact derivations, strict LP separation formula, dim-5 cap proof, and replay references (Section 9, around lines 199-215):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/ASTRA95_BATCH5_FULL_REPORT.md`
2. Exact reference scripts & logs in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/`
3. Shipped baseline spherical codes receipt & referenced source bundle (read-only lookup for faithful problem parameters, certificates, and LP floors — keep this new bundle 100% self-contained with zero internal tracking IDs!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QUOTIENT_LP_SPHERICAL_SHIP_RECEIPT.md`
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory
Create a completely self-contained, PR-ready verification bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quotient_lp_spherical_tightenings/`

## Mathematical Scope (Self-Contained, Rigorous, Exact Arithmetic ONLY!)
Package, prove in full analytic + algebraic detail, and independently verify in exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY — ZERO `float` anywhere!):
1. **Part I — Exact Strict Real LP Separation of All 11 Spherical-Code Floors:**
   - Give the exact Delsarte / Gegenbauer linear-programming dual setup on $S^{d-1}$ for each of the 11 non-control rows from the source study (`s13, s16, s19, s21, b4, b5, b52, b6, b62, b7, b72`, verifying exact parameters $(d, s, \text{LP floor})$ directly from the source certificates!).
   - State and prove the exact strict real-separation certificate: for a discrete dual weight witness $\{w_i\}$ at nodes $\{x_i\}$ (or the exact Gegenbauer/ultraspherical dual witness constructed in Section 9 of the report and its replay artifacts), let $m$ be the minimum of:
     - the first 64 values of $1 + \sum_i w_i P_k^{(d)}(x_i)$ (exact rational Gegenbauer normalization matching the source study!), and
     - $1 - (\text{exact upward-rounded weighted absolute tail bound})$ for all $k \ge 64$ (explicitly proving the uniform tail inequality on $|P_k^{(d)}(x)|$ for $k \ge 64$ in exact rational arithmetic!).
   - Verify live in exact arithmetic that $m > 0$ strictly for ALL 11 cases, proving each certified 3-point SDP bound strictly separates from the classical 2-point Delsarte LP floor over $\mathbb{R}$ (not merely at truncated degrees!).
   - Also explain and verify the exact repeated-pair vs diagonal-triple decomposition in the 3-point polynomial kernel (diagonal triple contributes only $F_0$; repeated unequal vertices retain $k>0$ terms $(1-x^2)^k T_i(x) T_j(x)$).
2. **Part II — Larger Dimension-5 Local Cap at the Same Local Bound (`d=5, s=12/25`):**
   - State and prove rigorously in exact rational arithmetic that on $S^4 \subset \mathbb{R}^5$ with inner-product cap parameter $s = 12/25$ (and exact radial-product threshold $\sqrt{3}/4$, handled purely algebraically via rational squares $(r)^2 \ge 3/16$ without any `float`!), at most **15** neighbors can have radial product at least $\sqrt{3}/4$, improving the prior local cap from the source study while staying at the exact same local bound!
   - Verify every inequality, positive-semidefinite / Gram / Gegenbauer coefficient sign, boundary condition, and sharpness / witness check directly in exact rational arithmetic.
3. **Honest Prior-Art & Scope Accounting:**
   - Clearly cite Boyvalenkov–Kazakov (1995), Cohn–de Laat–Leijenhorst (Tables 1–5), and BDHS prior records consistent with `QUOTIENT_LP_SPHERICAL_SHIP_RECEIPT.md`.
   - Explicitly separate what is proved unconditionally in exact rational arithmetic vs. what relies on certified 3-point SDP values from the companion study (pinning exact commit SHA / PR #52 reference if helpful, while making all claims self-verifiable from exact rational certificates stored in this bundle!).

## Mandatory Verification Architecture & Hygiene Standards (ALL 5 Hardened Rules!)
Build 9 clean public files (NO internal tracking names like `sol26`, `astra95`, `r4`, `lpi` in filenames, code, or prose!):
1. `README.md` — concise, factual overview in Raz's prose (`apros`, zero em/en dashes, zero spaced `--`, zero internal IDs, zero model/CLI names, zero `/home/` paths).
2. `MANUSCRIPT.md` — full self-contained mathematical exposition with exact definitions, theorem statements, full proofs (including the $k \ge 64$ Gegenbauer tail bound and the exact dim-5 $s=12/25$ algebraic cap proof), exact tables of all 11 LP-separation margins and the dim-5 cap, and honest scope/prior-art notes.
3. `verify_spherical_tightenings.py` — independent primary exact-arithmetic verifier (`int`, `fractions.Fraction`, `math.isqrt` ONLY) with `--pure-math` mode (skips stored-digest/probe shortcuts so source mutants MUST die mathematically!).
4. `independent_oracle.py` — ZERO-shared-code independent oracle re-deriving Gegenbauer polynomials via a completely independent recurrence/formula, independently proving the $k \ge 64$ tail bound, independently checking all 11 strict LP separations and the dim-5 `s=12/25` $\le 15$-neighbor cap, and cross-checking `CERTIFICATES.json`.
5. `mutate_spherical_tightenings.py` — adversarial mutation & crash-control harness:
   - `semantic_mutants`: `>= 24` paired source-logic mutations (half targeting primary, half targeting oracle — e.g., weakening tail bound, flipping Gegenbauer sign/normalization, shifting `s=12/25`, bumping cap `15 -> 16`, corrupting threshold `3/16`, dropping a row of the 11 LP floors, omitting `k>0` repeated-pair terms, etc.) — EVERY mutant MUST die via live mathematical rejection (`REJECT algebra` / mathematical check failure, NOT stored-digest/probe diffs!), verified in BOTH engines.
   - `certificate_mutants`: `>= 8` certificate tampering cases refused cleanly by BOTH engines, strictly separated from `semantic_mutants`.
   - `crash_controls`: `OSError` plus 5 distinct exception classes (`ValueError`, `KeyError`, `ZeroDivisionError`, `TypeError`, `RuntimeError`) — `>= 12` injections inside active guarded mathematical code, confirming `crash_as_kill == 0`!
   - AST exactness scan rejecting `float`, `float()`, `int / int`, `int ** negative`, `math.sqrt`, `math.cos`, `math.sin`, `math.exp`, `math.log`, `decimal`, `numpy`, `scipy`, plus built-in self-test controls confirming the scanner rejects injected floats/divisions!
6. `verify_bundle.py` — master CLI (`--write` / `--check`, `--root`), enforcing:
   - `os.lstat` symlinked `--root` rejection BEFORE `.resolve()` in ALL entrypoints (`verify_bundle.py`, `verify_spherical_tightenings.py`, `independent_oracle.py`, `mutate_spherical_tightenings.py`).
   - `TMPDIR`-inside-root refusal, unlisted files/dirs and listed/unlisted dangling symlink refusal, binary `read_bytes` CRLF manifest & payload rejection.
   - Read-only `0444/0555` execution verified on a temporary copy outside `--root` (then cleaned up).
   - Zero internal tracking-prefix lists embedded inside public `.py` files!
7. `CERTIFICATES.json` — compact exact rational certificates (string numerators/denominators, zero floats).
8. `BUNDLE_RECEIPT.json` — deterministic summary receipt generated by `--write` and strictly verified by `--check`.
9. `SHA256SUMS.txt` — exact SHA-256 of the other 8 files (`sha256sum -c SHA256SUMS.txt` -> `8/8 OK`).

## Mandatory Final Checks (Run ALL Before Writing Receipt)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check`
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check`
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check`
  -> ALL 3 modes MUST exit `0` with identical stdout SHA-256, empty stderr, and unchanged files!
- Test read-only copy (`chmod 0444` files, `0555` dir in `/dev/shm`), confirm `--check` passes, then delete the temporary copy!
- `sha256sum -c SHA256SUMS.txt` (`8/8 OK`).
- `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST exit `0` with `0` failures and `0` warnings!
- Confirm zero `/home/` paths and zero internal tracking IDs in ALL 9 files.

Write a concise `<= 22`-line verification receipt (file inventory, exact LP separation summary, dim-5 cap check, mutant/cert/crash counts, 3-mode stdout SHA-256, `8/8` SHA, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QUOTIENT_LP_SPHERICAL_TIGHTENINGS_PKG_RECEIPT.md`
