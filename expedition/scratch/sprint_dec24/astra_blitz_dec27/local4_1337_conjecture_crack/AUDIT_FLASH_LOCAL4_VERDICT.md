# Blinded Pre-PR Adversarial Verification Audit — Verdict Report

- **Source deliverable (read-only):** `.../local4_1337_conjecture_crack/deliverable/`
- **Target PR repo & path:** `Foundation-0/math0` → `studies/restricted-addition-thresholds/`
- **Audit method:** deliverable copied to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local4_restricted_add/`; every check run on the copy; temp copy removed after completion; source verified untouched (checksums re-validated post-audit).
- **Environment:** Lean 4.37.1 (`leanprover/lean4:v4.37.1`), `leanchecker` at `~/.local/bin/leanchecker`, cgroup v2, systemd user session. All runs used `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`. `leanchecker` invoked only as `--fresh Threshold` (never bare).

## Check results

### 1. Integrity & Hygiene — PASS
- `sha256sum --strict -c SHA256SUMS`: 25/25 OK on **source** and 25/25 OK on **copy**.
- Build artifacts (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`): **0** found.
- `/home/` host paths in file contents: **0**.
- Secrets (credential patterns: `api_key:=`, `Bearer`, `AKIA…`, `-----BEGIN`, etc.): **0**.
- Internal tracking tags (`LPI-`, `SOP-`, `LOCAL4`, `sprint_dec24`, `aletheia`): **0**.
- Model/vendor/CLI names (word-boundary `claude|anthropic|openai|…|mistral|…`): **0**. (Two initial grep hits were false positives: the math term "two-token chromatic conjecture" and the Python variable `cursor`.)

### 2. Lean 4.37.1 Fresh Build + Kernel Check — PASS
- Fresh `lake build --wfail` (after `rm -rf .lake`) in the copy: **RC=0**, "Build completed successfully (5 jobs)."
- Forbidden constructs in `Threshold.lean`: **0** `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`. Sole import is `import Init`.
- `#print axioms` for all 11 printed theorems (`base`, `lift`, `robust`, `transfer`, `family`, `stable_family`, `orderFive`, `orderEight`, `restricted_bound`, `path_bound`, `attained`): only standard axioms `[propext, Classical.choice, Quot.sound]`.
- `lake env leanchecker --fresh Threshold`: **RC=0** (kernel replay clean).

### 3. 3-Mode Python Determinism & AST Audit — PASS
- `integers.py` and `rationals.py` each run under `-I -B`, `-I -O -B`, `-I -B -W error`: all **RC=0**.
- stdout byte-identical across all three modes (md5 match) for both scripts; output files match `evidence/` byte-for-byte.
- AST audit (all three Python files): **stdlib-only imports**, **0 bare `assert`**, **0 float literals**.
- Cross-checks: C++ `search` output matches `evidence/search.txt`; `rationals.py` stdout matches C++ output; `rationals.py` second output equals `integers.py` family output.
- Deliverable's own `./verify.sh --finite-only`: **RC=0** end-to-end.

### 4. Independent Mathematical & Numerical Spot-Check — PASS
- Independent recomputation of `b_0=26, K_0=35, b_{m+1}=b_m(b_m+1)/2, K_{m+1}=K_m+b_{m+1}` yields `K = 35, 386, 62162, 1908230138` — **matches** claim exactly.
- Bound `K_m ≥ 2·13^{2^m}` and `2·13^{2^m} > 2^{2^m+m}+1` verified for m=0..3 (e.g. m=3: `1908230138 ≥ 1631461442 > 2049`).
- `evidence/family.txt` surplus/order/old columns match the independent recurrence and `2^{2^m+m}+1`.
- Independent finite-seed brute force (written from spec, not deliverable code): **178,365** candidates, unique optimum **surplus=26**, winner `{1,2,3,4,5,7,14,38,46}`, width **146** — confirms the optimality claim.
- **Tamper tests** (verifier rejects tampered input): (a) corrupted `tiles.txt` → `rationals.py` raises `ValueError: inconsistent certificate`, RC=1; (b) corrupted `evidence/search.txt` (checksum regenerated to reach the cmp stage) → `verify.sh` RC=1, "differ: byte 9, line 1". Both correctly rejected.

### 5. Claim-to-Theorem & Scope Honesty — PASS
- Only Lean identifiers cited in prose are `path_bound` and `attained` (FINDINGS.md); both exist in `Threshold.lean` (lines 980, 994).
- Every numerical claim in README/REPORT verified against independent computation and data files: threshold table (35/386/62,162/1,908,230,138), comparison table (original `2^{h-2}+h-1` = 12/21/38/71; earlier block `2^{2^m+m}+1` = 3/9/65/2049), order-8 width 85,720,776,768, catalogue counts (343 ranked / 564 total), search count 178,365. All match.
- Scope honesty: framed as **lower bounds** ("give lower bounds for the maximum over all sets"), explicit disclaimers present ("The maximum over all sets may be larger", "did not establish priority", "exhaustive result for that finite class", "Other seed classes… could yield larger thresholds"). **No overclaim** of global optimality or worldwide priority detected.

### 6. External Prose Gate (`apros`) — PASS
- `python3 -I -B …/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `REPORT.md`: each **PASS, 0 failure(s), 0 warning(s), RC=0**. Matches `evidence/prose.txt`.

### 7. Target PR Repo Readiness — PASS
- Source deliverable inventory exactly matches `SHA256SUMS` + `SHA256SUMS` itself: **no stray, no missing files**. (The only extra files seen during the audit were `.lake/build/` artifacts produced by this audit's own Check 2 build in the temp copy; removed before final inventory.)
- Permissions clean: files `rw-r--r--`, scripts `rwxr-xr-x`; **0** world-writable, **0** setuid/setgid.
- Collision check in `Foundation-0/math0` (`[REDACTED_SECRET:unix_home_path]/Projects/math0`, origin `github.com/Foundation-0/math0.git`): `studies/restricted-addition-thresholds/` **does not exist** — path is free, no collision. Also no collision in the two secondary clones.

## Cleanup
- Temp copy `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local4_restricted_add/` **removed** (confirmed absent).
- Source deliverable re-validated post-audit: all 25 checksums still OK (untouched).

**VERDICT: PASS (7/7)**
