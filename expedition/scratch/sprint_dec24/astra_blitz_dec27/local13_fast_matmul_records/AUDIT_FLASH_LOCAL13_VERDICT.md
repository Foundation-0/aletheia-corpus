# Audit Verdict: LOCAL13 — 4x4 Skew-Symmetric Integer Matrix Multiplication (22 Products, 54 Additions)

- **Audit type:** Independent blinded verification (flash audit)
- **Source deliverable (read-only, never modified):** `scratch/sprint_dec24/astra_blitz_dec27/local13_fast_matmul_records/deliverable/`
- **Test copy:** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local13_skew_matmul/` (created for all tests, deleted after)
- **Environment:** `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2` throughout
- **Auditor independence:** All algebraic verification was performed by a from-scratch auditor-written Python script (`python3 -I -B`) sharing zero code with the deliverable; deliverable oracles were run only as a separate parity check.

## Check Results

### 1. Integrity & Hygiene — PASS
- `sha256sum -c SHA256SUMS`: **17/17 OK** in the source and in the test copy (exit 0 both).
- Zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` anywhere in the deliverable.
- Zero host paths (`/home/`), secrets/credentials, internal tracking tags, or vendor/model/CLI names. (Grep hits were false positives: a Python variable named `tokens` and a `skew-check` mktemp prefix.)
- File set exactly equals SHA256SUMS entries plus SHA256SUMS itself: no stray files.

### 2. Lean 4.37.1 Fresh Build + Kernel Check — PASS
- `lean-toolchain` = `leanprover/lean4:v4.37.1`; `Skew.lean` imports `Init` only.
- Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, or `Mathlib` (the only grep hits were the nine `#print axioms` commands).
- `lake build --wfail`: **exit 0** (build completed, 5 jobs).
- `lake env "$HOME/.local/bin/leanchecker" --fresh -v Skew`: **exit 0** ("replaying Skew with --fresh").
- `#print axioms` on all 9 theorems (`wellFormed`, `productCount`, `additionCount`, `height`, `support`, `tensorIdentity`, `rankAtMost22`, `consEq`, `multiply`): only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or none. No nonstandard axioms.

### 3. Zero-Shared-Code Independent Algebraic Verification — PASS
Auditor-written standalone script, reading `factors.txt` and `circuit.txt` directly, with wire semantics re-derived from the format documentation:
- Coefficient ternarity: all coefficients in `factors.txt` and in all three circuit stage maps are in `{-1, 0, 1}`.
- Exact nonzeros: **140** total, split exactly **(40, 49, 51)** across stages u, v, w.
- Exact products: **22**. Exact additions/subtractions: **12 + 12 + 30 = 54**.
- Circuit stage maps equal the published factors exactly (U = A, V = B, W = C transpose).
- Algebraic identity on **all 576 = 6 x 6 x 16 bilinear tensor coordinates**: 0 mismatches (36 coordinates have nonzero true value, matching REPORT.md).
- **2,000 random integer skew-symmetric pairs** (entries in [-100, 100], fixed seed): circuit execution equals the true 4x4 product on all 16 entries, 0 mismatches; a second independent 2,000-pair run through the factors formula directly also 0 mismatches.
- **1-entry sign flip rejected:** flipping `A[0][2]` (1 to -1) breaks 9 tensor coordinates; flipping the first gate reference sign in stage u breaks 3. Both detected.

### 4. Deliverable Oracles 3-Mode Parity — PASS
- `oracle_a.py` and `oracle_b.py` each run under `-I -B`, `-I -O -B`, `-I -B -W error`: **all 6 exit 0**, zero stderr.
- All 6 output hashes identical: `fd07cab5b855ae8260073f3907e7012621a564455d79823c93e878b672315e7d` (a and b agree byte-for-byte).
- Zero bare `assert` statements in either script (both use a `check()` raising `ValueError`).
- Output line: `PASS kk4 Z | 576 coordinates | 22 products | 12+12+30=54 | height 1 | 140 nonzeros | fixed costs >=65, >=59 | tamper rejected` — consistent with the auditor's independent results.

### 5. Novelty & Comparison Claims Audit — PASS
- Claims are honest, exact, and bounded: 22 products / 54 additions stated as an upper bound of an explicit circuit; the >=65 and >=59 shared-addition figures are explicitly scoped as lower bounds "on the cost of the published maps in their given coordinates" for the two published factor sets; global additive optimality explicitly stated open ("Whether any integer formula with 22 products can use fewer than 54 additions remains open in this study"); rank minimality explicitly attributed to the cited preprint; weighted-cost crossover stated as product cost `> 17/4` additions with "no runtime measurement" caveat.
- Auditor independently recomputed the FINDINGS.md comparison table from the data files: `reference.txt` (Khoruzhii/GelB/Pokutta) nonzeros (54, 68, 133), separate sums 195, max |coef| 2; `ternary.txt` (Arab) nonzeros (60, 44, 99), separate sums 143, max |coef| 1; `factors.txt` nonzeros (40, 49, 51), separate sums 80, max |coef| 1 — all exact. Both reference formulas independently verified as valid on all 576 tensor coordinates (0 mismatches each).
- Crossover arithmetic verified: circuit trades 8 products for 34 additions (30+20=50 vs 22+54=76 ops); 34/8 = 17/4 exactly. README's "26 additions saved over separate evaluation" = 80 - 54, exact.

### 6. External Prose Gate — PASS
- `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <md> --dupes --strict` on all 4 Markdown files (README.md, FINDINGS.md, REPORT.md, THIRD_PARTY_NOTICES.md): **all exit 0, 0 failures, 0 warnings** each.

### 7. Target PR Repo Readiness (`Foundation-0/math0` @ `studies/fast-matmul-flip-graph-records/`) — PASS
- Permissions clean: all files `rw-r--r--` (644), `verify.sh` `rwxr-xr-x` (755), directories 755; zero group/world-writable or setuid/setgid bits.
- Zero stray files: directory contents exactly match SHA256SUMS (17 entries) plus SHA256SUMS itself.
- No path collision: `studies/fast-matmul-flip-graph-records/` does not exist in any local `Foundation-0/math0` checkout (`expedition/publish/math0`, `expedition/repos/math0`, `Projects/math0`; all share remote `https://github.com/Foundation-0/math0.git`), and no similarly named `*fast-matmul*` / `*flip-graph*` paths exist. Target publishing checkout (`expedition/publish/math0`) git status is clean.

## Post-Audit Hygiene
- Source re-verified after all tests: `sha256sum -c SHA256SUMS` **17/17 OK**, exit 0; source directory still contains exactly 18 files with zero build artifacts (no `.lake/`, `__pycache__/`, `.pyc`, `.o`, logs) — the source was never modified; all builds ran only in the disposable copy.
- Temp copy `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local13_skew_matmul/` **deleted**; auditor scratch scripts in `/tmp` also removed.

## Blockers
None.

## VERDICT: PASS (7/7)
