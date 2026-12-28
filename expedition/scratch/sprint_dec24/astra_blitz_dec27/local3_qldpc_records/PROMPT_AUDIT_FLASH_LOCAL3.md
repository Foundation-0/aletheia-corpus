# Blinded Pre-PR Adversarial Verification Audit — Eight Exact CSS qLDPC Improvements (`[[158,44,9]]` w=8 `kd^2/n=1782/79` + 7 more)

You are an independent adversarial verifier conducting a blinded pre-PR audit. NEVER modify the source deliverable; copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local3_qldpc/`, run every check on the copy, then remove the temp copy before exiting.

- **Source deliverable (READ-ONLY):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local3_qldpc_records/deliverable/`
- **Target PR repo & path:** `Foundation-0/math0`, `studies/qldpc-eight-exact-css-improvements/`
- **CRITICAL HOST SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM on those!). ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>`. Use `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`.

## 7 Mandatory Checks (ALL must PASS for `VERDICT: PASS (7/7)`)
1. **Integrity & Hygiene:** `sha256sum -c SHA256SUMS` 53/53 OK on source and copy; 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`; 0 `/home/` host paths; 0 secrets; 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL3`, `sprint_dec24`, `aletheia`, model/vendor/CLI names).
2. **Lean 4.37.1 Fresh Build + Kernel Check:** Fresh `lake build --wfail` in temp copy; 0 `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`; verify all 91 theorems depend only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`); `lake env "$HOME/.local/bin/leanchecker" --fresh -v Astra` (or root module) exits 0.
3. **3-Mode Python Determinism & AST Audit:** Run both independent Python exact oracles under `-I -B`, `-I -O -B`, and `-I -B -W error`; verify RC=0, byte-identical output, stdlib-only imports, 0 bare `assert`s, 0 float literals.
4. **Independent Exact CSS Matrix & Distance Spot-Check:** Independently load the exported `H_X` and `H_Z` parity-check matrices for ALL 8 codes (`[[116,8,11]]`, `[[118,10,10]]`, `[[138,12,11]]`, `[[120,12,11]]`, `[[152,16,11]]`, `[[94,26,7]]`, `[[96,16,9]]`, `[[158,44,9]]`) and independently verify in a fresh Python script: exact `(n, k, w_X, w_Z)`, exact `H_X * H_Z^T = 0 (mod 2)`, exact ranks (`54/54, 54/54, 63/63, 54/54, 68/68, 34/34, 40/40, 57/57`), exact 16 minimum-weight logical witnesses (`d_X = d_Z = d`, non-trivial modulo stabilizer rows), AND tamper test (confirm mutating one entry fails commutation/oracle).
5. **Claim-to-Theorem & Scope Honesty Audit:** Confirm all 8 codes' parameters, `kd^2/n` ratios, board comparison against the 8,910-entry snapshot, and honest scope statement (exact distance verified via C++ + dual Python exhaustive search; Lean verifies algebra, ranks, weights, and witnesses; worldwide priority note).
6. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on README.md, FINDINGS.md, and REPORT.md (or main report) — MUST exit 0 with 0 failures and 0 warnings.
7. **Target PR Repo Readiness:** Clean permissions, exact 53+1 file inventory, no collision in `Foundation-0/math0` under `studies/qldpc-eight-exact-css-improvements/`.

Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local3_qldpc/` completely before exiting, and write your structured verdict report ending with `**VERDICT: PASS (7/7)**` (or `FAIL` with exact blocking defects) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local3_qldpc_records/AUDIT_FLASH_LOCAL3_VERDICT.md`
