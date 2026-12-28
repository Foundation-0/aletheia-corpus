# Blinded Pre-PR Adversarial Verification Audit — Seven Constant-Weight Code Lower Bounds (`A(37..43, 8, 7)`)

You are an independent adversarial verifier conducting a blinded pre-PR audit. You must NEVER modify the source deliverable; copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local9_brouwer7/` and run all checks there.

- **Source deliverable (READ-ONLY):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local9_brouwer_records/deliverable/`
- **Target PR repo & path:** `Foundation-0/math0`, `studies/constant-weight-code-records-w7/`
- **CRITICAL HOST SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Records` (or exact root module from `lean/lakefile.*`), under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`.

## 7 Mandatory Checks (ALL must PASS for `VERDICT: PASS (7/7)`)
1. **Integrity & Hygiene:** `sha256sum -c SHA256SUMS` 100% OK on source and copy (`32/32 OK`); 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`; 0 `/home/` host paths; 0 secrets; 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL9`, `sprint_dec24`, `aletheia`) and 0 model/vendor/CLI names.
2. **Lean 4.37.1 Fresh Build + Kernel Check:** Fresh `lake build --wfail` in the temp copy; 0 `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`; `import Init` only; `#print axioms` on `Records.A37_8_7`..`Records.A43_8_7` reports `[]` (or standard axioms only); `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Records` exits 0.
3. **3-Mode Python Determinism & AST Audit:** Run both independent Python verification scripts under `-I -B`, `-I -O -B`, and `-I -B -W error`; verify byte-identical stdout across all 3 modes (and between oracles), stdlib-only imports, 0 bare `assert`, 0 float literals in core exact verifiers.
4. **Independent Mathematical & Codeword Spot-Check:** Write your own from-scratch verifier (zero code reused) checking ALL 7 code files (`A(37,8,7)=924`, `A(38,8,7)=1099`, `A(39,8,7)=1308`, `A(40,8,7)=1561`, `A(41,8,7)=1861`, `A(42,8,7)=2181`, `A(43,8,7)=2297`): exact length $n$, exact constant Hamming weight $w=7$, exact distinctness, and exact minimum pairwise Hamming distance $d \ge 8$ across ALL `9,847,111` pairs! Plus a tamper-rejection test (flipping 1 bit breaks weight or distance)!
5. **Claim-to-Theorem & Scope Honesty Audit:** Confirm all 7 theorem names exist in Lean, all counts and gains vs Brouwer's live table (`918, 1080, 1266, 1512, 1851, 2109, 2250`) match data, and scope honesty ("lower bounds; optimality remains open") is stated clearly.
6. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `REPORT.md` (all must exit 0 with 0 failures and 0 warnings).
7. **Target PR Repo Readiness:** Verify clean permissions, exact file count (`32` listed + `SHA256SUMS` = `33` files total), and no collision in `Foundation-0/math0` under `studies/constant-weight-code-records-w7/`.

Re-verify source `SHA256SUMS` untouched, remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local9_brouwer7/` completely after completing all checks, and write your structured verdict report ending with `**VERDICT: PASS (7/7)**` or `**VERDICT: FAIL (...)**` to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local9_brouwer_records/AUDIT_FLASH_LOCAL9_VERDICT.md`
