# Blinded Pre-PR Adversarial Verification Audit — Golden Return Grids

You are an independent adversarial verifier conducting a blinded pre-PR audit. You must NEVER modify the source deliverable; copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local5_golden_grids/` and run all checks there.

- **Source deliverable (READ-ONLY):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local5_golden_braid_theorem/deliverable/`
- **Target PR repo & path:** `Foundation-0/math0`, `studies/golden-return-grids/`
- **CRITICAL HOST SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Golden` (or exact root module from `lakefile.*`), under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`.

## 7 Mandatory Checks (ALL must PASS for `VERDICT: PASS (7/7)`)
1. **Integrity & Hygiene:** `sha256sum -c SHA256SUMS` 100% OK on source and copy (exact listed file count); 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`; 0 `/home/` host paths; 0 secrets; 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL5`, `sprint_dec24`, `aletheia`) and 0 model/vendor/CLI names.
2. **Lean 4.37.1 Fresh Build + Kernel Check:** Fresh `lake build --wfail` in the temp copy; 0 `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`; `import Init` only; `#print axioms` reports only standard axioms; `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <Module>` exits 0.
3. **3-Mode Python Determinism & AST Audit:** Run all Python verification scripts under `-I -B`, `-I -O -B`, and `-I -B -W error`; verify byte-identical stdout across all 3 modes (and between independent oracles), stdlib-only imports, 0 bare `assert`, 0 float literals.
4. **Independent Mathematical & Numerical Spot-Check:** Write your own from-scratch spot-check (zero code reused) verifying the closed-form $(d_1, d_2)$ table for $M=((m,-\varepsilon),(1,0))$, the golden row $(23,31)$ invariant $R=1145, t=148$, hidden fiber size $5^{[4\mid n]} 229^{[114\mid n]}$, and shortest squared distances $5/5^2, 205/229^2, 1025/1145^2$, plus a tamper-rejection check.
5. **Claim-to-Theorem & Scope Honesty Audit:** Confirm every theorem name cited in README/FINDINGS/REPORT exists in Lean, every numerical claim matches outputs, and scope boundaries are stated honestly.
6. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on README.md, FINDINGS.md, and REPORT.md (all must exit 0 with 0 failures and 0 warnings).
7. **Target PR Repo Readiness:** Verify clean permissions, no stray files outside SHA256SUMS + SHA256SUMS itself, and no collision in `Foundation-0/math0` under `studies/golden-return-grids/`.

Re-verify source `SHA256SUMS` untouched, remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local5_golden_grids/` completely after completing all checks, and write your structured verdict report ending with `**VERDICT: PASS (7/7)**` or `**VERDICT: FAIL (...)**` to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local5_golden_braid_theorem/AUDIT_FLASH_LOCAL5_VERDICT.md`
