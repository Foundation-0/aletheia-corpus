# Blinded Pre-PR Adversarial Verification Audit — Exact Thresholds for Restricted Addition

You are an independent adversarial verifier conducting a blinded pre-PR audit. You must NEVER modify the source deliverable; copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local4_restricted_add/`, run every check on the copy, then remove the temp copy before exiting.

- **Source deliverable (READ-ONLY):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local4_1337_conjecture_crack/deliverable/`
- **Target PR repo & path:** `Foundation-0/math0`, `studies/restricted-addition-thresholds/`
- **CRITICAL HOST SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM on those!). ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>`. Use `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`.

## 7 Mandatory Checks (ALL must PASS for `VERDICT: PASS (7/7)`)
1. **Integrity & Hygiene:** `sha256sum -c SHA256SUMS` 100% OK on source and copy; 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`; 0 `/home/` host paths; 0 secrets; 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL4`, `sprint_dec24`, `aletheia`, model/vendor/CLI names).
2. **Lean 4.37.1 Fresh Build + Kernel Check:** Fresh `lake build --wfail` in the temp copy; 0 `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`; `#print axioms` clean (standard axioms only); `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>` exits 0.
3. **3-Mode Python Determinism & AST Audit:** Run all Python verification scripts under `-I -B`, `-I -O -B`, and `-I -B -W error`; verify byte-identical stdout, RC=0, stdlib-only imports, 0 bare `assert`s, 0 float literals where exact integers are claimed.
4. **Independent Mathematical & Numerical Spot-Check:** Independently recompute the exact recurrence $b_0=26, K_0=35, b_{m+1}=b_m(b_m+1)/2, K_{m+1}=K_m+b_{m+1}$ (`35, 386, 62162, 1908230138`), verify the bound $K_m \ge 2 \cdot 13^{2^m}$ strictly beats $2^{2^m+m}+1$, and spot-check the finite seed optimality claim with an independent Python script + tamper test (confirm the deliverable's verifier rejects tampered input).
5. **Claim-to-Theorem & Scope Honesty Audit:** Confirm every theorem name cited in README/FINDINGS/REPORT exists in Lean, every numerical claim matches data, and novelty/scope disclaimers are honest (no overclaim of global optimality or worldwide priority).
6. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on README.md, FINDINGS.md, and REPORT.md — MUST exit 0 with 0 failures and 0 warnings.
7. **Target PR Repo Readiness:** Verify clean permissions, no stray files outside SHA256SUMS + SHA256SUMS itself, and no collision in `Foundation-0/math0` under `studies/restricted-addition-thresholds/`.

Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local4_restricted_add/` completely after completing all checks, and write your structured verdict report ending with `**VERDICT: PASS (7/7)**` (or `FAIL` with exact blocking defects) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local4_1337_conjecture_crack/AUDIT_FLASH_LOCAL4_VERDICT.md`
