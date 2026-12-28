# Blinded Pre-PR Adversarial Verification Audit — Sharp Square Arrangement Thresholds (BlockSquare)

You are an independent adversarial verifier conducting a blinded pre-PR audit. You must NEVER modify the source deliverable; copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local8_blocksquare/`, run every check on the copy, then remove the temp copy before exiting.

- **Source deliverable (READ-ONLY):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local8_openai_papers1to7_extension/deliverable/`
- **Target PR repo & path:** `Foundation-0/math0`, `studies/block-square-arrangement/`
- **CRITICAL HOST SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM on those!). ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>`. Use `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`.

## 7 Mandatory Checks (ALL must PASS for `VERDICT: PASS (7/7)`)
1. **Integrity & Hygiene:** `sha256sum -c SHA256SUMS` 100% OK on source and copy; 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`; 0 `/home/` host paths; 0 secrets; 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL8`, `sprint_dec24`, `aletheia`, model/vendor/CLI names).
2. **Lean 4.37.1 Fresh Build + Kernel Check:** Fresh `lake build --wfail` in the temp copy; 0 `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`; confirm all 84 named theorems are axiom-free (or exact stated axiom dependence); `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>` exits 0.
3. **3-Mode Python Determinism & AST Audit:** Run all Python verification scripts under `-I -B`, `-I -O -B`, and `-I -B -W error`; verify byte-identical stdout, RC=0, stdlib-only imports, 0 bare `assert`s, 0 float literals.
4. **Independent Mathematical & Numerical Spot-Check:** Independently verify $\lceil \sum_i \lceil 2\sqrt{n_i}\rceil / 2 \rceil$, verify $(3,5)$ fails on side 4 despite $\sqrt{3/16}+\sqrt{5/16} = (\sqrt{3}+\sqrt{5})/4$, verify $(12,20)$ succeeds on side 8, and run a tamper test verifying the oracle catches a perturbed profile/decision.
5. **Claim-to-Theorem & Scope Honesty Audit:** Confirm every theorem name cited in README/FINDINGS/REPORT exists in Lean, exact profile/decision counts (`4,845` profiles / `82,365` decisions) match, and novelty/priority disclaimers are honest.
6. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on README.md, FINDINGS.md, and REPORT.md — MUST exit 0 with 0 failures and 0 warnings.
7. **Target PR Repo Readiness:** Verify clean permissions, no stray files outside SHA256SUMS + SHA256SUMS itself, and no collision in `Foundation-0/math0` under `studies/block-square-arrangement/`.

Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local8_blocksquare/` completely after completing all checks, and write your structured verdict report ending with `**VERDICT: PASS (7/7)**` (or `FAIL` with exact blocking defects) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local8_openai_papers1to7_extension/AUDIT_FLASH_LOCAL8_VERDICT.md`
