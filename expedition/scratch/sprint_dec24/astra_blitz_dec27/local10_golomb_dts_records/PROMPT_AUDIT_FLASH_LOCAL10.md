# Blinded Pre-PR Adversarial Verification Audit — Twelve Generalized Golomb Ruler Diameter Improvements

You are an independent adversarial verifier conducting a blinded pre-PR audit. You must NEVER modify the source deliverable; copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local10_golomb12/` and run all checks there.

- **Source deliverable (READ-ONLY):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local10_golomb_dts_records/deliverable/`
- **Target PR repo & path:** `Foundation-0/math0`, `studies/generalized-golomb-diameter-records/`
- **CRITICAL HOST SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>` (read exact root module from `lean/lakefile.*`), under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`.

## 7 Mandatory Checks (ALL must PASS for `VERDICT: PASS (7/7)`)
1. **Integrity & Hygiene:** `sha256sum -c SHA256SUMS` 100% OK on source and copy (`16/16 OK`); 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`; 0 `/home/` host paths; 0 secrets; 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL10`, `sprint_dec24`, `aletheia`) and 0 model/vendor/CLI names.
2. **Lean 4.37.1 Fresh Build + Kernel Check:** Fresh `lake build --wfail` in the temp copy; 0 `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`; `import Init` only; `#print axioms` on all theorems reports only standard axioms (or `[]`); `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>` exits 0.
3. **3-Mode Python Determinism & AST Audit:** Run all Python verification scripts under `-I -B`, `-I -O -B`, and `-I -B -W error`; verify byte-identical stdout across all 3 modes (and between independent oracles), stdlib-only imports, 0 bare `assert`, 0 float literals.
4. **Independent Mathematical & Witness Verification:** Write your own from-scratch verifier (zero code reused) checking EVERY ONE of the 12 rulers in `data/rulers.txt`: exact mark count, strictly increasing integers starting at 0, exact diameter, maximum positive-difference multiplicity $\le g$ ($g=2$ for 20,21 marks; $g=3$ for 19..28 marks), AND insertion maximality (no vacant integer in `[0, diameter]` can be added without exceeding multiplicity $g$), plus a tamper-rejection check!
5. **Claim-to-Theorem & Scope Honesty Audit:** Confirm every theorem name cited in README/FINDINGS/REPORT exists in Lean, every numerical diameter matches `data/rulers.txt`, and prior-art bounds (Martos et al. 2021 Tables 6–7) and scope ("strictly improves located published bounds; exact optimality remains open") are stated honestly.
6. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `REPORT.md` (all must exit 0 with 0 failures and 0 warnings).
7. **Target PR Repo Readiness:** Verify clean permissions, exact file count (`16` listed + `SHA256SUMS` = `17` files total), and no collision in `Foundation-0/math0` under `studies/generalized-golomb-diameter-records/`.

Re-verify source `SHA256SUMS` untouched, remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local10_golomb12/` completely after completing all checks, and write your structured verdict report ending with `**VERDICT: PASS (7/7)**` or `**VERDICT: FAIL (...)**` to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local10_golomb_dts_records/AUDIT_FLASH_LOCAL10_VERDICT.md`
