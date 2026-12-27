# Blinded Independent Verification Audit

You are an independent, adversarial verifier auditing a sealed pure-mathematics and formal-verification deliverable. Do NOT modify any file inside the source deliverable directory.

## Source Deliverable (READ-ONLY)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/deliverable/`

## Isolated Working Snapshot
Use SSD directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v14_grid_resilience/` (NEVER `/tmp`). Remove any stale copy first, copy the entire source deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v14_grid_resilience/pkg/`, and run EVERY build, replay, and check strictly inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v14_grid_resilience/pkg/`.

## Environment Constraints
- Export on every command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`
- NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use system `python3` if pure stdlib; if scientific packages are imported, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.

## Required 7-Point Verification Checklist
1. **Pre-Audit Checksums & Cleanliness:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v14_grid_resilience/pkg/`, verify `sha256sum -c SHA256SUMS` (every line `OK`, zero failures; claimed 24/24 OK).
   - Confirm zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist in source or snapshot prior to building.
2. **Static Hygiene & Leak Scan:**
   - AST-scan every `.py` file: confirm total `ast.Assert` count = `0`.
   - Scan all files in `pkg/`: confirm zero absolute home paths (`/home/`), zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking codes (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20`), zero model/vendor/CLI names.
3. **3-Mode Python Parity & Certificate Replay:**
   - Run `verify_grid_resilience.py` (and `grid_resilience_cert_checker.py` as applicable) in all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - Confirm all 3 modes exit `0`, produce 0 bytes stderr, and match `receipt.json` byte-for-byte.
   - Verify exact counts match `FINDINGS.md` and `receipt.json` (claimed: 18 certificate kinds, 33 accepted, 105 rejected, 5,966 exact checks, 94 kind-fault pairs, 93 occurring alone).
4. **Formal Verification (`Init`-only Lean 4, Fresh Kernel, Independent Axiom Audit):**
   - Confirm every `.lean` file uses `Init`-only imports (zero Mathlib, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`).
   - Run `bash lean/check.sh` once inside `pkg/` and verify exit code `0`, zero warnings, and fresh-kernel replay pass.
   - Write and run your OWN independent `#print axioms` audit script (do not rely solely on `check.sh`!): parse every `theorem` declaration across all `lean/GridResilience/**/*.lean` and `lean/GridResilience.lean` files, generate an independent `.lean` file printing `#print axioms` for every declared theorem, run `lake env lean` on it, verify exact theorem count (`claimed: 233`), zero missing, zero `sorryAx`, zero custom axioms (only subset of `{propext, Classical.choice, Quot.sound}`).
5. **Independent Zero-Shared-Code Mathematical Spot-Audit:**
   - Write a standalone stdlib Python script importing NOTHING from `pkg/` that independently recomputes and checks headline mathematical claims from `receipt.json` and `FINDINGS.md`:
     - Thomson / Rayleigh: square with a brace -> least dissipation drops from `3` to `14/5`.
     - Wardrop Braess: 4-node network with `al = be = 1, ga = 0`, Braess window `2/3 < d < 2`, delay increases `3/2 -> 2` (exact `4/3` ratio).
     - Thermal Braess: adding a line lowers dissipation yet raises an existing line's flow `1 -> 6/5` above limit `11/10` and cuts safe transfer capacity `11/5 -> 11/6`.
     - N-1 Outage `LODF` + 5-bus cascading blackout: solve exact rational DC power flow before/after single outage, confirm loads `<= 2/3` of limits before outage trigger 3 subsequent line trips and blackout.
     - Kuramoto mesh gap & negative-stiffness stability: verify triangle at `9/5` has 10% spare on every cut yet no locked sine-flow solution, and check `cos = -7/25` stability condition `0 < 1 + k R` on the triangle witness.
     - Virtual inertia vs droop & integrating governor: verify `P <= M R` & `P <= D W` and `M >= max(P/R, P^2/(k W^2))` on witness (`M = 8, k = 1/2` passes; `M = 6` fails).
     - Confirm honest boundaries and novelty claims (N0 classical ingredients, N1 unified exact certificate interface, no N2 overclaim, DC/lossless/lumped caveats explicitly stated).
6. **External Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file (`FINDINGS.md`, `README.md`, `GRID_RESILIENCE_BRAESS_N1_REPORT.md`). Require `0 failures, 0 warnings`.
7. **Cleanup & Post-Audit Integrity:**
   - Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v14_grid_resilience` completely (`rm -rf`).
   - Re-verify `sha256sum -c SHA256SUMS` inside the untouched source deliverable directory (all 24 lines `OK`, zero leftover build artifacts).

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/AUDIT_FLASH_VERDICT.md`

Start line 1 with `## VERDICT: PASS` or `## VERDICT: FAIL`, followed by a compact 7-row summary table, spot-audit numbers, and a `## Pre-ship fixes` section (`None.` if PASS, or exact file:line defects if FAIL).
