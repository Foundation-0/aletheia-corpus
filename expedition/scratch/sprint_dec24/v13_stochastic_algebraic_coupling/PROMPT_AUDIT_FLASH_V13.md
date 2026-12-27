# Blinded Independent Verification Audit

You are an independent, adversarial verifier auditing a sealed pure-mathematics and formal-verification deliverable. Do NOT modify any file inside the source deliverable directory.

## Source Deliverable (READ-ONLY)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/deliverable/`

## Isolated Working Snapshot
Use SSD directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v13_hybrid_algebra/` (NEVER `/tmp`). Remove any stale copy first, copy the entire source deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v13_hybrid_algebra/pkg/`, and run EVERY build, replay, and check strictly inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v13_hybrid_algebra/pkg/`.

## Environment Constraints
- Export on every command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`
- NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use system `python3` if pure stdlib; if scientific packages are imported, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.

## Required 7-Point Verification Checklist
1. **Pre-Audit Checksums & Cleanliness:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v13_hybrid_algebra/pkg/`, verify `sha256sum -c SHA256SUMS` (every line `OK`, zero failures).
   - Confirm zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist in source or snapshot prior to building.
2. **Static Hygiene & Leak Scan:**
   - AST-scan every `.py` file: confirm total `ast.Assert` count = `0`.
   - Scan all files in `pkg/`: confirm zero absolute home paths (`/home/`), zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking codes (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20`), zero model/vendor/CLI names.
3. **3-Mode Python Parity & Certificate Replay:**
   - Run the Python verification/checker scripts in all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - Confirm all 3 modes exit `0`, produce 0 bytes stderr, and match `receipt.json` / stdout byte-for-byte.
   - Verify the genuine / tampered / malformed certificate counts match `FINDINGS.md` and `receipt.json` (claimed: 37/37 genuine accepted, 70/70 tampered rejected across all 30 tags, 29/29 malformed refused).
4. **Formal Verification (`Init`-only Lean 4, Fresh Kernel, Independent Axiom Audit):**
   - Confirm every `.lean` file uses `Init`-only imports (zero Mathlib, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`).
   - Run `bash lean/check.sh` once inside `pkg/` and verify exit code `0`, zero warnings, and fresh-kernel replay pass.
   - Write and run your OWN independent `#print axioms` audit script (do not trust the deliverable's own audit script alone!): parse every `theorem` declaration across all `lean/HybridAlgebra/**/*.lean` files, generate an independent `.lean` file printing `#print axioms` for every declared theorem, run `lake env lean` on it, verify exact theorem count (`claimed: 425`), zero missing, zero `sorryAx`, zero custom axioms (only subset of `{propext, Classical.choice, Quot.sound}`).
5. **Independent Zero-Shared-Code Mathematical Spot-Audit:**
   - Write a small standalone stdlib Python script importing NOTHING from `pkg/` that independently recomputes and checks key mathematical claims directly from `certificates.json`, `receipt.json`, and `FINDINGS.md`:
     - Dobrushin contraction witness: flip rate `1/10`, 6 steps -> exact rational `(4/5)^6 = 4096/15625`, and verify Dobrushin coefficient definition $\alpha(P) = \frac{1}{2} \max_{i,j} \|P_{i,\cdot} - P_{j,\cdot}\|_1$ on stochastic kernel certificates.
     - Exact non-abelian ($S_3$) and abelian holonomy / contradiction cycle checks on graph certificates.
     - Frustration floor & LP tightening on $K_4$ (all-odd signs: disjoint cycles prove `1`, half-weights prove `2`, exact brute-force minimum over all $2^4$ labellings = `2`) and $K_5$ (all-odd signs: fractional weights prove `10/3`, exact brute-force minimum over all $2^5$ labellings = `4`).
     - Interface communication lower bounds (`2^k` distinct rows for equality/disjointness, connectivity on `k+2` vertices >= `2^k`).
     - Confirm honest novelty/boundary claims match the proved statements (no overclaiming).
6. **External Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file (`FINDINGS.md`, `README.md`, `STOCHASTIC_ALGEBRAIC_COUPLING_REPORT.md`). Require `0 failures, 0 warnings`.
7. **Cleanup & Post-Audit Integrity:**
   - Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v13_hybrid_algebra` completely (`rm -rf`).
   - Re-verify `sha256sum -c SHA256SUMS` inside the untouched source deliverable directory (all lines `OK`, zero leftover build artifacts).

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/AUDIT_FLASH_VERDICT.md`

Start line 1 with `## VERDICT: PASS` or `## VERDICT: FAIL`, followed by a compact 7-row summary table, spot-audit numbers, and a `## Pre-ship fixes` section (`None.` if PASS, or exact file:line defects if FAIL).
