# Blinded Independent Verification Audit: `wd-csd-v5-1-banked-sram-gather`

You are performing a blinded, zero-trust independent verification audit of:
`$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike2_wdcsd_v51_banked_sram/deliverable/`

Write your final verdict report to:
`$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike2_wdcsd_v51_banked_sram/AUDIT_FLASH_GPU_STRIKE2_VERDICT.md`

**STRICT BLINDING & HYGIENE RULES:**
- Do NOT mention any model, vendor, tier, or CLI names in the verdict report.
- NEVER modify ANY file inside the source `deliverable/` directory! Copy `deliverable/` into an SSD temporary workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_gpu_strike2/` (`TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_gpu_strike2/tmp`) and perform ALL builds/tests inside that copy.
- CPU/Lean-only audit (`CUDA_VISIBLE_DEVICES=""`) — verify Lean build + kernel replay + independent Python stdlib oracle + claim-to-artifact reconciliation + `apros` + manifest hygiene. (Note: do NOT re-run CUDA on GPU unless verifying compilation syntax with `nvcc --dryrun` or CPU-side exact scripts; verify hardware CSV/JSON data consistency and exact integer bank-conflict oracle from scratch!)
- NEVER run `pkill -f`, `killall`, or `leanchecker --help`. Cap `OMP_NUM_THREADS=4`.
- ALWAYS remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_gpu_strike2/` (`chmod -R u+w ... && rm -rf ...`) when finished and re-verify source `SHA256SUMS` is untouched!

## 7 Mandatory Verification Checks
1. **Manifest & Hygiene:** Verify `sha256sum -c SHA256SUMS` is `100% OK` in source and copy; `0` `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.out`, `.html`, model weights, `/home/` host paths, em-dashes (`—`), or internal tracking IDs (`LPI-`, `SOP-`, `V19`, `V20`, `Track S`, `CS-`, `K-06`, `AUDIT-`, `WHY_PEEL`).
2. **Lean 4.37.1 Independent Build + Fresh Kernel Replay + `#print axioms`:** Inside the SSD copy, run `lean/check.sh` (or `lake build --wfail` + `$HOME/.local/bin/leanchecker --fresh` + independent `#print axioms` check across EVERY theorem in `lean/`). Confirm `0` `sorry`/`axiom`/`admit`/`unsafe`/`implemented_by`/`extern`/`native_decide`, exact theorem count, and exact axiom-free count.
3. **3-Mode Python Determinism & Zero Bare `assert`s:** Run all exact-oracle / analysis Python scripts in `-I -B`, `-I -O -B`, and `-I -B -W error` (with `PYTHONDONTWRITEBYTECODE=1`) and confirm `rc=0`, byte-identical outputs matching sealed `mode_checks.json` / CSVs, and AST scan = `0` bare `assert`s across every `.py` file.
4. **Independent Zero-Shared-Code Exact Statistics & Bank-Conflict Oracle:** Write your own independent stdlib-only Python verifier in the temp dir to recompute:
   - exact win/tie/loss tables and Holm-Bonferroni adjusted p-values directly from the sealed raw timing CSV/JSON files,
   - exact 32-bank conflict counts for `naive`, `pad1`, `xor_swizzle`, and `bronze_dial_23_31` `(23,31)` directly from the address formulas in `cuda/wd_csd_v51_banked_gather.cu`,
   - exact NVML summary numbers (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`) from sealed NVML logs/JSON.
5. **Claim-to-Artifact Reconciliation:** Spot-check EVERY numerical claim, table row, theorem name, crossover/occupancy cliff claim, FP64/int error bound, and NVML figure in `README.md`, `FINDINGS.md`, and `REPORT.md` against the raw artifacts — report `0` mismatches or exact failing lines!
6. **External Writing Gate (`apros 0/0`):** Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `REPORT.md` — confirm `0 failure(s), 0 warning(s)` on all three.
7. **Cross-References & Cleanup:** Verify zero broken relative links inside `deliverable/`, remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_gpu_strike2/` completely and confirm absence, and re-verify source `sha256sum -c SHA256SUMS` is untouched.

## Required Verdict Format
Start `AUDIT_FLASH_GPU_STRIKE2_VERDICT.md` with:
`# Blinded Independent Verification Audit — Verdict: PASS` (or `FAIL`)
Include a concise 7-row check table with exact counts, `Defects found: <N>`, and cleanup confirmation. Keep the verdict file under `2800 bytes`.
