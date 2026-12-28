# Ship `studies/wd-csd-v5-1-banked-sram-gather/` to `Moissanite-Labs/kernels` (PR #39)

You are shipping a pre-verified, blinded-audit-passed (`7/7 PASS`, `0` defects) deliverable directory into `Moissanite-Labs/kernels` as a clean Pull Request.

## Inputs (Read Only — Do NOT modify source!)
- Source deliverable directory:
  `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike2_wdcsd_v51_banked_sram/deliverable/`
- Blinded audit verdict (facts/counts only; NEVER include model/vendor/CLI names or internal IDs in PR!):
  `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike2_wdcsd_v51_banked_sram/AUDIT_FLASH_GPU_STRIKE2_VERDICT.md`
- Mandatory external writing skill (READ FIRST):
  `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Output Receipt
- Write `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike2_wdcsd_v51_banked_sram/NANO_SHIP_GPU_STRIKE2_RECEIPT.md`

## Exact Steps
1. **Verify Source Integrity (Read-Only):**
   - Confirm `sha256sum -c SHA256SUMS` reports `29/29 OK` inside `deliverable/`, `0` `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.out`, or `.html`.
   - Verify `README.md`, `FINDINGS.md`, `REPORT.md` each pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` (`0 failure(s), 0 warning(s)`).
2. **Fresh Clone & Branch in SSD Temp Dir:**
   - Create `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_gpu_strike2/` and clone `Moissanite-Labs/kernels`.
   - Create branch `feat/wd-csd-v5-1-banked-sram-gather` from `origin/main`.
   - Copy `deliverable/` cleanly into `studies/wd-csd-v5-1-banked-sram-gather/` (preserve executable bits, verify `29/29 OK` via `sha256sum -c SHA256SUMS`, `0` `.lake/`/`__pycache__/`).
   - Confirm `git status` touches ONLY `studies/wd-csd-v5-1-banked-sram-gather/`.
3. **Draft PR Title & Body (`apros 0/0` STRICT):**
   - Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Clearly present the honest hardware finding & exact mechanistic evidence:
     - Standalone RTX 3080 (`sm_86`, 8 GiB, 48 SMs) sparse KV gather & attention study testing 5 shared-memory staging treatments (`naive`, `+1` padding, `XOR`, fixed Bronze Dial `(23,31)`, adaptive Bronze Dial with 64 KiB budget) across `33,600` timing batches (`336` regimes, `2,352` contrasts, `4,704` Holm-corrected exact sign & signed-rank tests, `24` spill-free `sm_86` kernel entries, real NVML telemetry over `10` sustained windows / `2,051` samples).
     - Exact outcome table: Adaptive Bronze Dial won `105/336` vs plain (`0` ties, `231` losses) and Fixed Bronze Dial won `168/168` on column reads (`0/168` on row scans), while **neither fixed nor adaptive Bronze Dial won a single comparison against `+1` padding (`0`W/`1`T/`335`L) or `XOR` (`0`W/`2`T/`334`L)**, and the 64 KiB adaptive tile dropped resident blocks per SM from `5` (16 KiB) / `3` (32 KiB) to `1`, losing all `252/252` comparisons at 64 KiB vs fixed Bronze Dial.
     - Formal proof component: `27` `Init`-only Lean 4.37.1 theorems (`5` axiom-free; `22` standard-axioms-only; `lake build --wfail` and fresh kernel replay `rc=0`) proving exact integer address bijectivity, bank-conflict counts, and tile capacity bounds, paired with `8,670,412,800` exact matched integer words & exact FP64 reference bounds, and 3-mode Python determinism (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s).
     - Honest scope: standalone synthetic post-selection gather study on one laptop RTX 3080 (`sm_86`), no end-to-end decoder speedup claimed.
   - End the PR body with the once-per-thread footer on its own final line:
     `> Automated posting by agentic team with human oversight.`
   - **STRICT BANS:** Zero internal IDs (`LPI-`, `SOP-`, `V19`, `V20`, `Track S`, `CS-`, `K-06`, `AUDIT-`, `GPU Strike`), zero `/home/` paths, zero em-dashes (`—`), zero model/vendor/CLI names.
   - Save body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_gpu_strike2/PR_BODY.md` and run `verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_gpu_strike2/PR_BODY.md --dupes --strict` until **`0 failure(s), 0 warning(s)`**.
4. **Commit, Push, Open PR, Live Read-Back & CI Verification:**
   - Commit cleanly, push `feat/wd-csd-v5-1-banked-sram-gather` to `origin`, open PR against `main`.
   - Read back the live PR body via `gh pr view <num> -R Moissanite-Labs/kernels --json body --jq .body` (or raw JSON bytes), verify `verify_apros_gate.py --dupes --strict` `0/0` and `1` disclosure footer.
   - Watch/poll `gh pr checks <num> -R Moissanite-Labs/kernels` until ALL CI checks complete and pass green!
5. **Cleanup & Receipt:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_gpu_strike2/` completely and confirm absence.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike2_wdcsd_v51_banked_sram/NANO_SHIP_GPU_STRIKE2_RECEIPT.md` with exact PR URL, PR number, branch, head commit SHA, `29/29 SHA256SUMS OK`, pre-post & live `apros 0/0`, CI check table, and cleanup confirmation.
