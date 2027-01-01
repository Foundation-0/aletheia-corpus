# Fast-Ship PR Task: `Foundation-0/math0` — Unconditional Base-12 Power Digit-Sum Obstructions (`s_12(n^k) != 3` for all `k >= 3`, Sum-5/6 Bounds & 4327 Cutoff)
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_composite_base_digitsum`
Target repo: `Foundation-0/math0` (public org repo — fast-ship directly!).
Target folder: `studies/duodecimal-power-digit-sum-obstructions/`
Branch: `studies/duodecimal-power-digit-sum-obstructions`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Read `SWARM_COMPOSITE_BASE_RECEIPT.md` and the header/summary of `SWARM_COMPOSITE_BASE_REPORT.md` in the source directory to get exact theorem statements, verified counts, and scope bounds.
3. Fresh-clone `https://github.com/Foundation-0/math0.git` to `/tmp/ship_math0_duodecimal_powers` (depth 1). Create branch `studies/duodecimal-power-digit-sum-obstructions` from `main`.
4. Copy ALL 29 sealed files from `SHA256SUMS.txt` into `studies/duodecimal-power-digit-sum-obstructions/`, renaming ONLY the internal-prefix docs cleanly:
   - `SWARM_COMPOSITE_BASE_REPORT.md` -> `COMPOSITE_BASE_DIGIT_SUM_REPORT.md`
   - `SOP27_WHY_PEEL_COMPOSITE_BASE.md` -> `RECURSIVE_WHY_PEEL_COMPOSITE_BASE.md`
   - `SWARM_COMPOSITE_BASE_RECEIPT.md` -> `COMPOSITE_BASE_VERIFICATION_RECEIPT.md`
   - Keep ALL 19 `.py` scripts, `check_modes.sh`, `VERIFICATION_SHA256.txt`, and witness `.txt` files (`three_witnesses.txt`, `upper_witnesses.txt`, `sparse_periods.txt`, `scan_output.txt`, `verify_spec_families_output.txt`) with their exact names so every inter-file reference works out of the box!
   - Note: check `check_modes.sh` and `VERIFICATION_SHA256.txt` — ensure ZERO local `/home/` paths or broken filenames, and check whether any `.py` script takes long (`verify_composite_base_independent.py` takes ~105s, which is fine — budget your time carefully!).
5. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact theorems:
   - No positive integer power `n^k` with `k >= 3` has base-12 digit sum `3` (unconditional via 657-prime joint lifting certificate `three_witnesses.txt` and Laurent tail `< 0.822`);
   - For exponents `3 <= k <= 40`, base-12 digit sum `6` is impossible;
   - At base-12 digit sum `5`, the only primitive `(k, n)` pairs through `n <= 12^(10^26)` are `(3, 3)`, `(4, 2)`, and `(6, 6)`;
   - The four-term cutoff drops to `4327`;
   - Explicit scope bound: the square (`k = 2`) classification assumes span at most `34,559` or root digit sum at most `418`;
   - All 19 stdlib Python programs verified 3-mode byte-identical, `0 B` stderr, `PYCACHE=0`).
6. Scrub EVERY staged `.md` and `.py` file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update internal `.md` references to the renamed public filenames (`COMPOSITE_BASE_DIGIT_SUM_REPORT.md`, `RECURSIVE_WHY_PEEL_COMPOSITE_BASE.md`, `COMPOSITE_BASE_VERIFICATION_RECEIPT.md`).
7. Verify Python parity inside the staged folder:
   - Run `bash check_modes.sh` (or run 3-mode verification `-I -B`, `-I -O -B`, `-I -B -W error` across all 19 `.py` scripts — note `verify_composite_base_independent.py` is ~105s per run, so run all fast scripts 3-mode AND confirm `verify_composite_base_independent.py` is byte-identical to source SHA-256 `78f300d6a6af5451c72fd2e286b00dd1404329e65825964864bdecb81429e268` and passes `-I -B`, `-I -O -B`, `-I -B -W error` if within timeout, or verify `check_modes.sh` passes cleanly with `0 B` stderr and `PYCACHE=0`!).
8. Generate `SHA256SUMS.txt` over all staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
9. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
10. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Foundation-0/math0` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_math0_duodecimal_powers`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM13_DUODECIMAL_PR_RECEIPT.md` with PR URL, commit SHA, program count, and verification summary!
