# Task: Ship Opus 5.6 Async VLSI Interconnect PR to `Foundation-0/silic0n` AND Cross-Verify `Foundation-0/silic0n#13`

You are an execution & packaging engineer (`vibe/mistral-5-0-flash`). Complete BOTH tasks cleanly in one pass with strict `SOP-11b`, `SOP-24` (`apros` `0/0`), and `R4` parity.

## Task A — Ship Opus 5.6 Self-Timed Asynchronous VLSI Interconnect Study to `Foundation-0/silic0n`
- Source dir (verified `8/8 SHA256SUMS OK`, `73 EXACT, 13 SYMPY, 9 NEGCTL`, `3x R4` `4cf1d00818bc95e64e7cecdf3dcf635c341b446c98c8c1a7c2c24d4fae320d7a`):
  `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_async_vlsi_interconnect/`
- Files to copy into repo `$HOME/Projects/expedition/repos/silic0n` under `studies/async-vlsi-interconnect/`:
  - `verify_async_vlsi_interconnect.py`
  - `async_codec_ref.sv`
  - `async_codec_netlist.json`
  - `ASYNC_VLSI_INTERCONNECT_THEOREMS.md`
  - `FINDINGS.md`
  - `r4_normal.out`, `r4_optimized.out`, `r4_warnings.out`
  - `SHA256SUMS`
  - Write a clean `README.md` (read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first! Plain direct Raz prose, zero em-dashes, zero internal IDs like `Track S*`/`SOP-*`/`LPI-*`/`EXP-*`/`CS-*`, zero `/home/` paths, zero model/vendor/CLI names in README/PR body). Include `README.md` in `SHA256SUMS` or leave `SHA256SUMS` covering all study files and verify `sha256sum -c SHA256SUMS`.
- Before pushing:
  1. Inspect `git status` & `git fetch origin` in `$HOME/Projects/expedition/repos/silic0n`, create fresh branch `feat/async-vlsi-interconnect-pareto` from `origin/main` (DO NOT clobber any unrelated dirty files or other branches — use a fresh git worktree under `$HOME/Projects/expedition/scratch/sprint_dec24/silicon_async_pr/wt_silic0n`!).
  2. Re-run `3x R4` parity (`~/.venvs/aletheia-gpu/bin/python -I -B`, `-I -O -B`, `-I -B -W error`) on `studies/async-vlsi-interconnect/verify_async_vlsi_interconnect.py` inside the worktree and verify all 3 match `4cf1d00818bc95e64e7cecdf3dcf635c341b446c98c8c1a7c2c24d4fae320d7a` (and `sha256sum -c SHA256SUMS` passes 100%).
  3. Scan all copied/new files for zero `/home/`, zero secrets, zero internal IDs, zero `__pycache__`.
  4. Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on `studies/async-vlsi-interconnect/README.md`, `ASYNC_VLSI_INTERCONNECT_THEOREMS.md`, `FINDINGS.md`, and the PR body markdown (include `> Automated posting by agentic team with human oversight.` once at the bottom of the PR body). Fix any findings until `0/0` PASS.
  5. Commit, push `feat/async-vlsi-interconnect-pareto` to `origin`, open PR on `Foundation-0/silic0n` (`gh pr create`), then immediately fetch the live PR body via `gh pr view <num> --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on the live read-back (`0/0` PASS).

## Task B — Independent Linux x86-64 Cross-Verification & Review of `orda-aska`'s PR `Foundation-0/silic0n#13`
- Fetch PR `#13` (`git fetch origin pull/13/head:pr-13`) into a separate clean read-only worktree `$HOME/Projects/expedition/scratch/sprint_dec24/silicon_async_pr/wt_pr13`.
- Inspect `studies/m1max-apple7-tgem-swizzle-3digit/`:
  1. Run `sha256sum -c SHA256SUMS` (verify `11/11` OK).
  2. Run `3x R4` parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error` using `~/.venvs/aletheia-gpu/bin/python`) on `verify_tgem_swizzle_3digit.py` on Linux x86-64 (CPU-only exact/CSV verification).
  3. Independently verify the key CSV numerical claims with a small zero-shared-code check script (in scratch, not committed):
     - `AoS 264 B` (`s=66w`, `1.996 TB/s`) vs swizzles (`2.59x-10.04x`),
     - `K1..K32` adjacent-bank vs evenly spaced `u32_s4/s8/s16` (`10.6%-21.7%` gap),
     - `16x512` `rect_xor_2r` vs `swizzle_3d_precomp` crossover at `rounds=8` (`1.40x` vs `1.33x`, `2.05x` at `rounds=513`),
     - `700/700` rows `GPUPH P6 = 1296.0 MHz`,
     - exact bank-modulo algebra (`(row*s + col) mod 32`) on `AoS 264 B` (`s=66w` -> `gcd(66,32)=2` -> 2-way) and `rect_xor_2r` (`1`-way).
  4. Check hygiene (zero `/home/` or `/Users/` leaks, zero secrets, zero internal IDs).
  5. Draft a crisp, direct review comment in Raz's voice (`apros` `0/0`, zero em-dashes, once-per-thread footer `> Automated posting by agentic team with human oversight.`), run `verify_apros_gate.py --dupes --strict` (`0/0`), post it on `Foundation-0/silic0n#13` (`gh pr comment 13 --repo Foundation-0/silic0n --body-file ...`), and verify live read-back with `verify_apros_gate.py --dupes --strict` (`0/0`).
  6. Cross-link the new Async VLSI PR briefly on `Moissanite-Labs/kernels#52` ONLY if concise, or skip `kernels#52` to avoid noise (prefer keeping `kernels#52` clean until `CDQI 1M` GPU finishes!).

## Final Cleanup & Receipt
- Remove both temporary worktrees (`git worktree remove --force`) after pushing/commenting so `$HOME/Projects/expedition/repos/silic0n` stays spotless.
- Write a compact `<=25L` receipt at `$HOME/Projects/expedition/scratch/sprint_dec24/silicon_async_pr/SHIP_RECEIPT.md` with:
  - Async VLSI PR URL, branch, commit SHA, `3x R4` SHA-256, `SHA256SUMS` count, live `apros` status;
  - `silic0n#13` review comment URL, `SHA256SUMS` count, `3x R4` status, independent verification verdict (`VERIFIED` / `PARTIAL`), live `apros` status.
