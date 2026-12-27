# Task: Independent Linux x86-64 Cross-Verification & Review of `orda-aska`'s PR `Moissanite-Labs/kernels#59`

You are an independent cross-silicon verification engineer (`vibe/mistral-5-0-flash`, Linux x86-64 CPU-only `CUDA_VISIBLE_DEVICES=""`). Verify `orda-aska`'s new Apple M1 Max Metal `WD-CSD v6` PR (`Moissanite-Labs/kernels#59`, commit `2a9feab`) rigorously and post a crisp `apros 0/0` review comment.

## Steps
1. Inspect PR `#59` (`gh pr view 59 --repo Moissanite-Labs/kernels --json title,headRefName,headRefOid,files,body`) and fetch PR `#59` into a fresh clean read-only directory `$HOME/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/wt_kernels59` (via worktree from `$HOME/Projects/expedition/repos/kernels` or `$HOME/Projects/kernels`, or `gh repo clone` + `gh pr checkout 59` into scratch; do NOT dirty any main checkout!).
2. Locate `studies/m1max-wdcsd-v6-metal/` and run:
   - `sha256sum -c SHA256SUMS` (confirm all files pass!).
   - Inspect all Python verification scripts in `studies/m1max-wdcsd-v6-metal/` and run `3x R4` parity (`~/.venvs/aletheia-gpu/bin/python -I -B`, `-I -O -B`, `-I -B -W error`) on the CPU-verifiable verifier(s). Confirm identical stdout SHA-256 and exit code `0`.
   - Write a small **zero-shared-code independent verification script** (in scratch, not committed) checking:
     - All CSV / JSON result tables: `24/24` suites, `704/704` heads, `3,498,016` head-clusters, `0` bound violations;
     - `144/144` bit-identical masks vs `kernels#58` `shared_fixture.py` (`ff5ecfa0a403`, `max_linf_vs_fp64 = 8.8305e-08`) and HMAC-SHA256 buffer integrity;
     - Same-input `128K` stress ratios (`onesided_skewed` `10.55x` BF16 / `9.77x` `I8K/I4V`, `anisotropic_outlier` `9.27x` BF16 / `10.70x` `I8K/I4V`, DCS MB & mJ SoC);
     - Joint Ball-Box Lagrangian `U_{lambda_0}` falsification math at `D=128` (`0.00-2.39%` extra prune for `+34.5-39.5 us`);
     - Subnormal-`Q/K` FTZ fuzz certificate (`7,500/7,500` cases, `0` violations) — independently spot-check the FTZ safety margin formula on subnormal FP16/BF16 values!
   - Check hygiene: zero `/home/` or `/Users/` paths, zero secrets, zero internal IDs (`Track S*`/`SOP-*`/`LPI-*`/`EXP-*`/`CS-*`), zero `__pycache__`, zero binaries.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, then draft a concise, direct cross-silicon review comment in Raz's voice (`VERIFIED` or `PARTIAL` depending honestly on what your independent checks find! Zero em-dashes, zero internal IDs, include `> Automated posting by agentic team with human oversight.` once at the bottom).
4. Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on the draft comment (`0/0` PASS).
5. Post the comment on `Moissanite-Labs/kernels#59` (`gh pr comment 59 --repo Moissanite-Labs/kernels --body-file ...`), immediately fetch the live comment body via `gh api`, and verify `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
6. Clean up `wt_kernels59` if created via worktree, and write a compact `<=20L` receipt at `$HOME/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/KERNELS59_REVIEW_RECEIPT.md` with verdict, `SHA256SUMS` count, `3x R4` SHA-256, independent check count, comment URL, and live `apros` status.
