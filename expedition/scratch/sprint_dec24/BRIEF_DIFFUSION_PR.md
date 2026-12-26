# Task: Open Verified Convergence PR on `Moissanite-Labs/diffusion`

Package our verified exact-operator convergence verification suite and concrete diffusion architecture findings into a clean, minimal PR on our org repo `Moissanite-Labs/diffusion`.

Write a compact `<=25L` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_DIFFUSION_PR.md`

---

## Rules & Constraints
- **Mandatory `apros` Skill Load:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before writing any markdown or PR body.
- **Zero leaks / Zero internal IDs:** ZERO `LPI-*`, `KG-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `AUDIT-*`, `#82xx`; ZERO `/home/` host paths; ZERO model/vendor/CLI names; ZERO em dashes (`—`) or en dashes (`–`); ZERO `@`-mentions; ZERO secrets or model weights.
- **No unverified claims:** Only ship scripts and numbers verified by our exact-Q oracle and `replay.sh`. Preserve exact scope and negative results (`PARTIAL / SHARP SEPARATION`: keep exact `D4` Gaussian Schur `32761/20736`, `136/136` DDPM rows, `1/2` sharp diagonal PSD repair, `D7` `TV=1/2`, and exact Layer-0 pre-attention cache; explicitly document that exact deep-layer KV cache reuse on `open-dcoder-0.5B` and SNR-only late-step routing are falsified).

---

## Steps
1. Locate or clone `Moissanite-Labs/diffusion` cleanly into a fresh working copy under `/tmp/diffusion_pr_stage` (or check existing checkout first without dirtying any tracked worktree; `gh repo view Moissanite-Labs/diffusion --json defaultBranchRef,url` and inspect existing repo layout, CI workflows, and open PRs).
2. Inspect our verified source artifacts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/diffusion_convergence/`:
   - `verify_diffusion_convergence_lpi327.py`
   - `check_transfers.py`
   - `roofline.py`
   - `audit_open_dcoder.py`
   - `replay.sh`
   - `DIFFUSION_CONVERGENCE_LPI327_REPORT.md`
   - `SOP27_WHY_PEEL_DIFFUSION_LPI327.md`
3. Create branch `feat/schur-convergence-audit` off `origin/main` and place a clean, self-contained directory in the repo matching its existing conventions (e.g., `analysis/schur_convergence/` or `verification/schur_convergence/` — inspect existing directories first!).
   - Rename files cleanly without internal IDs (e.g., `verify_schur_convergence.py`, `check_transfers.py`, `roofline.py`, `audit_open_dcoder.py`, `replay.sh`, `README.md`).
   - Scrub ANY hardcoded `/home/` paths or internal IDs inside the copied Python/shell scripts so they resolve paths cleanly relative to the repo root (e.g., `Path(__file__).resolve().parents[...]` for `schedules.jsonl` and optional `--model-dir` for `audit_open_dcoder.py`).
   - Keep `README.md` concise, clear, first-principles, and strictly `apros`-compliant:
     - Exact rational survivors (`D4` sequential Woodbury-Schur `32761/20736` vs stale `+25/20736`, `136/136` DDPM/DDIM Schur rows, sharp `1/2` rank-1 off-diagonal PSD repair on `H:F3`, `D7` checkerboard `TV=1/2`),
     - Real `open-dcoder-0.5B` layer-by-layer cache audit (`L0` pre-attention exact `0.0` drift vs `L12` full-row perturbation `71/71`, rank `65..71`, `85.1%/81.9%` rank-8 concentration, `Delta V` `3.25x` `Delta K`),
     - SNR opposite-ranking law (cumulative `1+1/lambda` rising `169/144 -> 25/9` while marginal extra-read `1+sigma^2` falls `313/169 -> 34/25`),
     - Concrete next-step implementation blueprint for this repo: (1) exact Layer-0 pre-attention cache (`0.0` drift), (2) replacing `pact_sites()` positional gap heuristic with a `65x65` sequential Woodbury-Schur downdate selector (`<20 us` CPU), and (3) adding the `2x2` off-diagonal witness to the `H:F3` tightening loop.
4. **Independent Verification Inside the Staged Repo:**
   - Run `bash replay.sh` (all 4 isolated modes `-I -B`, `-I -O -B`, `-I -B -W error`, plus full fault injection) inside the repo checkout and verify:
     - `4/4` byte-identical stdout SHA-256,
     - empty stderr,
     - `11/11` semantic faults caught, `3/3` guard mutants caught, `0` bare `assert`s.
   - Check `rg -n '/home/|LPI-|KG-|SOP-|CS-|AUDIT-|EXP-Q|Track S|astra|claude|gemini|codex|opus|sonnet|hy4' <staged_dir>` returns `0` hits.
   - Run `python3 -I -B ~/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py --dupes` on BOTH the new `README.md` AND the staged PR body (`/tmp/diffusion_pr_body.md`) — BOTH must exit `0`.
   - Run `git status` & `git diff --stat` to confirm `0` stray files, `0` weights, `0` `__pycache__`.
5. Push branch `feat/schur-convergence-audit` and open PR via `gh pr create --repo Moissanite-Labs/diffusion` (check `gh pr list --repo Moissanite-Labs/diffusion` first to avoid duplicates).
6. Re-fetch live PR body via `gh pr view <num> --repo Moissanite-Labs/diffusion --json body -q .body > /tmp/diffusion_pr_live.md` and verify `verify_apros_gate.py --dupes /tmp/diffusion_pr_live.md` exits `0`. Also check `gh pr checks <num> --repo Moissanite-Labs/diffusion` if CI exists.

Write compact `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_DIFFUSION_PR.md` with PR URL, commit SHA, replay SHA-256, fault counts, and `apros` gate results.
