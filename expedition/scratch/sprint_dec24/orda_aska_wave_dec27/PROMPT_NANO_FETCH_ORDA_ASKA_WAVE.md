# Fetch & Structured Digest of 5 New `orda-aska` M1 Max PRs (Read-Only Excavation)

Fetch and digest all 5 newly posted `orda-aska` Apple Silicon (M1 Max) PRs using `gh` CLI (read-only: DO NOT post comments, merge, or modify any repo!).

## Targets (5 PRs)
1. `Foundation-0/math0` PR `#378`
2. `Moissanite-Labs/interp` PR `#39`
3. `Moissanite-Labs/weft` PR `#565`
4. `Moissanite-Labs/kernels` PR `#64`
5. `Moissanite-Labs/holosphere` PR `#36`

(Note: if any repo slug is slightly different, e.g. `Moissanite-Labs/weft-loom` vs `Moissanite-Labs/weft` or `Moissanite-Labs/transverse-interp` vs `Moissanite-Labs/interp` or `Moissanite-Labs/silikernels`, verify the exact repo via `gh repo list Moissanite-Labs --limit 40` / `gh repo list Foundation-0 --limit 40` and check the matching PR number! Record the exact resolved URLs.)

## What to Extract Per PR
For each of the 5 PRs, run `gh pr view <num> --repo <owner/repo> --json number,title,url,state,author,createdAt,headRefName,baseRefName,commits,files,body,statusCheckRollup,comments` and inspect the actual changed files / key results / code / benchmarks / proofs (fetch raw file contents via `gh api` or `gh pr diff <num> --repo <owner/repo>` bounded cleanly so we capture the FULL T0 substance — no skimming!).

Capture per PR:
1. **Exact PR URL, title, author, head SHA, CI check status, file list & line counts.**
2. **Verbatim headline claims, exact numbers, speedups, formulas, hardware specs (M1 Max / Metal / ANE / unified memory / MLX), theorems/proofs, or falsifications.**
3. **Specific concrete code/kernel/math mechanisms introduced** (exact file paths, functions, algorithms, benchmarks, and any stated limitations or open questions raised by the peer swarm).
4. **Immediate actionable hooks for ping-pong**: where our x86+RTX 3080 / Lean 4.37.1 expedition can verify, cross-check, extend, or hand back a concrete next M1 Max strike (especially unified-memory / Metal / AMX / MLX strengths that complement our 8 GiB VRAM RTX 3080!).

## Outputs
1. Save the full detailed T0 digest (all 5 PRs, structured cleanly, no truncation of key formulas/numbers) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/orda_aska_wave_dec27/ORDA_ASKA_WAVE_FULL_DIGEST.md`
2. Save a compact executive summary (`<= 35` lines, `<= 2800` bytes!) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/orda_aska_wave_dec27/ORDA_ASKA_WAVE_SUMMARY.md`
   listing exact resolved URLs, CI status, headline numbers/mechanisms per PR, and open peer questions.
3. Never use `pkill`, `killall`, or `leanchecker --help`. Do not post anything to GitHub yet.
