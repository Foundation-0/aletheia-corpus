# W18-C2 — Finish Staged Foundation-0/math0 Draft PR (W16-C + W15-A3 + W15-B3 Budnitz + W17-D DAZE Math Audit)

## Objective
`W18-C` already staged all 8 files for `W16-C` (`1,245/1,245` exact matmul) + `W15-A3` (`IsCutBessel` / Collatz `n=25, m=2/7` / $K_{64}$ `1,953/1,953` cycles) cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18c_math0/studies/exact-matmul-number-theory-audits/`, and only timed out because it tried to re-run the slow 15-minute `1,245`-scheme `Fraction` sweep 3×.

Your job is FAST (`<= 3 minutes`), clean, and captures ALL remaining uncaptured math from Waves 15–18 into this single `Foundation-0/math0` Draft PR per PI directive `LPI-218`:

1. **Clean the existing stage:**
   - Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18c_math0`
   - Remove the untracked `.w18c_runs/` directory completely (`rm -rf .w18c_runs`).
   - **DO NOT** re-run the slow `1,245`-scheme `Fraction` reference sweep! Only verify stored `matmul_summary.json` / `verify_matmul.py` (`py_compile`, `0` bare `assert`s) and run the fast (<5s) `collatz_probe.py` & `verify_k64.py` in `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).

2. **Add remaining uncaptured math from Waves 15–17 into clean sibling subdirectories (or files) under `studies/exact-matmul-number-theory-audits/`:**
   - **`W17-D` (DAZE `12-19` mathematical audit & exact verifiers):**
     - Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w17d_daze_12_19/` (`verify_w17d_daze_12_19.py`, `REPORT_W17D_DAZE_12_19_PEEL.md`, `SOP27_WHY_PEEL_W17D_DAZE_12_19.md`, `LEAN_SHAPE_W17D.txt`, `SHA256SUMS`).
     - **PRIVACY SCRUB MANDATORY:** Do **NOT** copy raw peer images/screenshots (`*.jpg`/`*.png`), do **NOT** copy raw private tarballs (`*.tar.gz`), do **NOT** include `/home/<user>` paths, personal emails, private chat quotes, or raw filenames pointing to private home directories! Keep ONLY the pure mathematical audit, quantifier counterexample (`K => L` does not imply `Z => L`), exact arcsine vs uniform-square Bessel/erf moment split, catenoid curvature proof, and self-contained Python verifier (`verify_w17d_daze_12_19.py` — scrub any hardcoded `[REDACTED_SECRET:unix_home_path]` paths or skip missing external archive gracefully so standalone exact checks pass `3× R4`!).
   - **`W15-B3` (Budnitz Schur-complement / determinant exact verification, if not already captured in `REPORT.md` or `math0` `main`):**
     - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W15B3_FULL_MATMUL_BUDNITZ_SCHUR.md` and `origin/main` of `math0`; if any Budnitz exact math verification isn't yet in `math0` or `REPORT.md`, add its clean exact verifier & summary cleanly too!
   - Update `studies/exact-matmul-number-theory-audits/README.md` and `VERIFICATION.md` cleanly to index every component with honest Law-4 scope tags (exact-verified vs `OPEN` Lean replay / external corpus).

3. **Strict Pre-Push Audit:**
   - AST check: `0` bare `assert`s across ALL added `.py` files
   - `rg -n '/home/|chabi|BEGIN .* PRIVATE KEY|ghp_|hf_'` across all staged files = `0` matches
   - `WEIGHTS=0` (no `.pt`, `.bin`, `.safetensors`, `.tar.gz`, `.jpg`, `.png`, `.pdf`)
   - `py_compile` PASS on all `.py` files; `git diff --cached --check` PASS
   - `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) PASS on fast self-contained verifiers (`collatz_probe.py`, `verify_k64.py`, and standalone exact checks of `verify_w17d_daze_12_19.py`).

4. **Commit, Push & Open Draft PR:**
   - Exact author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`
   - Push branch cleanly (`git push -u origin HEAD`, NO force-push!)
   - Open Draft PR on `Foundation-0/math0` (`gh pr create --draft ...`)
   - Write a **`<= 18 lines`** receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18C2_MATH0_PR.md` with PR URL, branch, commit SHA, file count, fresh `3× R4` verifier SHAs, and audit counts (`asserts=0`, `host_paths=0`, `secrets=0`, `WEIGHTS=0`).
