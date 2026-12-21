# W18-D2 — Fix Two Pre-Existing Internal-Label Hygiene Matches on Moissanite-Labs/transverse-interp#36

## Objective
In `Moissanite-Labs/transverse-interp` PR `#36` (branch `peels-7-9-swiglu-circuit-map`), `W18-D` noticed that the repository-wide hygiene test still fails on **two pre-existing internal-label matches** in unchanged `W16-A` and `W17-C` reports.

Your job is quick and surgical:
1. Checkout branch `peels-7-9-swiglu-circuit-map` in the existing local clone (check `$HOME/Projects/expedition/scratch/pr_stage_w18d_interp` or `$HOME/Projects/transverse-interp` — **NEVER `/tmp`**).
2. Run the repository's hygiene test suite (`pytest` / whatever test failed in `W18-D`) to identify the exact two internal-label matches in the `W16-A` and `W17-C` reports.
3. Replace ONLY those internal-label strings with clean public-facing prose (preserving every mathematical statement, number, and hash identically).
4. Re-run the FULL repository hygiene & test suite to confirm **100% PASS** (`asserts=0`, `host_paths=0`, `secrets=0`, `WEIGHTS=0`, `py_compile`, `git diff --check`).
5. Commit cleanly (non-force push!) with `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` and push to `origin peels-7-9-swiglu-circuit-map`.
6. Write a compact **`<= 12 lines`** receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18D2_PR36_HYGIENE.md` with exact commit SHA, the two lines fixed, and full test suite PASS verdict.
