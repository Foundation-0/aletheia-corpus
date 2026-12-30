# Surgical Resume-Ship: C09 Fast Matrix Multiplication Wave-2 (`Foundation-0/math0`)

## Existing Staged State (Already Prepared!)
- Staged repo clone: `$HOME/.cache/pr_stage/math0-c09` (branch `feat/fmm-wave2-circuit-reductions`)
- Staged untracked study dir: `studies/fmm-wave2-circuit-reductions/`
- Staged PR text drafts: `pr_title.txt` and `pr_body.md` (DO NOT commit these two files into git; move them outside the clone or delete after `gh pr create`!)
- Source workdir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c09_fmm_rank_oblique_wave2`

## Steps (Fast Clean Verification & PR Ship)
1. Inspect `studies/fmm-wave2-circuit-reductions/` inside `$HOME/.cache/pr_stage/math0-c09` (confirm ZERO `.lake/`, `lake-manifest.json`, `*.olean`, `__pycache__`, `*.log`, or internal report files).
2. Re-run 3x R4 Python verification (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`) on the exact staged scripts and confirm byte-identical outputs & zero bare `assert`s.
3. If there is a Lean project inside `studies/fmm-wave2-circuit-reductions/`, confirm pure-`Init` (0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) and run `lake build` + `leanchecker --fresh` under `flock` on `$HOME/.cache/aletheia-pools/lean.lock` (or `host_resource_guard.py --exec --pool lean`), then remove `.lake/` and `lake-manifest.json` before committing.
4. Generate fresh `SHA256SUMS` covering all committed study files and verify `sha256sum -c SHA256SUMS` RC=0.
5. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `studies/fmm-wave2-circuit-reductions/README.md`, `pr_title.txt`, and `pr_body.md` (`0/0` failures; zero em dashes, zero `@`-mentions, zero internal IDs/host paths/model names; end `pr_body.md` with plain-text automated-workflow disclosure).
6. Move `pr_title.txt` & `pr_body.md` out of the repo dir (e.g., to workdir), `git add studies/fmm-wave2-circuit-reductions/`, commit cleanly, push branch `feat/fmm-wave2-circuit-reductions`, open PR on `Foundation-0/math0` via `gh pr create`, verify live `headRefOid` & live PR body via `gh pr view` + `apros`, delete `$HOME/.cache/pr_stage/math0-c09`, and write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c09_fmm_rank_oblique_wave2/MATH0_C09_PR_RECEIPT.md`.
