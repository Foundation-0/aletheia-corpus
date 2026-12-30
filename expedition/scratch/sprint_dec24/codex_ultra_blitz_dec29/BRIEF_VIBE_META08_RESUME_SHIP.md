# Resume & Ship PR — `Foundation-0/math0` (Universal Pure-Init Lean Certificate Kernel)

The previous run ALREADY staged `studies/universal-pure-init-cert-kernel/` plus `PR_BODY_meta08.md` and `PR_TITLE_meta08.md` inside `$HOME/.cache/pr_stage/math0-meta08/` on branch `feat/universal-pure-init-cert-kernel`!

Your job is strictly to finish verification cleanly and ship in <= 10 minutes:
1. **Move Stray PR Files Out of Repo Tree:**
   - Move `$HOME/.cache/pr_stage/math0-meta08/PR_BODY_meta08.md` and `PR_TITLE_meta08.md` OUT to `$HOME/.cache/pr_stage/meta08_PR_BODY.md` and `meta08_PR_TITLE.md` so they are NEVER committed into the repo!
   - Inspect `studies/universal-pure-init-cert-kernel/`: confirm 0 `.lake/`, 0 `lake-manifest.json`, 0 `*.log`, 0 `__pycache__`, 0 internal report or critique files, and 0 internal IDs (`META-08`, `Door *`, `LPI-*`, `/home/<user>`, model/vendor/CLI names) inside filenames, `README.md`, `REPORT.md`, or comments.
2. **Verify Lean 4.37.1 + 3-Mode R4:**
   - Run Lean 4.37.1 ONCE under `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh CoreCertKernel'` (check actual module name in `lakefile.lean`). Confirm `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Then DELETE `.lake/` and `lake-manifest.json` before committing!
   - Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`) on the staged verifier if present, confirming byte-identical stdout and `0` bare `assert`s.
3. **Gate Prose (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `studies/universal-pure-init-cert-kernel/README.md` (and `REPORT.md` if present) AND `$HOME/.cache/pr_stage/meta08_PR_BODY.md` until ALL pass `0/0`. Ensure PR body ends with automated-posting disclosure line.
4. **Commit, Push & Open PR on `Foundation-0/math0`:**
   - Verify `git status` shows ONLY `studies/universal-pure-init-cert-kernel/`.
   - Commit cleanly on `feat/universal-pure-init-cert-kernel` (off fresh `origin/main`), push standalone (`git push -u origin feat/universal-pure-init-cert-kernel`), and open PR via standalone `gh pr create -R Foundation-0/math0 --base main --head feat/universal-pure-init-cert-kernel ...`.
   - Verify live PR URL, `headRefOid`, and live PR body via `gh pr view`.
5. **Receipt & Cleanup:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta08_universal_pure_init_lean_kernel/MATH0_META08_PR_RECEIPT.md` with live PR URL, commit SHA, files changed, Lean 4.37.1 receipt, 3x R4 receipt, `apros 0/0` receipt, and cleanup confirmation.
   - Delete `$HOME/.cache/pr_stage/math0-meta08`, `meta08_PR_BODY.md`, and `meta08_PR_TITLE.md` after live verification.
