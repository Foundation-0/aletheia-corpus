# PR Shipper Brief — Function-Field Divisor Sharpness, Scaled Kannan & Exact-Rational Abstract-Interpretation Verifier -> Foundation-0/math0

You are a meticulous, zero-slop release engineer shipping a verified mathematics & formal-verification package to `Foundation-0/math0` via a clean pull request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door64_bio_blood_divisor_tangential`
- Key report: `DOOR64_TANGENTIAL_PORTALS_REPORT.md`
- Lean 4.37.1 source: `RationalAbsIntSoundness.lean` (`19 KiB`, pure-`Init`)
- Verifiers & proof notes: `run_r4_all.py`, `verify_divisor_kannan_exact.py`, `tensor_continuum_absint.py`, `verify_biorxiv_audit.py`, `ABSINT_PROOFS.md`, `BLOOD_AUDIT.md`, `DIVISOR_PROOFS.md`, `SCALED_AUDIT.md`, `TOC_BOUNDS.md`, `receipts/`

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/math0-door64/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/math0-door64` completely after verifying the live PR!
2. **NO third-party copyrighted PDFs or `.log` files in git:**
   - Exclude `astra_ultra_door64.log` completely!
   - Inspect `sources/`: DO NOT commit downloaded third-party PDFs (such as Ben-Aroya–Ta-Shma PDF or `scaled-kannan.pdf`) or third-party cloned code if copyrighted/large! Keep only original scripts, proof notes, JSON receipts/SHA-256 provenance records, and original Lean code. Check whether `verify_divisor_kannan_exact.py` or `verify_biorxiv_audit.py` reads anything in `sources/`; if it only checks metadata JSON or small public metadata receipts (non-PDF), keep only non-copyrighted JSON receipts or adjust path checks cleanly so offline replay (`run_r4_all.py`) passes `RC=0` with zero missing files and zero copyrighted PDFs committed!
3. **Inspect repo layout first:** Clone `https://github.com/Foundation-0/math0.git`, inspect recent PRs (`#464/#465/#466`) and Lean layout (`lakefile.toml` / `lakefile.lean`), and place:
   - The verification suite, proof notes, receipts, and clean public `README.md` under an idiomatic path (e.g., `certificates/divisor_kannan_rational_absint/`).
   - `RationalAbsIntSoundness.lean` in the repo's Lean package directory so `lake build` compiles it cleanly.
4. **Compile & Kernel-Check `RationalAbsIntSoundness.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap the Lean build + `leanchecker --fresh` in:
     `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Run `lake build` AND `"$HOME/.local/bin/leanchecker" --fresh <ModuleName>` (`RC=0`), auditing `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`.
   - Fix any minor Lean `4.37.1` syntax/elaboration hiccups cleanly without weakening any theorem statement. If compilation passes with `RC=0`, update the Lean status in `README.md` from `uncompiled_source` to verified Lean `4.37.1` + `leanchecker --fresh RC=0` (with exact theorem count).
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py` (confirming `-I -B`, `-I -O -B`, `-I -B -W error` all pass with byte-identical receipts and `0` bare `assert`s).
   - Regenerate a clean `SHA256SUMS` covering all tracked files in the staged package and verify `sha256sum -c SHA256SUMS` passes `RC=0`.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (IMPORTANT: replace `# Door 64 · Tangential portals` and any `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), ALL `/home/<user>` paths, ALL model/CLI/vendor names, ALL em dashes (`—`), and ALL `@`-mentions from every committed file, PR title, and PR body!
   - Run `verify_apros_gate.py --dupes --strict` and confirm `0` failures on `README.md`, PR title, and PR body.
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push a clean branch (e.g., `feat/divisor-sharpness-scaled-kannan-rational-absint`) and open the PR on `Foundation-0/math0` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/math0 --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/math0-door64`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door64_bio_blood_divisor_tangential/MATH0_DOOR64_PR_RECEIPT.md` containing: live PR URL, commit SHA, branch name, Lean build & `leanchecker --fresh` verdict + theorem count, R4 parity & `SHA256SUMS` verdicts, `apros` `0/0` verdict, and cleanup confirmation.
