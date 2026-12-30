# Publish 16-Site Exact Kagome Certificate to HF Dataset + Ship Lean PR to Foundation-0/physics0

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean builds. Read these skills BEFORE staging or writing any external prose:
- `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md`
- `$HOME/.agents/skills/hf-cli/SKILL.md`
- `$HOME/.agents/skills/apros/SKILL.md`

Source directory (read-only reference, DO NOT modify or delete source files):
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/`

## Key Verified Results to Report Honestly (NO Internal IDs in Public Text!)
- Infinite 2D kagome nearest-neighbour spin-1/2 Heisenberg antiferromagnet (and every periodic $L \times L$ rhombic torus with $L \ge 6$, $J = 1$):
  exact-arithmetic lower bound
  `e0 >= -445942291 / 1000000000 = -0.445942291`
  (unrounded exact rational certificate: `-2923371010466575 / 6555491752645368`).
- Comparison benchmarks (report exact signed differences):
  - Improves on the 14-site exact certificate in `Foundation-0/physics0#32` (`-0.447865601`) by `+0.001923310`.
  - Improves on the `-0.446080` numerical-SDP boundary (`lefttosolve2/open-math-agents` PR 382474) by `+0.000137709`.
  - Improves on the archived 16-site numerical proposal (`-0.445996`, `lefttosolve2/open-math-agents` commit `d976b0a231cf08ae7b95e62f0f55e8519d516ae0`, PR 359114) by `+0.000053709`.
  - Consistent with published DMRG (`Depenbrock, McCulloch, and Schollwoeck`, arXiv:1205.4858, `-0.4386(5)`) and variational upper bound (`Yan, Huse, and White`, arXiv:1011.6114, `-0.4332`).
- Provenance: explicitly credit `jjoshua2` and collaborators (`lefttosolve2/open-math-agents`) for the 16-site cluster geometry and starting coefficients; explain clearly that this package refines the coefficients (68 double-precision iterations with fixed overlap operators) and provides an independent zero-float integer/rational Cholesky verification (`19,305` strictly positive integer pivots across 25 symmetry/spectral blocks, `24/24` mutations rejected with empty stderr, `3x R4` byte-identical).
- Companion artifact: integer-only 12-site star sum-of-squares handoff (`lean_handoff_kagome.json` + `verify_handoff.py`) — run `verify_handoff.py` under `3x R4` to record its exact certified lower bound too.

## Strict External Writing & Hygiene Rules (MUST PASS 0/0!)
Run the apros gate script on EVERY external text file (`HF README.md`, `physics0 README.md`, staged PR body, and re-fetched live PR body):
`python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>`
- MUST report `0` errors / `0` warnings (`0/0`)!
- ZERO internal IDs anywhere in public files, filenames, comments, commit messages, or PR body: scrub `ASTRA-7`, `ASTRA`, `OPUS-11`, `OPUS`, `VIBE`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`, `EXP-Q*`, `Door *`, `Braid *`, `B3`, `R4` jargon where unexplained (explain three CPython replay modes `-I -B`, `-I -O -B`, `-I -B -W error` plainly).
- ZERO em dashes (`—`), ZERO en dashes if flagged, ZERO `@`-mentions (use plain usernames in backticks like `` `jjoshua2` ``), ZERO `/home/<user>` or local filesystem paths, ZERO model/vendor/CLI names.
- End the GitHub PR body with exact closing line:
  `Posted via an automated research workflow on behalf of ahrazzle.`
- Notice `ASTRA07_KAGOME_BEAT_446_REPORT.md` has internal IDs (`ASTRA-7`, `OPUS-11`) in headings — DO NOT copy it verbatim with internal IDs into HF or GitHub! Write clean public `README.md` (and clean `PROOF_NOTES.md` if desired) strictly free of internal IDs and passing `verify_apros_gate.py --dupes --strict` `0/0`.

## Step 1 — Publish Binary Certificate Pack to Public Hugging Face Dataset (`SOP-13`)
1. Stage cleanly under `$HOME/hf-releases/kagome-heisenberg-16site-exact-cert/` (NEVER inside `$HOME/Projects/expedition/`):
   - Copy `certificate/` (all 51 files: `meta.json` + 50 `.bin` files, ~170 MB), `verify_kagome_exact.py`, `mutations.py`, `run_r4.py`, `test_packed.py`, `verify_handoff.py`, `lean_handoff_kagome.json`, `check_estimates.py`, `search/`.
   - Scrub any internal IDs (`ASTRA-7`, `OPUS-11`) or `/home/` paths from comments/print headers in staged Python files ONLY if present WITHOUT changing verification logic — wait: inspect `verify_kagome_exact.py`, `mutations.py`, `run_r4.py`, `verify_handoff.py` first (`grep -rnE "ASTRA|OPUS|/home/"`). If `run_r4.py` prints `"Full ASTRA-7..."`, keep `verify_kagome_exact.py` byte-identical if clean (verify!) and scrub `run_r4.py` print banner cleanly (then re-run `3x R4` to record exact new digests!).
   - Generate `SHA256SUMS` covering every file in the staged HF release directory (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
   - Write HF Dataset Card `README.md` with valid YAML frontmatter (`license: mit`, `task_categories: [other]`, `tags: [condensed-matter, quantum-many-body, kagome, heisenberg, exact-arithmetic, sum-of-squares, formal-verification]`, `pretty_name: Exact-Arithmetic 16-Site Kagome Spin-1/2 Heisenberg Ground-State Lower Bound Certificate`) and clean `apros 0/0` prose (strip YAML frontmatter when testing body if the script dislikes YAML, or test both full file and body — ensure `0/0`!).
   - Check `aletheia-hf-publish` audit checks (zero secrets, zero host paths, zero internal IDs, exact license, exact SHA256SUMS).
2. Create/upload to public Hugging Face dataset repo `ahrazzle/kagome-heisenberg-16site-exact-cert` via `$HOME/.local/bin/hf`:
   - `hf repo create ahrazzle/kagome-heisenberg-16site-exact-cert --repo-type dataset --exist-ok`
   - `hf upload ahrazzle/kagome-heisenberg-16site-exact-cert "$HOME/hf-releases/kagome-heisenberg-16site-exact-cert" . --repo-type dataset --commit-message "Publish 16-site exact kagome Heisenberg certificate (-0.445942291)"`
3. Independently verify the uploaded HF dataset:
   - Check remote commit SHA & file list via `hf` CLI or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi().list_repo_files("ahrazzle/kagome-heisenberg-16site-exact-cert", repo_type="dataset")`). Confirm all 51 `certificate/` files + `SHA256SUMS` + `README.md` + scripts are live!

## Step 2 — Ship Lean, Fresh-Clone Verified PR to `Foundation-0/physics0` (ZERO 170 MB Blobs in Git!)
1. Inspect existing layout of `Foundation-0/physics0` and PR `#32`:
   - Clone into `$HOME/.cache/pr_stage/physics0_kagome_16site` (NEVER `/tmp`!).
   - Check `gh pr view 32 --repo Foundation-0/physics0 --json title,files,url` to match repository conventions and cross-reference `#32`.
   - Create branch `feat/kagome-16site-exact-bound` from `main`.
2. Create directory `studies/kagome-heisenberg-16site-exact/` (or match exact folder convention used by `#32`!) containing ONLY lightweight text/code/JSON files (`< 2.5 MB` total in git — **DO NOT commit `certificate/*.bin`!**):
   - `README.md` (`apros 0/0`, linking `https://huggingface.co/datasets/ahrazzle/kagome-heisenberg-16site-exact-cert` and `#32`)
   - `verify_kagome_exact.py`, `mutations.py`, `run_r4.py`, `test_packed.py`, `verify_handoff.py`, `check_estimates.py`, `search/`
   - `certificate/meta.json` (7.1 KB)
   - `lean_handoff_kagome.json` (1.3 MB)
   - `fetch_and_verify.sh` (executable POSIX/bash script that downloads `certificate/*.bin` from `https://huggingface.co/datasets/ahrazzle/kagome-heisenberg-16site-exact-cert`, verifies `sha256sum -c CERTIFICATE_SHA256SUMS`, and runs `python3 -I -B verify_kagome_exact.py`)
   - `R4.txt` (updated from fresh `3x` replay of the staged clean scripts!), `MUTATIONS.txt` (`24/24` rejected with empty stderr), `HANDOFF_R4.txt` (`3x` replay of `verify_handoff.py`)
   - `CERTIFICATE_SHA256SUMS` (exact SHA-256 of all 51 files in `certificate/`, matching the HF dataset byte-for-byte!)
   - `SHA256SUMS` (exact SHA-256 of every git-tracked file in this study directory, excluding `SHA256SUMS` itself)
   - `LICENSE` (MIT, matching repo)
3. Verify EVERYTHING before pushing:
   - Temporarily symlink or point `verify_kagome_exact.py` at `$HOME/hf-releases/kagome-heisenberg-16site-exact-cert/certificate` (without leaving any symlink in git!) OR run `verify_kagome_exact.py` and `mutations.py` on a staged copy containing the fetched `.bin` files:
     - Confirm `verify_kagome_exact.py` passes `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identically, `0` stderr, `19,305` positive pivots, `e0 >= -445942291/1000000000 = -0.445942291`!
     - Confirm `mutations.py` rejects `24/24` with empty stderr!
     - Confirm `verify_handoff.py` passes `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identically!
     - Confirm AST scan: `0` bare `assert`s, `0` `float` in exact verifiers!
     - Confirm `git status` shows ZERO `.bin` files, ZERO `__pycache__`, total tracked study size `< 3 MB`!
     - Confirm `grep -rnE "ASTRA|OPUS|VIBE|SOP-|LPI-|CS-|/home/|shahid" studies/kagome-heisenberg-16site-exact/` returns ZERO matches!
     - Confirm `verify_apros_gate.py --dupes --strict` returns `0/0` on `README.md` AND staged PR body!
4. Commit, push branch `feat/kagome-16site-exact-bound`, open PR on `Foundation-0/physics0`, re-fetch live PR body with `gh pr view <NUM> --repo Foundation-0/physics0 --json body --jq .body` and verify `verify_apros_gate.py --dupes --strict` `0/0` on the live PR body!
5. Fresh-clone verify from `origin/feat/kagome-16site-exact-bound` into `$HOME/.cache/pr_stage/physics0_kagome_16site_verify`:
   - `sha256sum -c SHA256SUMS` RC=0,
   - `3x` replay of `verify_handoff.py` byte-identical,
   - test `fetch_and_verify.sh` download check (at least verify `certificate/meta.json` + one `.bin` or full download from HF matches `CERTIFICATE_SHA256SUMS`!).
6. Clean up `$HOME/.cache/pr_stage/physics0_kagome_16site` and `$HOME/.cache/pr_stage/physics0_kagome_16site_verify` (KEEP `$HOME/hf-releases/kagome-heisenberg-16site-exact-cert/` as our SOP-13 staging archive!).

## Step 3 — Write Compact Receipt (`<= 60 lines`)
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/ASTRA07_HF_AND_PHYSICS0_SHIP_RECEIPT.md` with:
- HF dataset URL, commit SHA, remote file count, `SHA256SUMS` status, `apros` score (`0/0`)
- `Foundation-0/physics0` PR URL, branch, commit SHA, tracked file count & size, `verify_kagome_exact.py` `3x R4` SHA-256, `mutations.py` count (`24/24`), `verify_handoff.py` certified lower bound + `3x R4` SHA-256, fresh-clone verification status, `apros` score (`0/0` on README, staged PR body, live PR body)
- Confirmation that `$HOME/.cache/pr_stage/physics0_kagome_16site*` was deleted cleanly.
