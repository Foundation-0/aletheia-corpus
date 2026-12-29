# Ship `studies/init-lean-437-sft-miner/` to `Foundation-0/math0`

**CRITICAL HARNESS RULE:** NEVER call `self.wait`; run synchronous bash commands only (use `sleep` loops only if polling GitHub Actions for <= 180s).
**GIT AUTHOR:** `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By` trailers).
**WORKING CLONE PATH:** Clone into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/ship_work/math0` (NEVER `/tmp`). Delete `ship_work/` ONLY AFTER PR is live, verified, and receipt is written.

## Task
Open a clean pull request on `Foundation-0/math0` (branch `feat/init-lean-437-sft-miner`) adding the verified `Init`-only Lean 4.37.1 proof-exercise miner from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/deliverable/` under `studies/init-lean-437-sft-miner/`, linking the live public Hugging Face dataset **`https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v1`** (revision SHA `5f2ccdb97ab79d126e642d3e75a18f6ac0b9f848`).

## Exact Steps
1. **Fresh Clone & Branch:**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/ship_work && mkdir -p [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/ship_work`
   - `gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/ship_work/math0 -- --depth 1`
   - `cd .../ship_work/math0 && git checkout -b feat/init-lean-437-sft-miner`
   - Inspect root `README.md`, `SHA256SUMS`, and one existing `studies/*/` directory to match exact repo conventions.
2. **Copy Deliverable & Clean Caveat 2 (ONLY inside the clone — never mutate the source deliverable!):**
   - Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/deliverable/` -> `studies/init-lean-437-sft-miner/`.
   - Ensure ZERO `__pycache__/`, `*.pyc`, `.lake/`, `.DS_Store`, or data/parquet blobs are copied (`WEIGHTS=0`, code + docs + small JSON summary/manifests only — check `du -sh studies/init-lean-437-sft-miner/` is small, `< 5 MiB`).
   - Check for any relative `../` workspace paths (Blinded Audit Gate-2 Caveat 2 noted 3 `../` references in `RUN.md` / script defaults pointing to sibling scratch folders) AND any `/home/` or internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`, `PLAY1-3`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`).
   - Replace any scratch-relative `../` defaults with clean CLI flags / repo-relative paths (`studies/lubell-forbidden-triple-rigidity/lean` and `studies/eim1-exact-certificates/lean`, or explicit `--corpus-root` CLI args) so the study is 100% self-contained inside `Foundation-0/math0`.
   - Update `studies/init-lean-437-sft-miner/README.md` (and `RUN.md` if present) to link the live public Hugging Face dataset:
     - Dataset URL: `https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v1`
     - Revision SHA: `5f2ccdb97ab79d126e642d3e75a18f6ac0b9f848`
     - Upstream study PR provenance: `Foundation-0/math0#439` (`f8dc5e401f850b96ea20ad095d327e1253dafb0a`) and `Foundation-0/math0#442` (`81d87427ad5e90657ff5e62c84e867b4bb136433`).
   - **Re-run all miner unit tests in all 3 R4 modes** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) inside `studies/init-lean-437-sft-miner/` AFTER your cleanup to confirm 100% PASS and zero bare `assert`s!
   - Regenerate `studies/init-lean-437-sft-miner/SHA256SUMS` (`LC_ALL=C`, self-excluded) and verify `sha256sum -c SHA256SUMS` = 100% OK.
3. **Update Root `README.md` & Root `SHA256SUMS`:**
   - Add one clean, concise entry for `studies/init-lean-437-sft-miner/` in root `README.md` matching existing style (no duplicate lines, no internal IDs, no em dashes).
   - Regenerate root `SHA256SUMS` using the repo's exact convention (match existing format/exclusions by checking `head -n 10 SHA256SUMS` and `tail -n 10 SHA256SUMS` first!) and verify `sha256sum -c SHA256SUMS` = 100% OK.
4. **Strict Pre-Push Gates (ALL MUST PASS):**
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict studies/init-lean-437-sft-miner/README.md` -> `0` failures, `0` warnings! (Also run on `RUN.md` if present and on root `README.md`!)
   - Leak scan across `git diff` and `studies/init-lean-437-sft-miner/`: `0` hits for `/home/`, `shahid` (outside git author metadata), secrets, `../`, or internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `PLAY1`, `PLAY2`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`).
   - Run any existing repo test suite (e.g. `npm test` / `pytest` / CI checks if present in `.github/workflows/`) to verify zero regressions.
5. **Commit, Push, Open PR, Verify Live & CI:**
   - Commit with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`).
   - Verify `git archive HEAD studies/init-lean-437-sft-miner/ | tar -xC <tmp_verify_dir>` passes `sha256sum -c SHA256SUMS` 100% OK.
   - Draft PR body in `ship_work/pr_body.md`, pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ship_work/pr_body.md` (`0/0`!), zero em dashes, zero internal IDs.
   - `git push -u origin feat/init-lean-437-sft-miner`
   - `gh pr create --repo Foundation-0/math0 --base main --head feat/init-lean-437-sft-miner --title "..." --body-file ship_work/pr_body.md`
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body > ship_work/live_pr_body.md` and run `verify_apros_gate.py --dupes --strict ship_work/live_pr_body.md` (`0/0`!).
   - Poll `gh pr checks <num> --repo Foundation-0/math0` synchronously (up to 180s) until CI / CodeQL / Pages checks finish and report exact check states.
   - Write concise receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/NANO_SHIP_LEAN_SFT_MINER_RECEIPT.md` with PR URL, commit SHA, R4 3-mode test counts, `SHA256SUMS` + `git archive` counts, `apros` 0/0 results, live HF link check, and CI check statuses. Then clean up `ship_work/`.
