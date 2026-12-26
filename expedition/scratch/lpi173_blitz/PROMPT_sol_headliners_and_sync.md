You are a fast, exact technical documentation, `site/records.json` aggregation, and corpus-sync specialist running under Codex (`gpt-6.2-sol`).

### Task 1 — Aggregate All Today's Live Breakthroughs into `Foundation-0/math0#200` (`site/records.json` `headliners`)
1. Fetch the open PR `Foundation-0/math0#200` branch (check `gh pr view 200 --repo Foundation-0/math0 --json headRefName,baseRefName`) and clone `Foundation-0/math0` onto DISK at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_headliners_sync_201_243`
   Check out the branch of PR `#200` (or create a clean branch off `main` ONLY if `#200` is already merged — verify via `gh pr view 200 --repo Foundation-0/math0 --json state,headRefName`!).
2. List ALL open/merged PRs `#201` through `#243` on `Foundation-0/math0` via `gh pr list --repo Foundation-0/math0 --state all --limit 60 --json number,title,url,headRefName,state` and read all local `HEADLINER_ENTRY.json` / `HEADLINER_ENTRIES.json` files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/`.
3. Update `site/records.json` `headliners` array (respecting the exact schema validated by `python3 -I -B site/build_site.py --check` or `build_site.check_records` — inspect `site/build_site.py` first!) to include EVERY genuine breakthrough PR from `#201` through `#243` with its exact live `https://github.com/Foundation-0/math0/pull/<N>` URL, concise `apros` prose (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`), ZERO duplicates, and ZERO leaks (no `[REDACTED_SECRET:unix_home_path]`, no internal IDs `LPI-*`/`SOP-*`/`CS-*`/`EXP-*`/`cloud*`/`neon*`/`duo*`/`sol*`/`astra*`, no model/CLI/vendor names).
4. Run the site validator (`build_site.py` / `check_records`) and confirm 0 errors!
5. Commit cleanly onto the staging clone with `git -c user.name="Ahraz Arifuddin" -c user.email="ahraz.arifuddin@gmail.com" commit -m "..."`. **DO NOT PUSH!** Report the exact branch name, staging clone path, commit SHA, and count of `headliners` entries.

### Task 2 — Update Local Living Ledgers & Rule-8 Sync Check
1. Append a clean, concise entry for `LPI-176` (Full Codex Blitz: 42 kernel-verified PRs live today `#201`–`#243` + `continuum#90`, including Towell's 4th Conjecture settled for all $k \ge 1$ `#213/#222/#230`, 4 Open Erdős Problems `#224`, Grand Convergence `#231` 168 Lean thms, $K_5/K_6/K_7$ Ramsey multiplicity records `#206/#239`, Hilbert-Book full spectrum `#212/#226/#232`, Unilateral Case-4 Möbius `#241`, Belyi degree-18 tower obstruction `#240`, Sub-7.65 rational `abc` `#214`) to:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`
2. Run a secret-scrubbed dry-run check of `aletheia-corpus` compilation/sync status (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/` for the corpus compiler script and run `--verify-only` if present — DO NOT push to remote; report exact command/status so coordinator can push standalone if ready).

Write a `<=18`-line summary to your `-o` file with: `#200` state & branch, staging path, commit SHA, headliner count before→after, validator PASS/FAIL, ledger update status, and corpus sync status.
