# Housekeeping Wave A: Boot Xid Check, `kaizen_mechanical_sync.py` Fix, `wc-showcase` Salvage, & `aletheia-s168` Reconciliation

CPU-only (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU, ZERO Lean, ZERO `rm -rf`, ZERO touching `chabi/`).

## Mandatory Reads First
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/STRANDED_AND_LLAMACPP_AUDIT_RECEIPT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kaizen_delta_18/FINDINGS.md`

## Task 1 — Read-Only Boot & Limine Check (for Raz's Option A `rtd3` command)
- Check `journalctl -k -b 0 2>&1 | grep -c 'NVRM: Xid'` (non-sudo; report exact integer or permission note).
- Check `ls -ld /boot /etc/default/limine /etc/limine-entry-tool.conf 2>&1` and whether Limine config mentions snapshots (read-only; NEVER run `sudo`).

## Task 2 — Fix Repo Watch-List Blind Spot in `kaizen_mechanical_sync.py`
- Inspect `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py` around the repo map (`REPO_SPECS` / `aletheia-corpus` / `f0` / `quant` / `siliconcordat`).
- Check exact local checkout paths under `[REDACTED_SECRET:unix_home_path]/Projects` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish` for `quant`, `siliconcordat`, and `f0` (and verify remote GitHub slugs `Moissanite-Labs/quant`, `Moissanite-Labs/siliconcordat`, `Foundation-0/f0` via `gh repo view`).
- Fix the broken `Moissanite-Labs/f0` slug (should be `Foundation-0/f0`) and add `quant` (`Moissanite-Labs/quant`) and `siliconcordat` (`Moissanite-Labs/siliconcordat`) cleanly to the repo list in `kaizen_mechanical_sync.py`.
- Verify with:
  - `python3 -I -B -m py_compile [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py`
  - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py --skip-corpus --dry-run`
  Confirm exit 0, zero GraphQL `not-found` errors on `f0`, and `quant#216` / `siliconcordat` visible!

## Task 3 — Salvage Stranded Dec-11 Artifacts from `wc-showcase` (`0d014bb`)
- Locate local `wc-showcase` checkout (likely `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/wc-showcase` or `[REDACTED_SECRET:unix_home_path]/Projects/wc-showcase`).
- Inspect commit `0d014bb` (`git show --stat 0d014bb`) and compare against live `Foundation-0/wc-showcase` `main` and open PR `#9` (`gh pr view 9 -R Foundation-0/wc-showcase --json state,files,headRefName,title`).
- Verify `data/wc_multimodal_highn_dec11.json` and `docs/WC_MULTIMODAL_HIGHN_APPENDIX.md` from `0d014bb`:
  - Confirm neither file exists on `origin/main` or PR `#9`.
  - Audit BOTH files carefully for `/home/<user>` paths, secrets, internal IDs (`Track S*`, `SOP-*`, `CS-*`, `EXP-*`, `LPI-*`, `KG-*`, `AUDIT-*`), model/CLI names, or weights. Validate JSON parses cleanly (`json.load`).
  - If `docs/WC_MULTIMODAL_HIGHN_APPENDIX.md` needs light hygiene scrubbing (e.g. removing `/home/` paths or internal IDs while keeping every data number verbatim), sanitize cleanly and pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` if prose.
- Clone `Foundation-0/wc-showcase` to a fresh directory `/tmp/hk_wc_showcase_pr` (using `mktemp -d /tmp/hk_wc_showcase.XXXXXX`), create branch `feat/salvage-dec11-multimodal-highn-appendix`, add the verified salvaged files (+ update `SHA256SUMS` if the repo uses one), push, and open a clean `apros`-gated PR on `Foundation-0/wc-showcase` (`verify_apros_gate.py --dupes` exit 0 pre & post on live PR body; closing footnote `> Automated posting by agentic team with human oversight.`).
- Do NOT destructively delete `0d014bb` in the local checkout yet — just record its exact local branch/SHA and PR URL!

## Task 4 — Back Up & Reconcile `aletheia-s168-velocity-engine` (`26f3c71`, `e7fbbec`, `18` Dirty Files)
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`:
  1. **MANDATORY FULL BACKUP FIRST (ZERO DATA LOSS):** Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/housekeeping_backups/aletheia_s168_20261225/` and save:
     - `git status --short --branch > status.txt`
     - `git log -n 10 --oneline > log.txt`
     - `git diff > dirty_tracked.patch`
     - `git format-patch origin/main..HEAD -o ahead_commits/` (or `git format-patch -2 HEAD -o ahead_commits/`)
     - Copy ALL untracked & modified files verbatim into `files_snapshot/` with a `SHA256SUMS` manifest!
  2. Check live state of `Foundation-0/aletheia` PRs `#171`, `#173`, `#174` (`gh pr view <N> -R Foundation-0/aletheia --json state,title,headRefName,files,mergedAt`) and fetch latest `origin/main` (`git fetch origin`).
  3. Carefully diff ALL 18 dirty files + the 2 ahead commits (`26f3c71`, `e7fbbec`) against `origin/main` AND against open/merged `#171/#173/#174`:
     - Classify every single file as: `IDENTICAL_TO_MAIN`, `COVERED_BY_PR_171_173_174`, or `UNIQUE_UNSHIPPED`.
     - If ANY file is `UNIQUE_UNSHIPPED` with genuinely valuable logic or tests (e.g. `law2b_rescue_guard.py`, `sop12_guard.py`, `tests/test_law2b_rescue_guard_r5.py`, `tests/test_fast_paths_lpi318.py`), test it on a fresh clone `/tmp/hk_aletheia_salvage` off `origin/main` (verify `pytest` / `3x -I` pass, 0 `/home/` leaks, 0 secrets) and open a clean `apros`-gated PR to `Foundation-0/aletheia` (`verify_apros_gate.py --dupes` exit 0 pre & post on live PR body)!
     - ONLY AFTER every unique file is either confirmed superseded by `origin/main` / open `#171/#173/#174` OR pushed to a live PR on `Foundation-0/aletheia` (AND full backup is sealed with `SHA256SUMS` in `housekeeping_backups/aletheia_s168_20261225/`): check whether `[REDACTED_SECRET:unix_home_path]/.local/bin/aletheia` or any live plugin script points into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`!
       - **CRITICAL CHECK:** If live `~/.local/bin/aletheia` uses `aletheia-s168-velocity-engine` directly, verify `aletheia diagnose` & tests pass on `origin/main` BEFORE syncing that checkout; if switching to `origin/main` would break any live hook/CLI that depends on `#171/#173/#174` features not yet merged into `main`, DO NOT reset `aletheia-s168-velocity-engine` — keep the runtime working cleanly and report the exact dependency! If `origin/main` passes `aletheia diagnose` & all hooks 100%, cleanly sync the checkout on a clean branch matching `origin/main` so `dirty=0`!

## Deliverable
Write concise (`<=40L`) receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/HOUSEKEEPING_INFRA_RECEIPT.md` covering:
1. Boot `NVRM: Xid` count + Limine/boot check.
2. `kaizen_mechanical_sync.py` patch + dry-run verification.
3. `wc-showcase` salvaged PR URL + `apros` exit 0 pre & post + file checksums.
4. `aletheia-s168-velocity-engine` backup SHA, per-file classification (`18` dirty + `2` ahead), live PR URL (if unique work salvaged), and final checkout cleanliness + `aletheia diagnose` status.
