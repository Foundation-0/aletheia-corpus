# Task: Patch `kaizen_mechanical_sync.py` Manifest Noise + Triage `aletheia-s168-velocity-engine` Dirty Tree (H4=0, ZERO GPU, ZERO Destructive Git)

STRICT RULES:
- ZERO GPU, ZERO `lake build`, ZERO Claude (`H4=0`), ZERO destructive git operations (`git reset`/`checkout --`/`clean`) on any repo!
- Do NOT push anything.

## Part 1: Patch `kaizen_mechanical_sync.py`
Target file: `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py`
Read the relevant delta-manifest and repo-listing sections first, then make two clean, surgical upgrades:
1. **Filter build/log noise from `new_files` list in `cartography/kaizen_delta_manifest.json`:**
   - Skip paths whose path components include `generated`, `obj`, `__pycache__`, `.lake`, `node_modules` OR whose extension is `.log`, `.o`, `.a`, `.so`, `.bin`, `.elf`, `.pt`, `.pth`, `.safetensors`, `.gguf` (plus extensionless compiled ELF binaries >1 MiB if checked via magic `\x7fELF` or simple size/exec check) from the verbose `new_files` list, while recording `new_files_raw_count` and `new_files_filtered_noise` in the manifest JSON and summary line so nothing is silently hidden!
2. **Emit unambiguous repo paths in manifest/summary:**
   - Ensure `dirty_repos` and `unpushed_checkouts` include relative paths from `[REDACTED_SECRET:unix_home_path]/Projects` (or repo subpath like `expedition/publish/aletheia-s168-velocity-engine`) rather than bare basename only, so future `kaizen-delta` runs don't waste turns searching for `publish/` repos.
3. **Verify `3×` R4 parity + zero regressions:**
   - Run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `kaizen_mechanical_sync.py --dry-run --skip-corpus` (note: `--dry-run` must NOT overwrite the watermark!). Confirm exit 0 on all 3 modes and verify zero bare `assert`s or warnings introduced.

## Part 2: Read-Only Triage of `aletheia-s168-velocity-engine` (18 dirty files, +2/-53)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` READ-ONLY (`git status -sb`, `git branch -vv`, `git log --oneline -n 5 HEAD..origin/main`, `git log --oneline -n 5 origin/main..HEAD`, `git diff --stat`) and determine:
- What are the 2 ahead commits vs the 53 behind commits on `origin/main`?
- What are the 13 modified + 5 untracked files? Are they obsolete/merged already or real unshipped work?
- Recommend the exact safe cleanup command(s) WITHOUT executing them.

## Receipt
Write a compact (`<=28` lines) receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/KAIZEN_SYNC_PATCH_RECEIPT.md` covering Part 1 diff + `3×` R4 verification and Part 2 triage + recommended safe cleanup.
