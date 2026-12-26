# W18-COPS-PR — Rebase, Re-Verify & Post Blinded-PASS `1337isnot1337/cops` Lean 112 PR (`opencode/subq-savant-1.4-free`)

## Context (`LPI-145` / User Requests #54 & #62 — Pre-Cleared Collaborator Repo!)
Earlier we implemented and blinded-audited (`VERDICT=PASS`) a Python + C17 Lean 112 declaration coverage fix for our collaborator's repo **`1337isnot1337/cops`**:
- Local repo & branch: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/ml_wave_dec20/cops_repo` (`fix/lean-112-declaration-coverage`, commit `8b21e95cde7b0a70f9669656f4eb539a26409c3c`)
- Receipts: `RECEIPT_STAGE_COPS_PR.md` + `RECEIPT_AUDIT_COPS_PR_BLINDED.md` (`VERDICT=PASS`, `make -B all` 0 warnings, `41/41` tests `3× R4` PASS, Python==C17 byte-identical!).
- Raz explicitly asked us to check why it hadn't been posted yet and send PRs back to `1337isnot1337/cops` (`apros` voice mandatory!).

## Execution Plan (Verify Upstream Freshness First — Zero Redundant PR!)
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** (`SOP-24`) AND read `CONTRIBUTING.md` (if present in `1337isnot1337/cops`) AND `RECEIPT_STAGE_COPS_PR.md` + `RECEIPT_AUDIT_COPS_PR_BLINDED.md`.
2. **Stage in a fresh working directory** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18_cops_pr` (NEVER `/tmp`!):
   - Fetch latest `https://github.com/1337isnot1337/cops` `main` (`git fetch upstream main` or clone fresh + fetch `8b21e95cde7b` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/ml_wave_dec20/cops_repo`).
   - **Check upstream `main` first:** inspect `src/cops_local_reads.py` and `native/text.inc` on latest `1337isnot1337/cops:main` + recent merged/open PRs (`gh pr list -R 1337isnot1337/cops --state all --limit 30`). If `1337isnot1337` ALREADY landed equivalent Lean 112 declaration coverage on `main`, STOP cleanly, do NOT open a redundant PR, and report `ALREADY_UPSTREAM` in the receipt!
3. **If still needed on latest `main`:**
   - Cherry-pick / rebase `8b21e95cde7b` cleanly onto latest `1337isnot1337/cops:main` on branch `fix/lean-112-declaration-coverage`.
   - Also address the tiny non-blocking test-coverage suggestions from `RECEIPT_AUDIT_COPS_PR_BLINDED.md` (`/-/` non-self-closing comment, unclosed `@[` / string / block comment at EOF, CRLF Lean input) in `tests/test_native_text.py` (without changing any behavior if Python & C17 already match!).
   - Run full build & verification:
     - `make -B all` (MUST pass with 0 warnings!)
     - Full targeted + repo pytest/unittest suite under **`3× R4`** (`-I -B`, `-I -O -B`, `-I -B -W error`) — ALL MUST PASS!
     - Re-verify Python == C17 byte-identical parity on real Lean files!
     - Strict hygiene check: **ZERO internal IDs** (`W18-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`), **ZERO `/home/` paths**, **ZERO secrets**, **ZERO bare `assert`s** in `src/`, **ZERO unrelated diffs**!
4. **Push to Fork & Open Clean PR on `1337isnot1337/cops`:**
   - Ensure fork `ahrazzle/cops` exists (`gh repo fork 1337isnot1337/cops --clone=false` if not already forked).
   - Commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
   - Push `fix/lean-112-declaration-coverage` to `ahrazzle/cops` and open a concise, direct **`apros`**-voiced PR against `1337isnot1337/cops:main` (`gh pr create -R 1337isnot1337/cops --head ahrazzle:fix/lean-112-declaration-coverage ...`).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_COPS_PR.md` in strictly **`<= 16 lines`**: status (`OPENED` or `ALREADY_UPSTREAM`), PR URL, commit SHA, rebased onto upstream SHA, `make -B all` result, `3× R4` test count & pass, Python==C17 parity result, and hygiene (`0` issues).
