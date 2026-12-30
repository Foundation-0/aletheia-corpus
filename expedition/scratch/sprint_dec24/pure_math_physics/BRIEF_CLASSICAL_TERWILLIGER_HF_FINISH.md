# Continuation: Finish Public HF Upload & Receipt for Classical Codes Terwilliger SDP (`quotient-lp-bounds#53`)

**PI ALREADY PRE-APPROVED PUBLIC HUGGING FACE PUBLISHING — EXECUTE AUTONOMOUSLY (DO NOT ASK FOR CONFIRMATION).**

## Already Completed (DO NOT redo!)
- **GitHub PR LIVE & FRESH-CLONE VERIFIED:** `https://github.com/Foundation-0/quotient-lp-bounds/pull/53` (HEAD `a998ebff4e67577aaf7e9ab5c2cc2fa8d3283a5d`), fresh clone clean, `apros --dupes --strict 0/0`, `0` leaks, staging dirs deleted.
- **HF Staging Directory ALREADY BUILT & VERIFIED:** `$HOME/hf-releases/classical-codes-terwilliger-certificates/` (`118` files: `README.md`, `LICENSE` apache-2.0, `SHA256SUMS` `117/117`, and `classical-codes-terwilliger-sdp/`).

## Remaining Steps (Execute Cleanly & Fast!)
1. **Read skills first:**
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
2. **Pre-upload sanity check on `$HOME/hf-releases/classical-codes-terwilliger-certificates/`:**
   - Verify `sha256sum -c SHA256SUMS` (117/117 OK) and inner `classical-codes-terwilliger-sdp/SHA256SUMS` OK.
   - Verify `apros --dupes --strict` (`0` errors, `0` warnings) on root `README.md` and all inner markdowns, and confirm `0` leaks (no host paths `/home/`, no internal IDs `ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`, no em/en dashes, no `@`-mentions, no model/vendor workflow names, `WEIGHTS=0`).
   - Verify `README.md` links `https://github.com/Foundation-0/quotient-lp-bounds/pull/53` accurately and `LICENSE` matches `Foundation-0/quotient-lp-bounds` root license (`apache-2.0`).
3. **Publish to Public Hugging Face Dataset `ahrazzle/classical-codes-terwilliger-certificates`:**
   - Use `hf` CLI (via `$HOME/.venvs/aletheia-gpu/bin/hf` or `publish_hf_artifact.sh` / `hf repo create` + `hf upload` with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`).
   - Confirm `private: False` via `hf datasets info ahrazzle/classical-codes-terwilliger-certificates` and record exact live commit SHA.
   - Perform live re-download verification into a temporary directory under `$HOME/.cache/pr_stage/hf_recheck_classical_terwilliger/` (verify root `SHA256SUMS`, inner `SHA256SUMS`, live `README.md` `apros --dupes --strict 0/0`, `0` leaks), then **delete** `$HOME/.cache/pr_stage/hf_recheck_classical_terwilliger/` after verification!
   - Keep `$HOME/hf-releases/classical-codes-terwilliger-certificates/` intact per SOP-13.
4. **Update `Foundation-0/quotient-lp-bounds` Open Breakthrough Tracker Issue (SOP-15, if one exists):**
   - Check open issues in `Foundation-0/quotient-lp-bounds` via `gh issue list --repo Foundation-0/quotient-lp-bounds --state open`.
   - If an open breakthrough tracker issue exists, post a concise `apros --dupes --strict 0/0` zero-leak comment recording PR `#53` (`a998ebff`) + live HF dataset `https://huggingface.co/datasets/ahrazzle/classical-codes-terwilliger-certificates` (ending with `Posted via an automated research workflow on behalf of ahrazzle.`), and verify the live re-fetched comment passes `apros 0/0` + leak scan `0`. (If no open tracker issue exists, note that honestly in the receipt without inventing unnecessary clutter.)
5. **Check live `quotient-lp-bounds#53` PR body via `gh pr view`:**
   - Confirm PR `#53` body passes `apros 0/0`, `0` leaks, and ends with `Posted via an automated research workflow on behalf of ahrazzle.`.
6. **Write Final Receipt:**
   - Save complete receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CLASSICAL_TERWILLIGER_SHIP_AND_HF_RECEIPT.md`
   - Include: PR #53 URL, branch, HEAD SHA, file count, fresh-clone verification summary, HF dataset URL, live commit SHA, `private: False`, license, `SHA256SUMS` counts, live re-download verification, tracker comment URL (if any), and `apros 0/0` + zero-leak confirmations.
