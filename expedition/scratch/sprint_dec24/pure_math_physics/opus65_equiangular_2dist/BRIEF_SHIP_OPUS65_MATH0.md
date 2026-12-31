# Ship Study to `Foundation-0/math0`: Equiangular Lines with Common Angle $1/7$ & Infinite Non-Attainment (`OPUS-65C` SEALED)

Ship the sealed, independently re-audited pure-mathematics study from:
`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus65_equiangular_2dist`
to `Foundation-0/math0` under `studies/equiangular-lines-1-7-nonattainment/` via a clean PR on branch `study/equiangular-lines-1-7-nonattainment`, and post a concise update comment on `Foundation-0/math0#54`.

## Mandatory Pre-Read (Do First!)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` (and `clean-writing.md`) before drafting `README.md`, the PR body, or the `#54` issue comment. Every external text MUST pass:
```bash
python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>
```
with **0 failures and 0 warnings (`0/0`)** BOTH staged AND re-fetched live from GitHub!

## Exact Public Staging Steps
1. **Verify source integrity first:** In `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus65_equiangular_2dist`, confirm `sha256sum -c SHA256SUMS.txt` RC=0 and `python3 -I -B run_r4.py --check` RC=0 (`29/29` checks, `153/153` mut killed, `15/15` CLI exit-2 probes, `3x R4` byte-identical).
2. **Stage in clean clone ONLY:** Clone `Foundation-0/math0` (shallow `--depth 1`) into `$HOME/.cache/pr_stage/math0_equiangular_1_7`. Create branch `study/equiangular-lines-1-7-nonattainment`.
3. **Copy ONLY public study files** into `studies/equiangular-lines-1-7-nonattainment/`:
   - `MANUSCRIPT.md`
   - `verify_equiangular.py`
   - `mutate_equiangular.py`
   - `run_r4.py`
   - `R4_RECEIPT.json`
   - `SHA256SUMS.txt`
   - Write a crisp, publication-grade `README.md` (in Raz's voice per `apros`, `0/0` strict, NO em/en dashes, NO `@`-mentions, NO internal IDs, NO model/vendor names, NO absolute home paths) summarizing the theorems, novelty tags (`N0`/`N1`/`N2_provisional`), narrowed Greaves Cor. 4.6 scope, exact verification counts (`29/29` checks, `153/153` mutants, `3x R4`), and reproduction commands.
   - **NOTE:** Do NOT copy `OPUS65_EQUIANGULAR_2DIST_REPORT.md` or internal briefs/logs into the public repo! If `run_r4.py` or `SHA256SUMS.txt` lists `OPUS65_EQUIANGULAR_2DIST_REPORT.md`, cleanly update ONLY the staged copy's `SEALED` list / `SHA256SUMS.txt` to seal `README.md` instead of the internal report filename (keeping ALL 29 checks, ALL 153 mutants, ALL 15 CLI probes, and exact arithmetic 100% untouched!), then regenerate `R4_RECEIPT.json` & `SHA256SUMS.txt` in the staged directory via `python3 -I -B run_r4.py --write` (or whatever exact update flag `run_r4.py` uses) and verify `python3 -I -B run_r4.py --check` RC=0 and `sha256sum -c SHA256SUMS.txt` RC=0!
4. **Leak scan (MUST BE EMPTY across ALL staged files, PR body, and `#54` comment):**
   `OPUS|opus|claude|anthropic|codex|astra|gemini|mistral|vibe|[REDACTED_SECRET:unix_home_path]|aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|REAUDIT`
   Also confirm zero `__pycache__`, zero `WEIGHTS`, zero em/en dashes (`—`, `–`) in `README.md`, PR body, and `#54` comment.
5. **Apros gate (`--dupes --strict` `0/0`):** Verify staged `README.md`, PR body file, and `#54` comment file. End BOTH PR body and `#54` comment with the exact footer line:
   `Posted via an automated research workflow on behalf of ahrazzle.`
6. **Push & Open PR + Post `#54` Comment:**
   - Commit cleanly, push `study/equiangular-lines-1-7-nonattainment`, open PR on `Foundation-0/math0`, post concise comment on `Foundation-0/math0#54` linking the PR & commit SHA.
   - Re-fetch BOTH live PR body (`gh pr view <num> --json body --jq .body`) and live `#54` comment (`gh issue view 54 ...`), run `verify_apros_gate.py --dupes --strict` (`0/0`) and leak scan (`NONE`) on the LIVE text!
7. **Fresh-Clone Verification & Cleanup:**
   - Clone branch `study/equiangular-lines-1-7-nonattainment` into `$HOME/.cache/pr_stage/math0_equiangular_1_7_verify`.
   - Inside `studies/equiangular-lines-1-7-nonattainment/`, run `sha256sum -c SHA256SUMS.txt` AND `python3 -I -B run_r4.py --check` AND `python3 -I -B verify_equiangular.py`. Confirm RC=0, `29/29`, `153/153`, `3x R4` PASS.
   - Delete BOTH `$HOME/.cache/pr_stage/math0_equiangular_1_7` and `$HOME/.cache/pr_stage/math0_equiangular_1_7_verify` (and any `/tmp` drafts) and print `STAGING_DELETED_OK`.
8. **Write Receipt:** Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus65_equiangular_2dist/SHIP_PR_RECEIPT.md` with PR URL, commit SHA, `#54` comment URL, fresh-clone verification output, staged+live apros `0/0` outputs, leak scan `NONE`, and `STAGING_DELETED_OK`.
