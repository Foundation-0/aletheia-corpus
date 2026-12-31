# Task: Apply 3 Surgical P2 Polish Edits & Ship `slow-factorial-graph-powers` PR to `Foundation-0/math0`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` before drafting any public prose (`README.md`, `sources/PROVENANCE.md`, PR body, issue `#54` comment).

## Scope & Strict Ownership Boundaries
- Working source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus66_szz_graph_powers`
- Target GitHub repository: `Foundation-0/math0`
- Target branch: `feat/slow-factorial-graph-powers` (off latest `origin/main`)
- Target path inside `Foundation-0/math0`: `studies/slow-factorial-graph-powers/`
- **DO NOT** edit any file in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (another worker owns them concurrently).
- **DO NOT** copy any third-party arXiv or Zenodo source files (`sources/arxiv_2611.15299/*`, `sources/zenodo_25143900/*`) into `Foundation-0/math0` (follow the `math0#525` precedent: record only metadata & SHA-256 hashes in `sources/PROVENANCE.md`).
- **ZERO** internal IDs (`OPUS-66`, `OPUS66`, `LPI-*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `P2-1`), zero model/vendor/CLI names (`claude`, `opus`, `qwen`, `mistral`, `vibe`, `astra`, `codex`, `gemini`, `aletheia`), zero `/home/<user>` host paths, zero `@`-mentions, zero em/en dashes (`—`, `–`), zero secrets in ANY committed file, commit message, PR body, or issue comment.
- Author/committer must use existing repo git config (`shahid arifuddin <shahid@askaconsult.com>`), with NO `Co-Authored-By:` trailers.

## Part 1 — Apply the 3 Surgical P2 Polish Edits in Source Directory & Re-Certify
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus66_szz_graph_powers`:
1. **`MANUSCRIPT.md` (near line 242, remark "On a computation in the brief"):**
   - Insert `"distinct"` so it reads `"letting each of N-a others choose a distinct pair"` (preserving existing math notation style), and add one concise clause noting that repeated pairs create parallel edges and leave the simple-graph class, while at `a = N / log N` the injective fraction is `1 - o(1)` (so the `(N!)^{2 - o(1)}` lower bound and sharpness for `\ell = 1` are unchanged).
2. **`MANUSCRIPT.md` (near lines 228 and 232, Proposition 10 proof):**
   - Add one concise sentence stating why `V(G_J) = T_J \cup S` (any vertex outside `T_J \cup S` lies on no chosen shortest path, so deleting it preserves all terminal distances `\le r`, contradicting minimality).
   - Add one concise sentence stating why the dominant term occurs at `s = (r - 1)b`: for `\delta \ge 0`, `h(s) = (1 + \delta)(m + s)\log(m + s) - s\log s` is nondecreasing in `s` because `h'(s) = (1 + \delta)\log(m + s) - \log s + \delta \ge \delta\log s + \delta \ge 0` since `m + s \ge s`.
3. **`verify_szz_powers.py` (near line 459, comment only — DO NOT alter any arithmetic or assertions):**
   - Change the comment `"Inclusive vs strict boundary at the turning point j=70."` to `"Past the turning point (maximizer j=68; non-dyadic k=67)."`
4. **Also verify `MANUSCRIPT.md` and `SUMMARY.md` for `apros` / zero-leak hygiene** (no internal IDs, no model/vendor/CLI names, no em/en dashes, no host paths). If `MANUSCRIPT.md` or `SUMMARY.md` contains any em/en dashes (`—`/`–`), replace them cleanly with ASCII hyphens/parentheses/colons without altering mathematical content.
5. **Re-run full verification & refresh hashes in source directory (CPU-only, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`):**
   - `python3 -I -B run_r4.py --write`
   - `python3 -I -B run_r4.py --check` (must report `PASS`, 3-mode parity, receipt match `True`, sums match `True`)
   - `python3 -I -B mutate_szz_powers.py` (must report `74/74` killed, `0` survived/misattributed/inconsistent)
   - `sha256sum -c SHA256SUMS.txt` (`6/6` OK)
   - Confirm zero `__pycache__` directories (`find . -name __pycache__` empty).

## Part 2 — Stage Clean PR in `$HOME/.cache/pr_stage/opus66_math0`
1. Clone fresh `git clone https://github.com/Foundation-0/math0.git "$HOME/.cache/pr_stage/opus66_math0"` (delete any stale dir there first).
2. Inspect `README.md` / `studies/` / recent merged or open study PRs (`math0#524`, `math0#525`) to match `Foundation-0/math0` directory conventions and any repo-level index file (check `git log -n 5 --stat` and `ls studies/`).
3. Create branch `git checkout -b feat/slow-factorial-graph-powers` off `origin/main`.
4. Populate `studies/slow-factorial-graph-powers/` with ONLY the clean deliverable files:
   - `MANUSCRIPT.md`
   - `SUMMARY.md`
   - `verify_szz_powers.py`
   - `mutate_szz_powers.py`
   - `run_r4.py`
   - `R4_RECEIPT.json`
   - `README.md` (concise, Raz-voice `apros`-clean landing README explaining the results, how to replay `run_r4.py --check`, `verify_szz_powers.py`, and `mutate_szz_powers.py`, plus scope/limits)
   - `sources/PROVENANCE.md` (recording arXiv `2611.15299` and Zenodo `25143900` citations and exact SHA-256 hashes of the locally inspected source files, noting third-party source files are intentionally omitted)
   - `SHA256SUMS.txt` covering ALL files in `studies/slow-factorial-graph-powers/` except `SHA256SUMS.txt` itself (including `README.md` and `sources/PROVENANCE.md`; note: check whether `run_r4.py --check` checks `SHA256SUMS.txt` against a fixed file list — if `run_r4.py` expects exact 6 files in `SHA256SUMS.txt`, keep `SHA256SUMS.txt` matching `run_r4.py` and verify `run_r4.py --check` passes cleanly in the staged study directory! Make sure both `run_r4.py --check` AND `sha256sum -c SHA256SUMS.txt` exit 0 in `studies/slow-factorial-graph-powers/`!).
5. Update any repository-level index ONLY if `Foundation-0/math0` CI requires it (check `.github/workflows/` first; do NOT edit unrelated files if not required).
6. Run `apros` gate on EVERY markdown file in `studies/slow-factorial-graph-powers/` and on the drafted PR body (`/tmp/pr_opus66_body.md`):
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` — MUST report `0` failures and `0` warnings!
   - Also grep the entire staged study tree for leaks (`opus|astra|claude|codex|gemini|mistral|vibe|qwen|aletheia|LPI-|EXP-|SOP-|KG-|AUDIT-|[REDACTED_SECRET:unix_home_path]|—|–|@`) and verify 0 unauthorized hits (note: `verify_szz_powers.py` / `MANUSCRIPT.md` math symbols are fine; zero host paths, internal IDs, model names, em/en dashes, or `@`-mentions).
7. Run 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_szz_powers.py` AND `run_r4.py --check` AND `mutate_szz_powers.py` AND `sha256sum -c SHA256SUMS.txt` inside the staged tree; verify zero `__pycache__`.
8. Commit cleanly (single clean commit, no `Co-Authored-By`, no temp files), push `feat/slow-factorial-graph-powers`, and open the PR against `Foundation-0/math0` `main` using `gh pr create`.
   - End the PR body with the exact footer line: `Posted via an automated research workflow on behalf of ahrazzle.`
9. Re-fetch the live PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr_opus66_live.md` and run `verify_apros_gate.py --dupes --strict /tmp/pr_opus66_live.md` (MUST pass `0/0`).

## Part 3 — Fresh-Clone Verification, `#54` Tracker Comment, & Mandatory Cleanup
1. Clone fresh to `$HOME/.cache/pr_stage/opus66_verify`, checkout `feat/slow-factorial-graph-powers`, and re-verify:
   - `sha256sum -c SHA256SUMS.txt` (`RC=0`)
   - `python3 -I -B run_r4.py --check` (`RC=0`)
   - 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_szz_powers.py` (byte-identical stdout, empty stderr, `RC=0`)
   - `0` `__pycache__`
2. Check CI checks on the PR (`gh pr checks <PR_NUM> --repo Foundation-0/math0` — wait briefly if quick checks are running, report exact status).
3. Draft a concise breakthrough tracker update for `Foundation-0/math0#54` (linking the new PR URL & commit SHA, summarizing the exact results & verification counts, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), pass `verify_apros_gate.py --dupes --strict` (`0/0`), post to `Foundation-0/math0#54`, and re-fetch & verify the live comment with `verify_apros_gate.py --dupes --strict` (`0/0`).
4. **DELETE** both staging directories (`rm -rf "$HOME/.cache/pr_stage/opus66_math0" "$HOME/.cache/pr_stage/opus66_verify" /tmp/pr_opus66_*.md`) and confirm `STAGING_DELETED_OK`.
5. Write the compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus66_szz_graph_powers/SHIP_OPUS66_PR_RECEIPT.md` (<= 45 lines) with:
   - PR URL, PR number, branch, commit SHA, `#54` comment URL
   - P2-1/P2-2/P2-3 edit confirmation
   - Fresh-clone `run_r4.py --check`, 3x R4 stdout SHA-256, `mutate_szz_powers.py` `74/74`, `sha256sum -c` result, CI check status
   - `apros` `0/0` counts (staged + live PR + live `#54` comment)
   - `STAGING_DELETED_OK` confirmation
