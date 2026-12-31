# Ship Clean PR — Lonely Runner Spectrum Partial Resolution for All n >= 5, L <= 1/4 (`Foundation-0/math0`)

You are staging, polishing, fresh-clone verifying, and shipping a clean public Pull Request to `Foundation-0/math0` (plus a concise comment on `Foundation-0/math0#54`) for the independently blind-audited study in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus67_lonely_runner_spectrum/`.

## Mandatory Reading First
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`).
2. Read `OPUS67_LONELY_RUNNER_SPECTRUM_REPORT.md`, `AUDIT_OPUS67_VERDICT.md` (specifically Sections 3, 4, and 6), `run_r4.py`, `SHA256SUMS.txt`, and `MANUSCRIPT.md` around lines 1–80 and 200–230.

## Strict Source Immutability & Staging Directory
- **DO NOT MODIFY** any existing file in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus67_lonely_runner_spectrum/` (except writing `SHIP_PR_RECEIPT.md` at the end!).
- Clone `Foundation-0/math0` fresh into `$HOME/.cache/pr_stage/math0_lrs5_ship` (`git clone https://github.com/Foundation-0/math0.git`), create branch `study/lonely-runner-spectrum-n5` off `main`, and place all study files under `studies/lonely-runner-spectrum-n5/`.
- Do NOT include `sources/2304.01462.tex` or `sources/arxiv_2610_40694/` full third-party LaTeX dumps unless license-clean — wait: check `sources/` sizes/licenses first! Third-party arXiv `.tex` files (`2304.01462.tex`, `barely_lonely_runners.tex`) should NOT be redistributed verbatim in our public repo unless CC-BY; instead, keep our own `sources/PRIOR_ART_SURVEY.md` (scrubbed of any internal IDs/paths) + `sources/PROVENANCE.md` citing arXiv IDs (`arXiv:2304.01462`, `arXiv:2610.40694`, `google-deepmind/formal-conjectures` PR `#13236`) and their SHA-256 hashes, AND check whether `verify_lonely_runner_spectrum.py` or `run_r4.py` reads `sources/`. If neither Python script reads `sources/`, omit third-party arXiv `.tex` files from the PR and update `SHA256SUMS.txt` + `run_r4.py` accordingly! (Verify exact code dependencies first.)

## Mandatory Audit Closures in Staged Clone (from `AUDIT_OPUS67_VERDICT.md`)
Apply these exact 4 surgical text fixes in the staged copy of `MANUSCRIPT.md`:
1. **B1 (Required P2 citation fix):** At `MANUSCRIPT.md:64`, change `Lemma 12.3, Proposition 12.4 and Lemma 12.5` -> **`Lemma 12.4, Proposition 12.5 and Lemma 12.6`** (matching `lem:zon`, `prop:contact`, `lem:three` in YGKB §12).
2. **W1 (Exposition polish):** At `MANUSCRIPT.md:213` (Lemma 5.3, even family), replace `"Thus $d \le t \le 1/4$"` with **`"Thus $d \le 1/4$, and $4kt$ lies within $4k(1/4 - d)$ of $k$"`**.
3. **W2 (Exposition polish):** At `MANUSCRIPT.md:215`, clarify `"the ledger certifies (1,7,8,15) at 7/22"` -> **`"the ledger certifies (1,7,8,15) with value 5/22, attained at time 7/22"`**.
4. **W3 (Citation scope):** At `MANUSCRIPT.md:17`, soften `"Its derivedSet uses ordinary accumulation of distinct values."` so it accurately notes that `derivedSet` is imported from `FormalConjecturesUtil` and its reflection-equivalence lemma (`derivedSet_lonelyRunnerSpectrum_iff`) matches the standard derived set.

## Public Hygiene & Neutral Renaming (Staged Clone ONLY)
- Rename `OPUS67_LONELY_RUNNER_SPECTRUM_REPORT.md` -> `REPORT.md` (scrub any `OPUS-67`/`ASTRA`/`qwen`/internal IDs) and update its reference in staged `run_r4.py` + `SHA256SUMS.txt` + `R4_RECEIPT.json`.
- Write a crisp, dense, genuine **`README.md`** in `studies/lonely-runner-spectrum-n5/` following `apros` (`Raz`'s own voice, British/clean scholarly register, zero em/en dashes, zero `@`-mentions, zero stock intros, zero internal IDs/model/vendor/CLI names).
- Include `MANUSCRIPT.md`, `README.md`, `REPORT.md`, `verify_lonely_runner_spectrum.py`, `mutate_lonely_runner_spectrum.py`, `search_lonely_runner_spectrum.py`, `run_r4.py`, `witnesses.txt`, `R4_RECEIPT.json`, `SHA256SUMS.txt` (all relative paths, 0 `__pycache__`, 0 `*.pyc`, 0 `.log`, 0 `BRIEF_*`, 0 `AUDIT_OPUS67_VERDICT.md`).
- **Scrub check across ALL staged files:** ZERO occurrences of `OPUS|opus|ASTRA|astra|codex|openai|claude|anthropic|gemini|mistral|vibe|qwen|/home/|aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|PREREG-` (check with `rg -i`; note: `openai` must not appear, `google-deepmind/formal-conjectures` IS a real public repo URL and is allowed).
- Regenerate `R4_RECEIPT.json` and `SHA256SUMS.txt` in the staged study directory via `python3 -I -B run_r4.py --write`.

## Mandatory Verification (Staged Clone AND Fresh Clone After Push)
Run in the staged clone BEFORE pushing, then push branch `study/lonely-runner-spectrum-n5`, open the PR on `Foundation-0/math0`, post a concise comment on `Foundation-0/math0#54` referencing the new PR, and then fresh-clone the pushed branch into `$HOME/.cache/pr_stage/math0_lrs5_verify` and re-verify ALL of:
1. `sha256sum -c SHA256SUMS.txt` (RC=0, 100% OK, relative paths only)
2. `python3 -I -B verify_lonely_runner_spectrum.py --check` (RC=0, exact `3,276` parents, `492,793` leaves, `1,745 L + 24 E + 25,038 P`, `68` checks)
3. `python3 -I -B mutate_lonely_runner_spectrum.py --check` (RC=0, `322/322` killed, `0` survivors, `0` misattributed)
4. `python3 -I -B run_r4.py --check` (RC=0, 3-mode byte parity `-I -B`, `-I -O -B`, `-I -B -W error`, 0 stderr)
5. `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` -> **`0 failure(s), 0 warning(s)`** on:
   - Staged `README.md` AND live re-fetched `README.md`
   - Staged PR body AND live re-fetched PR body (`gh pr view <num> --json body --jq .body`)
   - Staged `#54` comment AND live re-fetched `#54` comment
6. Exact required footer on PR body and `#54` comment:
   `Posted via an automated research workflow on behalf of ahrazzle.`
7. **Cleanup:** Delete `$HOME/.cache/pr_stage/math0_lrs5_ship`, `$HOME/.cache/pr_stage/math0_lrs5_verify`, and any temp files, verifying `STAGING_DELETED_OK`.

## Output Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus67_lonely_runner_spectrum/SHIP_PR_RECEIPT.md` (`<=70L`) containing: PR URL, branch, commit SHA, `#54` comment URL, exact diff summary of `B1`+`W1`–`W3`, fresh-clone verification counts & hashes, `apros 0/0` staged+live receipts, `0` leaks, `STAGING_DELETED_OK`.
