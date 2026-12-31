# Ship Clean Team-Review PR — `n0sys` Phase 0 Deterministic Controls (`Foundation-0/n0sys#1`)

You are staging, verifying, and opening a clean team-review Pull Request to `Foundation-0/n0sys` (referencing Issue `#1`, plus a concise comment on `Foundation-0/n0sys#1`) from the swarm-verified Phase 0 workspace in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase0_work/`.

## Mandatory Reading First
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`).
2. Read `PHASE0_REPORT.md`, `INTERFACE_CONTRACT.md`, `docs/PHASE0_SCHEMA.md`, `n0sys/run_r4.py`, `SHA256SUMS.txt`, and check what already exists on `Foundation-0/n0sys` `main` branch!

## Strict Scope & Source Immutability
- **STRICTLY PHASE 0 DETERMINISTIC CONTROLS ONLY** — zero Phase-1 LLM calls, zero network calls, zero corpus-code execution, zero weights.
- **DO NOT MODIFY** any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase0_work/` (write your receipt ONLY to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/SHIP_N0SYS_PHASE0_RECEIPT.md`!).
- Clone `Foundation-0/n0sys` fresh into `$HOME/.cache/pr_stage/n0sys_phase0_ship` (`git clone https://github.com/Foundation-0/n0sys.git`), create branch `feat/phase0-deterministic-controls` off `main`.
- Check existing files on `main` (e.g., `README.md`, `LICENSE`, etc.) — preserve existing repo license/files cleanly, and integrate the Phase 0 package (`n0sys/`, `fixtures/`, `docs/PHASE0_SCHEMA.md`, `docs/INTERFACE_CONTRACT.md`, `R4_RECEIPT.json`, `SHA256SUMS.txt`, and updated `README.md` or `docs/PHASE0_REPORT.md`).

## Mandatory Public-Hygiene Exclusion & Scrub (Staged Clone ONLY!)
- **EXCLUDE internal briefing docs:** Do **NOT** include `docs/SOP27_CONSTRAINTS.md`, `docs/ISSUE1_EXCERPT.md`, or `docs/VERGE_SCHUR_SPEC.md` in the PR (as `@lead` explicitly flagged, `docs/SOP27_CONSTRAINTS.md` contains internal tracking IDs!).
- Check `n0sys/run_r4.py` to see how it enumerates files for `SHA256SUMS.txt` (`docs/*.md` or explicit manifest): ensure `run_r4.py --write` and `run_r4.py --check` work cleanly with ONLY the public files (`README.md`, `docs/PHASE0_SCHEMA.md`, `docs/INTERFACE_CONTRACT.md`, `n0sys/*.py`, `fixtures/*.py`, `fixtures/*.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt`)!
- Scrub ANY internal tracking IDs (`LPI-`, `EXP-`, `SOP-`, `KG-`, `CS-`, `AUDIT-`, `PREREG-`, `ASTRA`, `OPUS`, `aletheia`), host paths (`/home/`), model/vendor/CLI names (`claude`, `codex`, `openai`, `anthropic`, `gemini`, `mistral`, `vibe`, `qwen`, `vibe-swarm`, `n0sys-phase0-swarm`), em/en dashes, or `@`-mentions across ALL staged files (`README.md`, `docs/*.md`, `n0sys/*.py`, `fixtures/*`, PR body, `#1` comment).
  - Verify with `rg -i "OPUS|ASTRA|codex|openai|claude|anthropic|gemini|mistral|vibe|qwen|/home/|aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|PREREG-"` -> **`0` hits**!
- Draft a crisp, genuine, team-review-ready `README.md` (or update existing `README.md` preserving any useful repo intro), PR body, and `#1` comment in Raz's voice per `apros` (explicitly noting this is a **team-review PR** implementing Phase 0 deterministic controls only, zero Phase-1 LLM/network calls, citing exact verification counts: `65/65` checks with zero-shared-code quadruple agreement, `79/79` in-memory mutants killed, `15/15` forged exact-rational `Q_Schur` certificates rejected, `3x R4` byte-identical parity, and the 3 adversarial edge-case catches fixed prior to PR).

## Mandatory Verification (Staged Clone AND Fresh Clone After Push)
1. Run `python3 -I -B n0sys/run_r4.py --write` in staged clone to regenerate `R4_RECEIPT.json` and `SHA256SUMS.txt` cleanly for the exact public file set.
2. Verify in staged clone BEFORE push:
   - `sha256sum -c SHA256SUMS.txt` (RC=0, 100% OK, relative paths only)
   - `python3 -I -B n0sys/verify_phase0.py` (RC=0, `65/65` checks PASS, 0 stderr)
   - `python3 -I -B n0sys/mutate_phase0.py` (RC=0, `79/79` KILLED, `0` survivors, `0` misattributed, 0 stderr)
   - `python3 -I -B n0sys/run_r4.py --check` (RC=0, `3x R4` byte-identical, `0` AST violations, `6/6` CLI exit-2 probes)
   - `0` `__pycache__`, `0` `*.pyc`
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` -> **`0 failure(s), 0 warning(s)`** on staged `README.md`, PR body, and `#1` comment!
3. Check `gh api repos/Foundation-0/n0sys/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT add duplicate `codeql.yml`).
4. Push `feat/phase0-deterministic-controls` to `Foundation-0/n0sys`, open a PR referencing `#1` (with footer `Posted via an automated research workflow on behalf of ahrazzle.`), and post a concise comment on `Foundation-0/n0sys#1` referencing the PR (with the same exact footer).
5. Fresh-clone the pushed branch into `$HOME/.cache/pr_stage/n0sys_phase0_verify`, re-run ALL 4 verification commands (`sha256sum -c`, `verify_phase0.py`, `mutate_phase0.py`, `run_r4.py --check`), re-verify `0` leaks & `0` `__pycache__`, and re-fetch live `README.md`, PR body, and `#1` comment and run `verify_apros_gate.py --dupes --strict` -> **`0/0`** on ALL THREE!
6. Delete `$HOME/.cache/pr_stage/n0sys_phase0_ship`, `$HOME/.cache/pr_stage/n0sys_phase0_verify`, and any temp files -> confirm `STAGING_DELETED_OK`.

## Output Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/SHIP_N0SYS_PHASE0_RECEIPT.md` (`<=70L`) with: PR URL, branch, commit SHA, `#1` comment URL, exact list of public files & excluded internal docs, fresh-clone verification counts & hashes, `apros 0/0` staged+live receipts, `0` leaks, `STAGING_DELETED_OK`.
