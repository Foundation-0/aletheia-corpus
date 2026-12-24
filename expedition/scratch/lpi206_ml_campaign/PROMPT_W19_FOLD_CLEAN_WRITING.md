# Task: W19-FOLD-CLEAN-WRITING — Fetch `clean-writing` Skill from `[REDACTED_SECRET:private_org_ref]/corpus` & Fold Completely Into `apros` + `verify_apros_gate.py`

## 1. Fetch `clean-writing` from GitHub `[REDACTED_SECRET:private_org_ref]/corpus`
Use `gh api` (authenticated as `ahrazzle`) to inspect `[REDACTED_SECRET:private_org_ref]/corpus` (check default branch, tree, all directories/files matching `clean`, `writing`, `prose`, `style`, `skill`, `apros`):
```bash
gh api repos/[REDACTED_SECRET:private_org_ref]/corpus/git/trees/HEAD?recursive=1 --jq '.tree[].path'
```
Fetch EVERY file belonging to the `clean writing` skill (and any references/checklists/rules it links to).

## 2. Save Verbatim Reference & Fold Completely Into `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/`
1. Save the exact fetched `clean-writing` skill content to `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` (plus any sub-files if there are multiple).
2. Read the current `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` completely.
3. **Fold EVERY single rule, ban, punctuation constraint, phrase list, structural guideline, and verification check from `clean-writing` cleanly into `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** — merging it seamlessly with the existing voice rules (and keeping zero em dashes inside `apros/SKILL.md` itself!). Make sure NOTHING from `clean-writing` is summarized away or dropped!

## 3. Sync Mechanically Checkable Rules Into `verify_apros_gate.py`
Check if `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py` exists (wait up to 120s if `w19_apros_gate_nano.log` is still finishing, or check `ls -l`).
- Once `scripts/verify_apros_gate.py` is present, add EVERY mechanically checkable rule from `clean-writing` (all banned words, phrases, punctuation marks, formatting tells, opener patterns, contrast patterns, etc., carefully distinguishing prose vs math/code/tables so there are zero false positives on legitimate math/LaTeX!) into `scripts/verify_apros_gate.py` and `scripts/test_verify_apros_gate.py`.
- Keep ZERO bare `assert` statements!
- Verify `3×` multi-flag byte-identical `--self-test` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and `unittest` PASS (`rc=0`).
- Verify `verify_apros_gate.py --skip-hygiene [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` still behaves cleanly (flagging only true violations if any, or document exact output).

## 4. Receipt
Write a `<=18L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_CLEAN_WRITING_FOLD.md` listing:
- Exact GitHub paths fetched from `[REDACTED_SECRET:private_org_ref]/corpus` (with commit SHA)
- Summary of every rule group folded into `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- Whether `verify_apros_gate.py` was upgraded with all mechanical rules + SHA-256 + `3×` self-test PASS.
