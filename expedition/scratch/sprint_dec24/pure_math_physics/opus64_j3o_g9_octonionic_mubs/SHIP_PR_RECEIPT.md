# Delivery Receipt: J3(O) G9 / MUBs Study Ship

## Public Artifacts

- **PR URL:** https://github.com/Foundation-0/math0/pull/521
- **Commit SHA:** `f44e59c59564d2e86a10117e5b239a7132f91df4`
- **Branch:** `study/j3o-g9-octonionic-mubs`
- **Study directory:** `studies/j3o-g9-octonionic-mubs/`
- **Issue #54 comment URL:** https://github.com/Foundation-0/math0/issues/54#issuecomment-8242905909

## Fresh-Clone Verification Output

Clone of `Foundation-0/math0` branch `study/j3o-g9-octonionic-mubs` into a clean directory:

```
===SHA256SUMS===
MANUSCRIPT.md: OK
README.md: OK
verify_j3o_g9_mubs.py: OK
mutate_j3o_g9_mubs.py: OK
run_r4.py: OK
explore_j3o_mubs_g9.py: OK
EXPLORE_SUMMARY.json: OK
verify_report.json: OK
mutation_report.json: OK
R4_PARITY.json: OK

===RUN_R4 --check===
PASS verify_j3o_g9_mubs.py  SUMMARY 113/113 checks passed, 0 failed
PASS mutate_j3o_g9_mubs.py  SUMMARY 182 mutants: 182 killed, 0 survived, 0 misattributed, 0 crashed, 0 invalid; sweeps 335/335
R4 PASS: 3 modes, rc 0, stderr 0 bytes, stdout and JSON byte-identical, files sealed
EXIT: 0

===VERIFY DIRECT===
SUMMARY 113/113 checks passed, 0 failed
```

- **113/113** checks passed
- **182/182** mutants killed
- **335/335** sweep omissions detected
- **5/5** CLI regression cases rejected (exit 2)
- **3x R4** byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`
- **0** bare asserts / inexact literals / true divisions in EXACT_PY
- **SHA256SUMS** all OK

## Apros Gate Results (Staged AND Live)

### Staged README.md
```
PASS studies/j3o-g9-octonionic-mubs/README.md
summary: 0 failure(s), 0 warning(s)
```

### Staged PR body (/tmp/pr_j3o_g9_body.md)
```
PASS /tmp/pr_j3o_g9_body.md
summary: 0 failure(s), 0 warning(s)
```

### Staged issue #54 comment (/tmp/issue54_j3o_g9_comment.md)
```
PASS /tmp/issue54_j3o_g9_comment.md
summary: 0 failure(s), 0 warning(s)
```

### Live PR body (fetched via `gh pr view 521 --json body`)
```
PASS /tmp/live_pr_j3o_g9.md
summary: 0 failure(s), 0 warning(s)
```

### Live issue #54 comment (fetched via `gh issue view 54 --json comments`)
```
PASS /tmp/live_comment_j3o_g9.md
summary: 0 failure(s), 0 warning(s)
```

All gates run with `--dupes --strict`. All results **0/0**.

## Leak Scan Result

Pattern: `OPUS|opus|claude|anthropic|codex|astra|gemini|mistral|vibe|[REDACTED_SECRET:unix_home_path]|aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|REAUDIT`

- Staged study directory (`studies/j3o-g9-octonionic-mubs/`): **NONE**
- Staged PR body: **NONE**
- Staged issue comment: **NONE**
- Live PR body: **NONE**
- Live issue comment: **NONE**
- MANUSCRIPT.md internal ID / host path / model name check: **CLEAN**

## Neutralizations Applied (Staged Copies Only)

- `mutate_j3o_g9_mubs.py` line 330: comment referencing internal audit verdict file replaced with `# --- regression mutants for operand-binding and domain-completeness guards`
- `mutate_j3o_g9_mubs.py` line 384: comment referencing internal audit verdict file replaced with `# a usage message on stderr and no traceback`
- `run_r4.py` docstring: removed references to internal report filenames
- `run_r4.py` SEALED tuple: now `("MANUSCRIPT.md", "README.md", VERIFY, MUTATE, "run_r4.py", "explore_j3o_g9_mubs.py", "EXPLORE_SUMMARY.json", "verify_report.json", "mutation_report.json")`
- `run_r4.py`: removed duplicate-report parity check block and `REPORT_MD` variable
- All 182 mutants, 335 sweeps, 5 CLI cases, N_CHECKS=113, N_MUTANTS=182, N_SWEEP=335, TABLE_SHA256, EXACT_PY, and full 3-mode R4 parity logic unchanged

## Source File Integrity (Pre-Staging)

All six source file SHA-256 digests verified against sealed values:
- MANUSCRIPT.md: `c5f70d12...e8842dfd` OK
- verify_j3o_g9_mubs.py: `9df697fa...dd882ac` OK
- mutate_j3o_g9_mubs.py: `ffd49d93...866a4cd` OK
- run_r4.py: `32739064...739ee5e` OK
- explore_j3o_mubs_g9.py: `c7f48f32...75b21e14` OK
- EXPLORE_SUMMARY.json: `0def52f9...7bd65b5` OK

## Cleanup

- Staging directory `~/.cache/pr_stage/math0_j3o_g9_mubs`: deleted
- Fresh-clone verify directory `~/.cache/pr_stage/math0_j3o_g9_mubs_verify`: deleted
- Temporary files `/tmp/*j3o_g9*.md`: deleted

**STAGING_DELETED_OK**
