# Upstream qldpc-challenge PRs - Door 41 Wave 2 High-Distance CSS Codes

Receipt for the live upstream submission of the 12 verified high-distance flagged-syndrome-extraction CSS codes. All 12 candidates survived the freshness, non-duplication and dominance filters, passed every official upstream check with exit 0, passed the apros prose gate with 0 failures, and are now live as clean one-code-per-PR submissions from `ahrazzle`.

## Live state checked before submission

- Upstream `main` SHA: `d035ab7efb4905b2c673abe3c39395bdd2158411` (unchanged since the Door 41 snapshot; `git rev-parse HEAD` on a fresh clone of `unitaryfoundation/qldpc-challenge`).
- Open PRs at check time: **25** (`gh pr list -R unitaryfoundation/qldpc-challenge --state open --limit 100`). Snapshot had 27. New since snapshot: #19081 (`183-59-6` CSS w6), #19082 (`55-7-7` stabilizer w6), #19083 (`59-6-9` stabilizer w7), #19084 (`63-19-7-b` stabilizer w8). Closed since snapshot (not merged; main unchanged): #19075-#19080.
- Fork `ahrazzle/qldpc-challenge` confirmed present, no open PRs; `gh` authenticated as `ahrazzle`.
- Convention confirmed from merged #19060: branch `submit/<slug>`, commit message = PR title = `Add [[n,k,d]] weight-w CSS code with N CNOT slots`, exactly 5 files per PR (`codes/<slug>.json`, `certs/<slug>.json`, `notes/<slug>.md`, `circuits/<slug>/memory_x.stim`, `circuits/<slug>/memory_z.stim`).

## Non-duplication and dominance filter (all 12 survived, none skipped)

1. **Slug collisions:** none. None of the 12 slugs exists in `codes/`, `certs/`, `notes/` or `circuits/` on live `main`, and none appears in the file list of any of the 25 open PRs (each open PR's files were enumerated via `gh pr view --json files`).
2. **Dominance since `d035ab7efb49`:** main has not moved, so nothing new on main. The four new open PRs were fetched and their code JSONs inspected: `183-59-6` (n=183, too large to block any candidate), `55-7-7` (non-CSS stabilizer, w=6 > our w=5 at the same n,k as `55-7-5`; k=7 < 9 vs `55-9-6`), `59-6-9` (non-CSS, w=7 larger than every candidate it could reach), `63-19-7-b` (non-CSS, w=8 larger than every candidate it could reach). Under the report's dominance rule (competitor n and w no larger, k and d at least as large, locality at least as tight) none blocks any candidate. All other still-open PRs were already in the snapshot analysis with 0/0 blockers.
3. **Skipped candidates: none.** All 12 were submitted.

## Official verifier results (exit 0 required on every check)

Each candidate was applied as its own branch off `origin/main` (`d035ab7efb49`) in the staging clone and checked with the frozen official venv (`official/.venv/bin/python`, Stim 1.16.0; `drat-trim`/`kissat` from the workspace `.bin` on PATH). 16 official checks per candidate, adapted from the workspace `checks.sh` with base `origin/main`:

`qldpc_verify.py`, `circuit_verify.py`, `check_validator_integrity.py`, `check_authorship.py --author ahrazzle`, `check_added_blobs.py`, `check_tree_consistency.py`, `check_orphans.py`, `check_size_budget.py`, `check_certs.py`, `check_prose.py --body-file <draft> --pr-author ahrazzle`, `check_codes_format.py`, `check_submission_scope.py`, `ci_gate_budget.py`, `replay_proofs.py <slug> --json`, `check_pr_duplicates.py --repo unitaryfoundation/qldpc-challenge --pr-number 2147483647`, `check_frontier.py --enforce --repo unitaryfoundation/qldpc-challenge --pr-number 2147483647`.

**Result: 12 candidates x 16 checks = 192 checks, all rc=0, zero failures.** Per-check rc evidence preserved at `receipts/upstream_pr_verify_status_run1.tsv` (79-16-7, 94-6-7) and `receipts/upstream_pr_verify_status_run2.tsv` (other 10). Note: an first automated run was invalidated for 111-6-8 and 44-2-8 by a working-tree carry-over (an interfering manual `git apply`); both were re-run from a hard-reset tree and passed 16/16. The full-tree `verify_all.py` sweep was not re-run from scratch in staging (no incremental receipt cache there); it was run in the Door 41 workspace per the main report (12134/12134, rc 0, all 12 patches combined).

## Submitted PRs (all live, verified via `gh pr view`)

| Slug | Code | w | Data layers | Wiring graphs | CNOT slots | kd^2/n | Live PR | Official verifier | apros gate |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 111-6-8 | [[111,6,8]] | 5 | 2 | 2 | 7 | 128/37 (3.4595) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19089 | 16/16 rc=0 | 0 failures |
| 44-2-8 | [[44,2,8]] | 6 | 1 | 2 | 10 | 32/11 (2.9091) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19090 | 16/16 rc=0 | 0 failures |
| 79-16-7 | [[79,16,7]] | 7 | 2 | 3 | 13 | 784/79 (9.9241) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19091 | 16/16 rc=0 | 0 failures |
| 94-6-7 | [[94,6,7]] | 5 | 2 | 2 | 7 | 147/47 (3.1277) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19092 | 16/16 rc=0 | 0 failures |
| 53-7-7 | [[53,7,7]] | 7 | 2 | 3 | 13 | 343/53 (6.4717) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19093 | 16/16 rc=0 | 0 failures |
| 34-2-7-b | [[34,2,7]] | 6 | 1 | 2 | 10 | 49/17 (2.8824) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19094 | 16/16 rc=0 | 0 failures |
| 89-18-6 | [[89,18,6]] | 6 | 2 | 2 | 10 | 648/89 (7.2809) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19095 | 16/16 rc=0 | 0 failures |
| 79-15-6 | [[79,15,6]] | 6 | 2 | 2 | 9 | 540/79 (6.8354) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19097 | 16/16 rc=0 | 0 failures |
| 55-9-6 | [[55,9,6]] | 6 | 2 | 2 | 9 | 324/55 (5.8909) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19098 | 16/16 rc=0 | 0 failures |
| 62-9-5 | [[62,9,5]] | 5 | 2 | 2 | 7 | 225/62 (3.6290) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19099 | 16/16 rc=0 | 0 failures |
| 55-7-5 | [[55,7,5]] | 5 | 2 | 2 | 7 | 35/11 (3.1818) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19100 | 16/16 rc=0 | 0 failures |
| 47-5-5 | [[47,5,5]] | 5 | 2 | 2 | 7 | 125/47 (2.6596) | https://github.com/unitaryfoundation/qldpc-challenge/pull/19101 | 16/16 rc=0 | 0 failures |

Live readback confirmed for every PR: state OPEN, author `ahrazzle`, head branch `submit/<slug>` on fork `ahrazzle/qldpc-challenge`, base `unitaryfoundation/qldpc-challenge:main`, title exactly matching `drafts/<slug>.title.txt`, body byte-identical to the gated `drafts/<slug>.md` (modulo a trailing newline added by `gh`), and a diff containing exactly that code's 5 files with zero extraneous files.

## Hygiene (SOP-24 apros)

- `verify_apros_gate.py --dupes --strict` run on all 36 external texts (12 PR titles, 12 PR bodies, 12 committed notes): **0 failures** (45 A8 paragraph-length warnings, which never fail), exit 0.
- Internal-ID grep over every committed file (`codes/`, `certs/`, `notes/`, `circuits/`) and every draft: **0 hits** for `Door 41`, `door41`, `Door 31`, `LPI-`, `SOP-`, `CS-<digit>`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `blitz`, `gemini`, `claude`, `opus`, `vibe`, host paths `[REDACTED_SECRET:unix_home_path]` `[REDACTED_SECRET:macos_users_path]`, and em dashes.
- Known, deliberate exception documented: the token `Codex` appears as `provenance.harness: "Codex"` in the code JSONs and in the notes' attribution sentence ("GPT-6 with Codex ..."). This is byte-identical to the attribution convention of the six already-merged Wave 1 PRs (#19060-#19066; verified on main: `codes/76-13-5.json` has `harness: Codex`, `model: GPT-6`, and `notes/76-13-5.md` line 54 reads "GPT-6 with Codex."). It is upstream-governed tool attribution (canonical spelling enforced by `verify/check_authorship.py`), not an internal campaign identifier, and was kept to match the merged record exactly. All committed files are byte-identical to the prepared, officially-verified patches.
- No em dashes or prose double hyphens in any title, body, note or commit message; commit messages equal the PR titles.

## Staging cleanup

- All cloning, branching and verification happened only inside `$HOME/.cache/pr_stage/upstream-qldpc-door41/` (never `/tmp`).
- `$HOME/.cache/pr_stage/upstream-qldpc-door41/` was deleted completely after all 12 PRs were verified live (`rm -rf`; confirmed absent). Only the two small rc-evidence TSVs were copied out to `receipts/` first.

## Notes and deviations

- PR numbers 19096, 19088-19085 were taken by other contributors during submission; our 12 PRs are 19089-19095 and 19097-19101 as tabled above.
- GitHub CI on the new PRs had not completed at receipt time; local official checks all passed rc=0 as tabled.
- The two radius-four single-layer designs (44-2-8, 34-2-7-b) carry the report's qualification: dropping the locality limit lets `40-2-8` block 44-2-8 and lets `34-2-7` tie 34-2-7-b; both were submitted as distinct CSS trade-off points per the report's analysis.
