# Upstream QLDPC PR Receipt: 15 CSS code submissions

Date: 2026-12-29. Submitter account: `ahrazzle` (fork `ahrazzle/qldpc-challenge`).
Target: `unitaryfoundation/qldpc-challenge` `main`.

## Live freshness check

- Upstream `main` SHA at final check: `6db44def9b21c634921146b330884bd414069fba`
  (initial clone at session start was `de88d2fc92f3dc32e88ca708dc9bc96bd6069a81`;
  main advanced by one commit, `[[112,27,6]]` w=6, during the session; all
  branches were rebased onto the final SHA and every check re-run against it).
- Open PRs checked: 24 at session start, 27 at final check (new arrivals
  `[[89,27,6]]`, `[[88,26,6]]`, `[[44,14,5]]` stabilizer; none collide with or
  dominate any candidate: all are d <= 6 while every candidate has d >= 7).
- Board entries compared against: 12,167 code files on live `main` plus all
  code files in every open PR.
- Comparison timestamp used in notes and PR bodies: 2026-12-29 20:29 UTC.
- Reference PRs inspected for format and prose: #19060 and #19089 (both merged).

## Non-duplication and dominance filter

For each of the 15 candidates, verified against live `main` and all open PRs:

1. No slug collision with any file on `main` or in any open PR.
2. No exact `(n, k, d, w)` tuple duplication.
3. No strict dominator (no entry with n' <= n, k' >= k, d' >= d, w' <= w and at
   least one strict inequality, within the same code type).
4. The repo's own `verify/check_frontier.py --enforce` confirms each entry
   "holds a point of its own" (board-advancing) on its submission branch.

Result: all 15 candidates survived. Skipped candidates: none.

## Official verifier gate (all run on fresh branches off live `main` `6db44def9`)

Per candidate, exactly its three files (`codes/<slug>.json`, `certs/<slug>.json`,
`notes/<slug>.md`) were applied to a fresh branch and checked with the repo's
official commands:

- `python verify/qldpc_verify.py codes/<slug>.json` (per-code verifier)
- `python verify/check_codes_format.py --root . --files codes/<slug>.json`
- `python verify/check_certs.py --root .`

Additional repo gates run per branch, all exit 0:
`verify/prepush_prose_check.sh` (submission scope + prose/citation check),
`verify/check_authorship.py --author ahrazzle`,
`verify/check_frontier.py --base upstream/main --enforce`.

## Submitted PRs

All 15 opened against `unitaryfoundation/qldpc-challenge:main` from branches
`submit/<slug>` on `ahrazzle/qldpc-challenge`. Every PR verified live via
`gh pr view`: diff contains exactly that code's three files, title and body
byte-identical to the locally gated files, zero hygiene hits in title, body,
and all committed file contents.

| Slug | [[n,k,d]] | w | q | kd^2/n | PR | Verifier rc | Format rc | Cert rc | apros gate |
|---|---|---|---|---|---|---|---|---|---|
| 113-10-9 | [[113,10,9]] | 6 | 6 | 7.1681 | [#19140](https://github.com/unitaryfoundation/qldpc-challenge/pull/19140) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 118-10-11 | [[118,10,11]] | 7 | 7 | 10.2542 | [#19141](https://github.com/unitaryfoundation/qldpc-challenge/pull/19141) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 120-2-13 | [[120,2,13]] | 5 | 5 | 2.8167 | [#19142](https://github.com/unitaryfoundation/qldpc-challenge/pull/19142) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 122-6-9 | [[122,6,9]] | 5 | 5 | 3.9836 | [#19143](https://github.com/unitaryfoundation/qldpc-challenge/pull/19143) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 128-32-8 | [[128,32,8]] | 7 | 6 | 16.0000 | [#19144](https://github.com/unitaryfoundation/qldpc-challenge/pull/19144) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 132-2-14 | [[132,2,14]] | 5 | 5 | 2.9697 | [#19145](https://github.com/unitaryfoundation/qldpc-challenge/pull/19145) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 136-14-11 | [[136,14,11]] | 7 | 7 | 12.4559 | [#19146](https://github.com/unitaryfoundation/qldpc-challenge/pull/19146) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 140-20-9 | [[140,20,9]] | 6 | 6 | 11.5714 | [#19147](https://github.com/unitaryfoundation/qldpc-challenge/pull/19147) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 144-18-10 | [[144,18,10]] | 6 | 6 | 12.5000 | [#19148](https://github.com/unitaryfoundation/qldpc-challenge/pull/19148) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 150-30-11-b | [[150,30,11]] | 8 | 7 | 24.2000 | [#19149](https://github.com/unitaryfoundation/qldpc-challenge/pull/19149) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 160-32-10-c | [[160,32,10]] | 7 | 6 | 20.0000 | [#19150](https://github.com/unitaryfoundation/qldpc-challenge/pull/19150) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 63-13-8 | [[63,13,8]] | 8 | 8 | 13.2063 | [#19151](https://github.com/unitaryfoundation/qldpc-challenge/pull/19151) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 78-2-10 | [[78,2,10]] | 5 | 5 | 2.5641 | [#19152](https://github.com/unitaryfoundation/qldpc-challenge/pull/19152) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 79-17-7 | [[79,17,7]] | 7 | 7 | 10.5443 | [#19153](https://github.com/unitaryfoundation/qldpc-challenge/pull/19153) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |
| 90-2-11 | [[90,2,11]] | 5 | 5 | 2.6889 | [#19155](https://github.com/unitaryfoundation/qldpc-challenge/pull/19155) | 0 (ok=true) | 0 | 0 | 0 fail / 0 warn |

(PR number 19154 was taken by an unrelated submission between our openings.)

Scope stated in every note and PR body: exact code distances d_X = d_Z = d
(witness upper bound plus solver certificate lower bound, `d_exact: true` in
each cert), two-layer bilayer locality with every check within diameter seven,
no circuit fault distance claimed.

## Skipped candidates

None. All 15 candidates passed the non-duplication filter, the dominance
filter, the official verifier, format and certificate checks, the repo prepush
prose check, authorship check, and frontier enforcement.

## Hygiene

- `verify_apros_gate.py --dupes --strict` run on every committed note (15),
  PR title (15), and PR body (15), plus a re-run on the live-fetched PR titles
  and bodies after posting: 0 failures, 0 warnings on all 60 checks.
- Hygiene grep over every committed file content, commit message, PR title and
  PR body for internal IDs (Door 57, Door 41, Door 31, Wave 3, LPI-, SOP-,
  CS-, KG-, Track S, EXP-Q, sprint_dec, codex_ultra_blitz, astra, codex, vibe,
  mistral, gemini, claude, opus), host paths ([REDACTED_SECRET:unix_home_path], shahid, [REDACTED_SECRET:macos_users_path]),
  em dashes (U+2014) and spaced double hyphens: 0 hits.
- Fixes applied to source drafts before commit: em dash removed from all 15
  note titles; harness name removed from all 15 code JSON provenance blocks
  (schema-optional field; `provenance.model` retained); harness name removed
  from all 15 note Tools sections; stale comparison baseline
  (`main 31ccd0826fc9`, 20:03:19 UTC) updated to the live main SHA and check
  timestamp in all 15 notes and 15 PR bodies; paragraphs over 420 characters
  split at sentence boundaries.

## Staging cleanup

`$HOME/.cache/pr_stage/upstream-qldpc-wave3/` (clone, branches, venv, prep
files, logs) deleted completely with `rm -rf` after all 15 PRs were verified
live. Confirmed absent afterwards. No staging was ever created in `/tmp`.
