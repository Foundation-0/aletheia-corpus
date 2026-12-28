# UNITARY qLDPC DEDUP MANIFEST

Generated: 2026-12-27 (read-only scout; no PRs opened, no repos modified)
Target repo: `unitaryfoundation/qldpc-challenge`

## 1. Existing `ahrazzle` PRs on unitaryfoundation/qldpc-challenge

12 PRs total: **4 MERGED, 8 OPEN, 0 closed**. Weights computed from each PR's `codes/<slug>.json` check matrices (max row weight; uniform per side).

| PR | State | Code | w | Branch | Created |
|---|---|---|---|---|---|
| #18384 | MERGED | [[168,28,9]] | 6 | submit-168-28-9 | 2026-12-27 09:27 |
| #18385 | MERGED | [[204,34,10]] | 6 | submit-204-34-10 | 2026-12-27 09:28 |
| #18386 | MERGED | [[160,44,10]] | 8 | submit-160-44-10 | 2026-12-27 09:31 |
| #18389 | MERGED | [[288,48,11]] | 6 | submit-288-48-11 | 2026-12-27 09:40 |
| #18451 | OPEN | [[94,26,7]] | 8 | submit-94-26-7 | 2026-12-27 20:07 |
| #18453 | OPEN | [[158,44,9]] | 8 | submit-158-44-9 | 2026-12-27 20:08 |
| #18454 | OPEN | [[152,16,11]] | 7 | submit-152-16-11 | 2026-12-27 20:12 |
| #18456 | OPEN | [[96,16,9]] | 8 | submit-96-16-9 | 2026-12-27 20:14 |
| #18457 | OPEN | [[118,10,10]] | 6 | submit-118-10-10 | 2026-12-27 20:15 |
| #18458 | OPEN | [[116,8,11]] | 6 | submit-116-8-11 | 2026-12-27 20:16 |
| #18459 | OPEN | [[138,12,11]] | 6 | submit-138-12-11 | 2026-12-27 20:17 |
| #18460 | OPEN | [[120,12,11]] | 7 | submit-120-12-11 | 2026-12-27 20:21 |

The 8 open PRs are exactly the 8 LOCAL3 codes (reformatted into upstream schema 0.2 from the LOCAL3 deliverable).

## 2. NANO_SHIP_UNITARY_QLDPC9.log and cache directory

- `NANO_SHIP_UNITARY_QLDPC9.log` is a session JSONL log, not a build log. It ends with `Stopped: deadline`. The final effect was a **cancelled** command (`sleep 90; tail -15 /tmp/audit_126.log`, "client interrupt") — i.e. the run died while peer-auditing the 9th code, **[[126,42,8]] w=8**.
- What completed: the 8 LOCAL3 codes were submitted as open PRs #18451–#18460 (all present on GitHub; local `submit-*` branches in the cache clone are pushed to the fork).
- What did not complete: draft `126-42-8` (in `work/drafts/`, note in `work/notes/`, peer audit `work/peer_audit_126.json` exists but the audit run was interrupted). No PR was opened for it.
- `$HOME/.cache/aletheia-snaps/unitary_qldpc9_submit` (2.6 GB): `upstream/` is a clone of the repo on `main` plus the 8 pushed `submit-*` branches; `work/` holds drafts/bodies/notes scripts. **Safe to delete**: everything in `upstream/` is recoverable from GitHub (main + fork branches behind the open PRs); the only unique content is the unfinished `126-42-8` draft packaging, whose matrices also exist in LOCAL11 as `deliverable/data/bonus/126-42-8-qc.json`. Deleting reclaims 2.6 GB; the 126-42-8 draft would need rebuilding from that bonus file if still desired.

## 3. Upstream submission rules (from `SUBMIT.md`, verified against repo contents)

- **One new code per PR.** No stray files; no edits under `verify/`.
- Artifact: exactly one file `codes/<slug>.json` (schema 0.2: `n`, `k`, `checks.X/Z` as column-index rows, `distance`, `provenance`, `family`). Slug is `<n>-<k>-<d>`; on an (n,k,d) collision with a *different* code, next free suffix (`-b`, …) via `--slug`/`--auto-slug`. A same-code collision is treated as a revision.
- Companion files staged by `submit`: `notes/<slug>.md` and `certs/<slug>.json`.
- Flow: `./qldpc submit code.npz --authors @yourhandle --open-pr` (or `--no-deep` for pre-validated drafts); then `./qldpc gate codes/<slug>.json` and `./qldpc preflight --body-file <body>` must exit 0 before review.
- **Batch**: `./qldpc submit-batch <dir>/*.json --open-pr` files each survivor as its own PR and dedups inside the batch and against the board (use `--against-open-prs` to also exclude open PRs).
- Refused outright: dominated codes; same `(n,k,d,w)` as an existing entry; d-only gain over an entry with same (n,k,w) without `--peer-audit`; implausible distance.
- Distinct codes sharing (n,k,d) but at lower weight are submittable with a suffixed slug.

## 4. READY NOW — non-duplicate codes (audited studies LOCAL3 + LOCAL11)

**LOCAL3: 0 to submit.** All 8 codes are already open PRs (#18451, #18453, #18454, #18456–#18460). Skip all:
[[94,26,7]] w=8, [[96,16,9]] w=8, [[116,8,11]] w=6, [[118,10,10]] w=6, [[120,12,11]] w=7, [[138,12,11]] w=6, [[152,16,11]] w=7, [[158,44,9]] w=8.

**LOCAL11: 35 codes ready** (audited, shipped to Foundation-0/math0#389). None duplicates an ahrazzle PR or a board entry in (n,k,d,w). Five share an (n,k,d) with a board entry at **higher** weight, so they are distinct codes and need a `-b` suffixed slug:

| Slug (submit as) | Code | w | Board collision (different w) |
|---|---|---|---|
| 90-30-7-b | [[90,30,7]] | 8 | board 90-30-7 w=9 |
| 138-46-8-b | [[138,46,8]] | 8 | board 138-46-8 w=9 |
| 138-48-6-b | [[138,48,6]] | 7 | board 138-48-6 w=8 |
| 144-50-6-b | [[144,50,6]] | 7 | board 144-50-6 w=8 |
| 168-56-8-b | [[168,56,8]] | 8 | board 168-56-8 w=9 |

Remaining 30 (no (n,k,d) collision at all): [[95,6,7]] w=5, [[114,38,6]] w=7, [[115,10,9]] w=6, [[118,10,11]] w=7, [[122,6,9]] w=5, [[142,18,13]] w=8, [[150,52,6]] w=7, [[156,54,6]] w=7, [[162,20,13]] w=8, [[162,54,8]] w=8, [[162,56,6]] w=7, [[164,10,13]] w=6, [[174,22,13]] w=8, [[174,60,6]] w=7, [[186,12,13]] w=6, [[204,68,8]] w=8, [[204,70,6]] w=7, [[210,70,8]] w=8, [[222,74,8]] w=8, [[228,76,8]] w=8, [[230,62,11]] w=8, [[234,78,8]] w=8, [[238,64,11]] w=8, [[240,80,8]] w=8, [[246,66,11]] w=8, [[246,82,8]] w=8, [[254,68,11]] w=8, [[262,70,11]] w=8, [[286,76,11]] w=8, [[294,78,11]] w=8.

**LOCAL11 bonus folder — skip/flag:**
- `158-44-9.json` — duplicate of open PR #18453 (and of LOCAL3). **Skip.**
- `126-42-8-qc.json` ([[126,42,8]] w=8) — distinct from board entry 126-42-8 (w=9), but its unitaryfoundation peer audit was interrupted (see §2). **Ready only after that audit is completed**; do not file as-is.

**READY NOW total: 35 codes** (30 plain slugs + 5 needing `-b` suffix).

## 5. READY AFTER AUDIT — non-duplicate codes (LOCAL16, LOCAL27, LOCAL32, LOCAL36)

**82 codes total**, no duplicates against ahrazzle PRs, the board, or each other in (n,k,d,w):

- **LOCAL16 (48 codes, audit pending):** [[192,32,9]] w=6, [[210,42,13]] w=8, [[216,36,10]] w=6, [[220,20,9]] w=5, [[220,44,13]] w=8, [[230,46,11]] w=7, [[230,46,13]] w=8, [[240,48,14]] w=8, [[250,50,14]] w=8, [[252,42,10]] w=6, [[260,52,11]] w=7, [[260,52,14]] w=8, [[264,24,10]] w=5, [[264,44,10]] w=6, [[270,54,12]] w=7, [[270,54,14]] w=8, [[270,72,11]] w=8, [[272,72,12]] w=8, [[280,56,12]] w=7, [[280,56,14]] w=8, [[286,26,10]] w=5, [[290,58,12]] w=7, [[290,58,14]] w=8, [[294,42,12]] w=6, [[300,50,11]] w=6, [[300,60,15]] w=8, [[302,80,11]] w=8, [[304,80,12]] w=8, [[308,28,10]] w=5, [[308,44,12]] w=6, [[310,82,11]] w=8, [[312,52,11]] w=6, [[312,82,12]] w=8, [[320,64,15]] w=8, [[324,54,11]] w=6, [[330,30,10]] w=5, [[330,66,12]] w=7 (**needs `-b`**: board 330-66-12 is w=9), [[330,66,15]] w=8, [[334,88,13]] w=8, [[336,56,11]] w=6, [[336,88,14]] w=8, [[342,90,13]] w=8, [[344,90,14]] w=8, [[352,44,13]] w=6, [[360,60,11]] w=6, [[368,46,13]] w=6, [[384,48,14]] w=6, [[384,64,11]] w=6.
- **LOCAL27 (15 codes, audit running):** [[352,32,11]] w=5, [[390,78,14]] w=7, [[396,36,11]] w=5 (**submit as `396-36-11-b`**: board 396-36-11 is w=12; the study zip already uses the `-b` name), [[410,82,14]] w=7, [[432,48,16]] w=6, [[440,88,14]] w=7, [[448,56,15]] w=6, [[456,118,16]] w=8, [[464,58,15]] w=6, [[464,120,16]] w=8, [[470,94,15]] w=7, [[480,60,15]] w=6, [[480,96,14]] w=7, [[486,54,16]] w=6, [[496,62,15]] w=6.
- **LOCAL32 (14 codes, audit running):** [[484,44,12]] w=5, [[506,46,12]] w=5, [[528,48,12]] w=5, [[572,52,12]] w=5, [[590,118,16]] w=7, [[608,156,18]] w=8, [[610,122,16]] w=7, [[612,68,18]] w=6, [[616,56,12]] w=5, [[616,158,18]] w=8, [[620,124,16]] w=7, [[630,126,16]] w=7, [[640,128,17]] w=7, [[720,60,13]] w=5. No board (n,k,d) collisions.
- **LOCAL36 (5 codes, audit pending):** [[768,64,13]] w=5, [[792,88,19]] w=6, [[800,204,20]] w=8, [[810,162,17]] w=7, [[952,242,20]] w=8. No board (n,k,d) collisions.

Weights for LOCAL27/32/36 were computed from the check matrices (max row weight; uniform within each side, verified).

## 6. Duplicates and overlaps to skip

- **Against ahrazzle PRs:** all 8 LOCAL3 codes (= open PRs #18451–#18460); LOCAL11 bonus `158-44-9`. Skip.
- **Against cache drafts:** the 8 qldpc9 drafts duplicate LOCAL3 (same codes, upstream-schema reformatting — different file hashes, same (n,k,d,w)). Skip.
- **Cross-study duplicates:** none among LOCAL11/16/27/32/36 main code lists. The only overlaps are the bonus/draft cases above and:
  - LOCAL27 `challenge-codes.zip` → `codes/396-36-11-b.json` is **byte-identical** (same SHA-256) to `deliverable/data/codes/396-36-11.json` — same code, count once.
  - LOCAL11 bonus `126-42-8-qc.json` and cache draft `126-42-8.json` are the same code ([[126,42,8]] w=8); count once, and only after the interrupted audit completes.
- **Against board main (11,658 entries on `codes/`):** no study code duplicates an entry in (n,k,d,w). Seven share (n,k,d) at lower weight and are distinct codes needing `-b` slugs: LOCAL11's 90-30-7, 138-46-8, 138-48-6, 144-50-6, 168-56-8; LOCAL16's 330-66-12; LOCAL27's 396-36-11. Board also holds 126-42-8 at w=9 (our w=8 draft is distinct).

## Bottom line

- Submit now: **35 codes** from LOCAL11 (5 with `-b` suffixes). LOCAL3: nothing new (all 8 already open as PRs).
- After audits complete: **82 codes** from LOCAL16 (48), LOCAL27 (15), LOCAL32 (14), LOCAL36 (5); 2 of them need `-b` suffixes (330-66-12, 396-36-11).
- Skip: 8 LOCAL3 codes (open PRs), LOCAL11 bonus 158-44-9 (open PR #18453), 126-42-8 until its interrupted peer audit is redone.
- `$HOME/.cache/aletheia-snaps/unitary_qldpc9_submit` (2.6 GB) is safe to delete.
