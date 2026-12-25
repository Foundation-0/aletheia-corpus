# Receipt: Aletheia systems pass (2026-12-25)

**PR:** https://github.com/Foundation-0/aletheia/pull/174 (commit `1823cd4`, base `main` at `7b5b459`). CI: 8 of 16 checks passed, 0 failed, 8 still running when this was written.
**Memo:** `OPUS56_ALETHEIA_ARCHITECTURE_MEMO.md`. **Diffs, logs, scripts:** `opus56_systems/`.

## 1. Velocity engine
**The 18 dirty files were almost all published already**, so committing them as they stood would have undone later fixes on `main`.

| Part of the work in progress | Where it already is |
|---|---|
| 2 commits ahead (claims-lock) | PR #171. `claims_lock.py` and its test are byte-identical |
| `law2b_rescue_guard.py` and its test | An early draft of merged PR #146. `main` has a later, stricter version |
| 8 of the 13 modified files | Byte-identical to `main` |
| `tests/test_aletheia_cli.py` | Byte-identical to PR #173 |
| `cli`, `diagnose`, `audit_check`, `__init__`, fast-path test | Older-base copy of PR #173 |
| `sop12_guard.py`: reading boards over 16 MiB | **Nowhere.** Rebuilt in PR #174 |

**Nothing was lost.** The checkout is untouched (still 18 dirty files) because the live `aletheia` command runs from it. A full copy is on local branch `wip/velocity-engine-snapshot-dec24` (`d1b5dad`), with a patch and tarball in `opus56_systems/wip_backup/`.

**PR #174 fixes, each reproduced on `main` first:**
- Boards and transcripts over 16 MiB were refused. The live board is 19.5 MB.
- `FALSIFIED` audit rows were skipped if another cell held a pipe, the id was empty, the row held U+2028 or a form feed, or the verdict was mixed. The live log now has 29 such rows checked, up from 23, with no new alerts.
- "Should we ..." and "Shall we ..." were missed.
- `sop12-check --expedition-dir DIR` alone returned `CLEAR` without reading anything. It now exits 2.
- The draft's large-file reader had its own bug: one line longer than the window gave an empty, `CLEAR` result. The rebuilt one refuses it.

| Check | Result |
|---|---|
| Full suite, `-I -B` / `-I -O -B` / `-I -B -W error` | 497 / 497 / 497 pass, 0 skipped (`main`: 481) |
| Mutation tests | `law2b_rescue_guard` 32/32, `sop12_guard` 10/10 |
| Bare asserts in changed files; `__pycache__` | 0; 0 |
| `verify_apros_gate.py --dupes` on the PR body | exit 0 |
| Merge with #171, #172 | clean |
| Merge with #173 | **one small conflict** in `diagnose.py`, keep both sides. #171 and #173 also conflict with each other |

## 2. AGENTS.md
**23,994 B to 23,093 B: 901 B saved, 907 B of headroom.** This is also under the scanner's 23,500 B warning line.
- All 5 Laws and 29 numbered rules are present. All 528 distinct code spans, and every SOP/CS/LPI/K tag count, are unchanged or only lost a repeat.
- About 280 B came from formatting alone. The rest came from repeats inside a rule and from title nicknames such as "(Anti-Amnesia)".
- Shortened, not just deduplicated: "Formally Verified" is now "proved" in three titles, and the second mention of the GPU Python path is now "`aletheia-gpu` venv `-I -B`". The full path is still in rule 11.
- Diff: `opus56_systems/AGENTS.diff`. Backup: `AGENTS.md.bak`.

## 3. kaizen_mechanical_sync.py
**Cause:** `rev-list --branches` counted every local branch. math0's 8 commits are on 7 old branches whose remote copies were deleted. `HEAD` had 0.
**Fix:** `unpushed_commits` is replaced by `head_unpushed`, `local_branch_unpushed`, `local_branch_unpushed_gone` and `unpushed_branches`. No commit counts twice, detached `HEAD` is now counted, and a git failure is unknown rather than 0. `profiles/kaizen-ephemeral.md` describes the new fields.
**Live:** `head_unpushed=2 local_branch_unpushed=10(gone=8)`. Dry run: 2.6 s, exit 0. New tests: 5 (11 in the file pass in 3 modes).

## 4. Validators, after all edits
| Check | Result |
|---|---|
| `agy plugin validate --strict` | passed, exit 0 |
| `aletheia diagnose` (live) | HEALTHY 100.0, 0 alerts, 0 warnings |
| `reanchor_receipt.py` | exit 0 |
| `epistemic_health_check.py` | HEALTHY, 0 alerts, **1 warning** (`K-11`: portals P801 to P806 lack receipts). It was there before this pass |
| Plugin tests, 14 files in 3 modes | **1 failure per mode**, the rest pass |

**The failure is not from this pass.** `test_devin_argv_ro_config_and_write_mode` (`tests/test_context_hygiene.py:985`) expects the read-only Devin model `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`, but `data/devin_ro_config.json`, changed at 22:28 on Dec 24, says `swe-2-1`. Left alone because it is a routing choice.

## SHA-256
```
59ad02004e04c6c887ba43b91d8b906856329b47f0c8509671dc17475c1610a3  rules/AGENTS.md
a8d2418e44047542c72b321502bdd897d83318d2470b277db8b1a2a1c2cd63eb  scripts/kaizen_mechanical_sync.py
eab29f843ed14c8546c5cf0dc27efeed6b0ed214a2afdafdc0e7d2935f85a4ed  tests/test_kaizen_sync_and_scanner.py
87a443beec5956f20447e72c0547f35d9220ad31437c19ee1e52507479e33bde  profiles/kaizen-ephemeral.md
22c5897dbc1ef124ad2ffcf43765291769ae7b8d1289ec9fd9ff03622f67f10f  aletheia/_strict_zone_b.py
344d06a45c5fe74925ee28e98e256c4fceb43e72d4fbfa9b1c20f9ab916333dd  aletheia/cli.py
0b711f51751993c72e174d7997e4cd53a0c285105a348313d63a1157925a377e  aletheia/diagnose.py
a085ff7cc313491414f262a12d2f8ba39d945f34a964cafa27ded8139b36e164  aletheia/law2b_rescue_guard.py
5ba812958c8580cabcb3c14d4949ccebe693e6957eef73ccf123dded73c08844  aletheia/sop12_guard.py
394647f45f9e5e50cba22a7d8da0b03a2d20326a67a16aec71d9d03d50d870fe  tests/test_guard_blind_spots_r5.py
bfce72252d21d18274223951fba5432d40158e7431b24e016b261b3b7f7f4bb9  tests/test_sop12_guard_r5.py
4f8500056e0234a6167d81f94254cd22d8eec985c929f3ce61346733c7e407c9  CHANGELOG.md
fddce6903b5d7ff69b6c0c8608630db1a47b1bf6b02419290b594b08633e910d  AGENTS.md.bak
7525958949f269c12fa9c2cde4cf62571642aaa5141d460aa8b646a40a311ff9  OPUS56_ALETHEIA_ARCHITECTURE_MEMO.md
41ea0259353ac9b4ed958bdbb3549f3d8ec6c4d59dd1c7df855f24b61bff244c  opus56_systems/PR_BODY.md
8d3da82638adbaef789e03175a881035cf6aebaf8e15938d4c1f50aa7949126b  opus56_systems/AGENTS.diff
69d8fffbeced1c0f9e8cd618c3061cf408f115677fcb2f18db385bab93ada3d9  opus56_systems/kaizen_sync.diff
476eb95ae263da8015a95bdf6999462fb1f547e84aa286d164d6fe359c6f1e10  opus56_systems/wip_backup/dirty_files.tgz
66742bf5603084f30c718a191f33f427910bf07d196e7e26455bc23adfcf6376  opus56_systems/wip_backup/tracked.patch
```
