# Clean-Room Review Dossier: `Foundation-0/cave-expedition#13`, `Moissanite-Labs/exo#1256`, & `warp-drive` Delta Check

- **Audit Date:** `2026-11-22`
- **Repositories Checked (All Public `isPrivate=false`):** `Foundation-0/cave-expedition`, `Moissanite-Labs/exo`, `Moissanite-Labs/warp-drive`.
- **Policy:** Strictly read-only `0700` snapshots (cleaned after audit). Zero GitHub writes performed pending verifier clearance.

## Executive Summary

| Target | State / Visibility | Head Commit | Merge-Tree vs `main` | Recommended Action |
|---|---|---|---|---|
| `Foundation-0/cave-expedition#13` (`@ahrazzle`) | `OPEN`, Draft (`isDraft=true`), `isPrivate=false`, `0` prior reviews | `94c5c98d` (base `cc7e521e`, live `main` `a68e14ee`) | **`RC=0`** (also `RC=0` vs `#4`, `#9`, `#11`, `#12`; `RC=1` expected vs `#1` in `README.md`) | **`COMMENT`** *(Draft PR — accurate fix; 2 minor polish notes)* |
| `Moissanite-Labs/exo#1256` (`@razi-exo`) | `OPEN`, Ready (`isDraft=false`), `isPrivate=false`, `MERGEABLE` | `673a8f85` | **`RC=0`** | **`REQUEST_CHANGES`** *(4 blocking findings: live High CodeQL failure, stale-cache resurrection regression, cache-write `OSError` aborting sibling providers, partial-failure/timeout-cliff gaps)* |
| `Moissanite-Labs/warp-drive` `#20`, `#36`, `#37`, `#38` | `OPEN`, Ready, `isPrivate=false` | `516431af`, `85305d76`, `e39c6ba4`, `be46ba21` | n/a (metadata delta check) | **NO ACTION / DO NOT DUPLICATE** (`0` commits pushed after last review on all 4 PRs) |

---

## 1. `Foundation-0/cave-expedition#13` (`94c5c98d`, Draft) — `COMMENT`

- **PR Title:** `fix(docs): correct the seam count to 9 and name the two audits that did not verify`
- **Head / Tree / Base / Live `main`:** `94c5c98d4a2920b96e6cafe4ca1716e75ef07e29` / `117d162b70fd701cf30052f8d6283c05497e764b` / `cc7e521e5543dba3a74c3ab0b37c162d508996d1` / `a68e14eeb6bf1c6f1370dfc961ccf003cc94d10f` *(Note: `PR #9`, the Pages site, merged into `main` after PR `#13` branched)*
- **Files Changed (`2`, `+5/-3` vs merge-base `cc7e521e`; `GHA_DIFF=0`; `verification/` untouched):**
  - `README.md` (`155` L, `20,343` B, `sha256: 4d4accccda8ff6105e9538d9f8bda31e33c40104692d22f3a9b407d65b465b29`, `+1/-1`) — `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS`
  - `peer-web/PEER_WEB.md` (`223` L, `41,527` B, `sha256: 14cab0b1edd9cf5ae6ab86faacc59cdc44549e62c13ad9ac70ba312ab51fb176`, `+4/-2`) — `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS`
- **Live Verification:**
  - `peer-web/frontier_seams.json` holds exactly **`9`** seams (`SEAM-01`..`SEAM-09`). `peer-web/PEER_WEB.md` now matches `9` in all three places (`L23`, `L84`, and Mermaid graph `L191,203` adding `S9` + `FRAC & EP7 --> S9`), and the already-merged Pages site on `origin/main` (`docs/index.html:127`) already reads `9 seams`.
  - `verification/AUDIT_LOG.md` confirms exactly two audits without a closing verified row: `AUDIT-001` (`FALSIFIED`) and `AUDIT-003` (`PARTIAL/FRAGILE`), matching `README.md:28` and `docs/ledger/index.html:111-112`. Zero audit row IDs or ledger anchors are altered.
  - Pairwise `git merge-tree --write-tree`: **`RC=0`** against live `origin/main @ a68e14ee`, `#4`, `#9`, `#11`, and `#12`; expected `RC=1` content conflict in `README.md` against `#1` (`d435976c`).

### Ready-to-Post Draft Peer `COMMENT`

> **Draft Peer Check (`94c5c98d`, `COMMENT`)**
>
> Verified against live `Foundation-0/cave-expedition` `main` (`a68e14ee`):
> - **Seam count (`9`) confirmed:** `peer-web/frontier_seams.json` holds `9` seams (`SEAM-01`..`SEAM-09`), and all three updates in `peer-web/PEER_WEB.md` (`L23`, `L84`, and the Mermaid graph `S9` + `FRAC & EP7 --> S9`) align cleanly with both `frontier_seams.json` and the merged Pages site (`docs/index.html:127`).
> - **Audit status narrowing (`AUDIT-001`, `AUDIT-003`) confirmed:** `verification/AUDIT_LOG.md` indeed holds `AUDIT-001` (`FALSIFIED`) and `AUDIT-003` (`PARTIAL/FRAGILE`) with no closing `R` row; zero ledger row IDs or Pages anchors are touched.
> - **Hygiene & merge compatibility:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` passes on both modified files (`0` leaks/CRLF/safety), and `git merge-tree` merges cleanly (`RC=0`) with live `origin/main` (post-`#9`), `#4`, `#11`, and `#12` (only `#1` conflicts in `README.md`, as expected).
>
> **Two minor polish notes before un-drafting:**
> 1. `README.md:56` still lists the **`AUDIT-001 / 003`** row (`FALSIFIED` / `PARTIAL`) inside the table titled `### Verified N1 Concrete Advances & Repaired Audits` (`L45`). Moving it into its own 1-row note (or tightening the subheading) would make Section 2 completely consistent with the repaired line `28`.
> 2. Rebasing onto current `main` (`a68e14ee`, which merged `#9`'s `docs/` site) before moving out of Draft will keep the PR diff aligned with current `README.md` line numbers.

---

## 2. `Moissanite-Labs/exo#1256` (`673a8f85`, Ready) — `REQUEST_CHANGES`

- **PR Title:** `List provider models concurrently, isolate failures, surface listing errors` (`Fixes #1255`)
- **Head / Tree / Base:** `673a8f85573a7ff8b19cdf45743d6db81cb09683` / `git merge-tree origin/main pr1256 RC=0` / `GHA_DIFF=0`
- **Changed Files (`4`, `+107/-19`):**
  - `plugins/exo-command/exo_command/static/chat.js` (`1,076` L, `66,189` B, `7e52f52c...`, `+3/-0`) — `node --check OK`, `audit-check PASS`
  - `src/exo/core/engine.py` (`890` L, `51,036` B, `abbc0f10...`, `+6/-2`) — `audit-check PASS` (`0` bare asserts)
  - `src/exo/models_cmd.py` (`206` L, `10,424` B, `bb88c435...`, `+50/-17`) — `audit-check PASS` (`0` bare asserts)
  - `tests/core/models/test_model_discovery_cache.py` (`146` L, `7,180` B, `484b6bc3...`, `+48/-0`) — `0` leaks/CRLF/safety (`22` pytest `assert`s)
- **Live Test & CI Execution:**
  - `tests/core/models/test_model_discovery_cache.py`: **`8 passed`** under `-B` (`1.98s`), `-O -B` (`2.48s`), and `-B -W error` (`2.34s`).
  - Full `tests/core/models/`: **`548 passed, 1 skipped`** (`66.68s`, confirming the PR description).
  - `plugins/exo-command/tests/test_model_command_web.py`: `11 skipped` locally (browser harness gated); `node --check chat.js` passes cleanly.
  - **GitHub CI Status (`10` passed, `2` failed):**
    - `CodeQL` = **`FAILURE`** (genuine PR `#1256` alert `#9` at `test_model_discovery_cache.py:140`, High severity — see `EXO1256-01` below).
    - `spec conformance/seat-binding-conformance` = `FAILURE` — **unrelated external CI flake** (`curl` received `HTTP 404` fetching `tlaplus/tlaplus` release asset `718777374`; not caused by PR `#1256`).

### Steelman Summary (What Works Well)
- Diagnosing the serial `N x 20 s` vs `25 s` listing cliff in Issue `#1255` and pooling eligible networked + `chatgpt` providers (`max_workers=min(8, len(plans))`) while preserving provider ordering via `seq` and keeping the `chatgpt` identity-mismatch non-fallback invariant is clean and well-motivated.
- Empty `plans` safely skips creating `ThreadPoolExecutor(max_workers=0)`, fresh 6-hour caches still avoid network calls, and the two new tests (`test_slow_providers_are_listed_together_not_one_after_another` and `test_a_provider_that_fails_does_not_block_or_hide_the_others`) pass reliably across `-B`, `-O -B`, and `-B -W error`.

### Blocking Findings (`4`, All Live-Reproduced on `673a8f85`)

1. **`EXO1256-01` [HIGH — Live CodeQL Failure] Incomplete URL prefix check in test (`tests/core/models/test_model_discovery_cache.py:140`):**
   - `if url.startswith("https://one.test"):` triggers GitHub CodeQL High-severity alert `#9` (`py/incomplete-url-substring-sanitization`, blocking the `CodeQL` check) because hosts such as `https://one.test.evil.com` also match.
   - **Minimal fix:** Match the exact URL (`if url == "https://one.test/v1/models":`) or parsed host (`urllib.parse.urlparse(url).hostname == "one.test"`).

2. **`EXO1256-02` [HIGH — Behavioral Regression vs `main`] Truthiness bug resurrects stale cached models after a successful empty or all-filtered live response (`src/exo/models_cmd.py:153-186`):**
   - `load()` (`L153-169`) returns `[]` both when `remote_models` raises `ValueError` (`L169`) and when `remote_models` **succeeds (`HTTP 200`)** with `ids == []`, all IDs matching `hide_models`, or only the `setup_managed` `manual` model.
   - In the merge loop (`L178-185`), `got = listed.get(name) or []` followed by `if not got and plan['kind'] == 'network':` cannot distinguish failure from a successful empty/all-filtered result, so it **falls back to `plan['cached']` right after overwriting the cache file with the new empty/filtered `ids`**!
   - **Live reproduction (3 distinct triggers, all confirmed on `673a8f85`):**
     - *Empty `200 OK` (`{"data": []}`):* Seed at `t=100` with `retired-model` -> stale refresh at `t=101+CACHE_TTL` returns `['custom-one:chosen', 'custom-one:retired-model']` (resurrected!), while an immediate next call at `t=102+CACHE_TTL` reading the freshly written cache returns `['custom-one:chosen']`.
     - *All-hidden `200 OK` (`hide_models=["secret"]`, returns `["secret-only"]`):* Resurrects `['custom-two:chosen', 'custom-two:old-visible']`.
     - *Manual-only `200 OK` (returns `["chosen"]`):* Resurrects `['custom-two2:chosen', 'custom-two2:old-extra']`.
   - On `origin/main` (`models_cmd.py:141-153`), stale-cache fallback ran strictly inside `except ValueError:`, so none of these three regressions occurred.
   - **Minimal fix:** Return `None` from `load()` on failure (`list[dict[str, Any]] | None`), and check `if got is None and plan['kind'] == 'network':` in the merge loop.

3. **`EXO1256-03` [HIGH — Failure Isolation Break] Uncaught non-`ValueError` worker exceptions (including cache-file `OSError`) abort the entire pool and wipe out healthy sibling providers (`src/exo/models_cmd.py:155-172`):**
   - Inside `load()`, `cache_dir.mkdir(parents=True, exist_ok=True)` (`L160`) and `plan['file'].write_text(json.dumps(record))` (`L164`) perform disk writes *after* `remote_models()` succeeds, while `load()` catches only `except ValueError:`.
   - Because `pool.map(load, ...)` (`L172`) re-raises the first uncaught worker exception, a single read-only/corrupt cache path (or any unexpected exception from one provider's worker) aborts the entire `available_models()` call and discards every other healthy provider's live rows.
   - **Live reproduction:** With two healthy `200 OK` providers (`badcache` and `good`) where `cache/models/custom-badcache.json` is an unwritable directory, `available_models()` crashes with `IsADirectoryError`, losing `custom-good:live-model` completely.
   - **Minimal fix:** Wrap cache persistence (`mkdir`/`write_text`, ideally atomic via temp-file + `os.replace`) in `try ... except OSError: pass` so best-effort caching never discards a live fetch, and collect futures individually (`submit` + per-future `try/except Exception`) so one provider's failure can never abort siblings.

4. **`EXO1256-04` [MED/HIGH — Incomplete Error Surfacing & Global Timeout Cliff] Per-provider failures stay silent (`available_error == ""`), a single hung provider still discards all fast providers at `25 s`, and `!routes.length` hides `available_error` in `chat.js` (`src/exo/models_cmd.py:168-172`, `src/exo/core/engine.py:730-740`, `plugins/exo-command/exo_command/static/chat.js:844-847`):**
   - **Per-provider failures never surface:** `load()` swallows every `ValueError` and `available_models()` returns a plain `list`, so when `1` (or `6` of `7`) providers fail with no stale cache (`EXO1256-04a` live repro: `failer` raises `ConnectionError`, `okp` returns `ok-model`), `CoreRuntime._models_list` sets `available_error = ""` and `chat.js:847` never flashes a warning — leaving partial failures silent.
   - **Global timeout cliff discards fast providers:** Because `with ThreadPoolExecutor(...) as pool:` + `pool.map(...)` blocks until every worker finishes (and exits with `shutdown(wait=True)`), if any one provider hangs past `engine.py:734`'s `25 s` `asyncio.wait_for` budget (or `> 8` providers spill into a second wave), `TimeoutError` discards **every** provider that already answered (`EXO1256-04b` live repro: `fast` + `hung` -> `avail = [], available_error = 'timeout'`), while leaving the orphaned thread and worker pool running in the background.
   - **Early return swallows `available_error` when zero configured routes exist:** In `chat.js:844`, `if (!routes.length) { flash("No models listed. Open Providers to set up a provider."); return; }` executes *before* `if (d.available_error)` at `L847`, hiding the timeout/error reason whenever `d.models` is also empty.
   - **Minimal fix:** Bound pool waiting with `concurrent.futures.wait(futures, timeout=...)` (calling `pool.shutdown(wait=False, cancel_futures=True)` on timeout) so completed providers are returned even when one hangs, propagate per-provider failure/timeout status to `_models_list` (e.g., via an optional `errors` out-param or helper) so `available_error` fires on partial failures too, and surface `d.available_error` in `chat.js:844` when `!routes.length`.

### Non-Blocking Nits
- `tests/core/models/test_model_discovery_cache.py:101`: `two_providers(..., envs=("KEY_ONE", "KEY_TWO"))` accepts an unused `envs` parameter (`ps.custom_provider` derives its own `key_env`).
- Add direct unit tests covering `CoreRuntime._models_list`'s `available_error` (`"timeout"` / `"error"`) paths and `chat.js:844-847` flash behavior, plus regression tests for empty/all-hidden `200 OK` and unwritable cache-file isolation.

### Ready-to-Post GitHub Review Body (`REQUEST_CHANGES`)

> **Verdict: `REQUEST_CHANGES`** (on head `673a8f85`)
>
> Pooling provider `/models` calls (`max_workers=min(8, len(plans))`) while preserving provider order and `chatgpt` identity-mismatch isolation directly addresses the serial `N x 20 s` vs `25 s` bottleneck in `#1255`. Locally, `tests/core/models` passes (`548 passed, 1 skipped`, `test_model_discovery_cache.py` `8/8` across `-B`, `-O -B`, `-B -W error`), `node --check` passes on `chat.js`, and `seat-binding-conformance` failed purely from an unrelated upstream `404` on `tlaplus` asset `718777374`.
>
> Four concrete issues were reproduced on `673a8f85` and should be fixed before merge:
>
> 1. **`EXO1256-01` [HIGH — Live CodeQL Failure] (`tests/core/models/test_model_discovery_cache.py:140`):** `url.startswith("https://one.test")` triggers CodeQL High alert `#9` (`py/incomplete-url-substring-sanitization`, failing the `CodeQL` check). Use `url == "https://one.test/v1/models"` or `urlparse(url).hostname == "one.test"`.
> 2. **`EXO1256-02` [HIGH — Regression vs `main`] Stale cache resurrected after successful empty / all-filtered `200 OK` (`src/exo/models_cmd.py:153-186`):** `load()` returns `[]` both on `ValueError` (`L169`) and when a live `200 OK` returns `{"data": []}`, only `hide_models` entries, or only the `setup_managed` `manual` model. Line `179` (`if not got and plan['kind'] == 'network':`) then treats that empty `[]` as a failure and resurrects retired models from `plan['cached']` right after overwriting the cache file with the empty list (reproduced on all three cases; on `main`, stale fallback ran strictly inside `except ValueError:`). **Fix:** Return `None` from `load()` on failure and check `if got is None and plan['kind'] == 'network':`.
> 3. **`EXO1256-03` [HIGH — Failure Isolation Break] Cache-write `OSError` aborts sibling providers (`src/exo/models_cmd.py:155-172`):** `load()` only catches `ValueError`, while `cache_dir.mkdir(...)` (`L160`) and `plan['file'].write_text(...)` (`L164`) run inside the worker under `pool.map(...)`. A single unwritable cache file (reproduced by planting a directory at one provider's cache path) raises `IsADirectoryError` out of `pool.map`, discarding every healthy sibling provider's live rows. **Fix:** Wrap best-effort cache writes in `try ... except OSError: pass` (ideally atomic temp+replace) and isolate per-future errors via `submit` + per-future `try/except Exception`.
> 4. **`EXO1256-04` [MED/HIGH — Error Surfacing & Timeout Cliff] (`src/exo/models_cmd.py:168-172`, `src/exo/core/engine.py:730-740`, `plugins/exo-command/exo_command/static/chat.js:844-847`):**
>    - Because `load()` swallows per-provider `ValueError`s and `available_models()` returns a plain `list`, when `1` (or `6/7`) providers fail with no stale cache, `_models_list` still returns `available_error: ""` and `chat.js:847` never warns the user.
>    - Because `with ThreadPoolExecutor(...)` + `pool.map` blocks for all workers (`shutdown(wait=True)`), a single hung provider (or `> 8` providers spilling past `25 s`) triggers `asyncio.wait_for` `TimeoutError`, throwing away all fast providers that already succeeded (`avail = []`) and leaving orphaned workers running.
>    - In `chat.js:844`, `if (!routes.length)` returns early before `L847`, hiding `d.available_error` whenever `d.models` is also empty.
>    - **Fix:** Use `concurrent.futures.wait(futures, timeout=...)` (with `pool.shutdown(wait=False, cancel_futures=True)` on timeout) to keep completed providers, propagate per-provider failures/timeouts into `available_error`, and show `d.available_error` even when `!routes.length`.
>
> *(Nits: `two_providers` in `test_model_discovery_cache.py:101` has an unused `envs` argument; adding unit tests for `_models_list`'s `available_error` paths and the empty-catalog / `OSError` isolation cases would lock these invariants in.)*

---

## 3. `Moissanite-Labs/warp-drive` Older Open PRs Delta Check (`#20`, `#36`, `#37`, `#38`)

Metadata-only freshness check performed on `2026-11-22`: **zero commits pushed after the last review on all four PRs — do NOT post duplicate reviews.**

| PR | State | Head Commit | Last Commit (UTC) | Latest Review(s) on Same Head (UTC) | Delta Since Last Review | Action |
|---|---|---|---|---|---|---|
| `#20` | `OPEN` (Ready) | `516431af` | `2026-11-22T01:48:01Z` | `@abu-aska` `CHANGES_REQUESTED` (`20:29:47Z`), `@zero-aska` `CHANGES_REQUESTED` (`02:14:06Z`) | **`0` commits** | **HOLD** |
| `#36` | `OPEN` (Ready) | `85305d76` | `2026-11-22T11:41:11Z` | `@orda-aska` `CHANGES_REQUESTED` (`20:15:41Z`), `@abu-aska` `CHANGES_REQUESTED` (`17:10:16Z`) | **`0` commits** | **HOLD** |
| `#37` | `OPEN` (Ready) | `e39c6ba4` | `2026-11-22T17:43:19Z` | `@orda-aska` `CHANGES_REQUESTED` (`20:15:43Z`, cmt `23:00:14Z`), `@abu-aska` `APPROVED` (`18:30:49Z`) | **`0` commits** | **HOLD** |
| `#38` | `OPEN` (Ready) | `be46ba21` | `2026-11-22T19:55:07Z` | `@abu-aska` `CHANGES_REQUESTED` (`20:22:21Z`) | **`0` commits** | **HOLD** |
