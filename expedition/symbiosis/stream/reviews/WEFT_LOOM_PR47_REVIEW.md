# Independent Non-Author Executable Review: `Moissanite-Labs/weft-loom#47`

- **PR:** `Moissanite-Labs/weft-loom#47` (`OPEN`, `isDraft=True`, `isPrivate=False`)
- **Title:** *"Proposal (not approved): sample several calls at once in the training loop"*
- **Author:** `@orda-aska`
- **Branch / Exact Audited Head:** `proposal/parallel-sampling` @ `fa18023ec849938282996f60d275f6a25ce08ac2`
- **Exact Git Tree:** `8cab656ef53f9ac0f07682e3056af4aca76d6949`
- **Stacked Base / `origin/main`:** base `experiment/repair-signal-train-2026-11-21` @ `367ee3d8` (`2` commits in PR: `bfdd598`, `fa18023`); `origin/main` `4b6b714500e377db5442036364c861a11d14caec` (`git merge-tree --write-tree origin/main HEAD` clean, `rc=0`)
- **Scope Verified:** All `17/17` changed files under `experiments/repair-signal-train-2026-11-21/` (`+2,460/-142` in PR diff; `GHA_DIFF=0` vs both `main` and stacked base; **`LOCKED_HARNESS_DIFF=0`** — `episodes.py`, `evaluate.py`, `latch.py`, `ratchet.py`, `receipts.py`, `vendor/rsig.py`, and `decisions.json` are `100%` untouched)
- **Recommended GitHub Review Action:** **`REQUEST_CHANGES`** *(strong engineering, locked-harness invariance, clean 3-mode `625`-test replay, and transparent `PREREG.md` scoping; blocked by one live-reproduced interrupt-accounting bug — `WL47-01` [HIGH] — where `SIGINT`/`SIGTERM`/`SIGHUP` arriving while awaiting the head call drops episode `i` unsettled from `finish()`, can silently lose oversize token overruns, and omits episode `i` from `replies.jsonl`)*

---

## Steelman Summary (What Works Well)

Before the blocking defect, the underlying proposal and implementation are notably disciplined:
- **Zero drift on locked harness & default plan:** `episodes.py`, `evaluate.py`, `latch.py`, `ratchet.py`, `receipts.py`, `vendor/rsig.py`, and `decisions.json` have zero diff. Default `--window 1` preserves the exact first-pilot plan fingerprint (`588a6b6c0082ae7a1b898dade6d4ec713ead807eceeef967a4e927e341c57aa0`), while `--window 8` mints distinct plan fingerprints (`40569a55f0b7e47c71752101a017d4e8562daaa9c6105cc34edcd17aee04b027` for pilot, `7bf7b52930475ebaaa15866b21d88417a5901194d0c91ddc1d4890cdecd12df1` for full) so a fresh approval row is strictly required.
- **Honest retry and overshoot analysis:** Disabling library-level retries (`RetryConfig(enable_retry_logic=False)`) for `window > 1`, statically checking every link of the SDK path in `checks/tinker_api_check.py` (`48 OK, 0 MISMATCH, 10 UNSETTLED, 1 NOTE`), settling wrong-sequence-count responses against all returned tokens before refusal, explicitly disclosing unbounded per-call oversize overshoot in `PREREG.md:454`, and exercising real child-process `SIGKILL` mid-window (`tests/_window_child.py`) are all well-engineered.
- **Clean verification & hygiene:** `aletheia v2.0.0 audit-check` passes cleanly (`84` files, `0` bare `assert`s, `0` leaks, `0` pycache, `0` safety findings), `pilot/pilot-2026-11-22-a/SHA256SUMS` passes `10/10 OK`, and the full `625`-test unit suite (`10` skipped), `dryrun.py` (`46` checks), and `pilot/summarize.py` (`0` problems) all pass identically across `-I -B`, `-I -O -B`, and `-I -B -W error`.

---

## Blocking Finding

### `WL47-01` [HIGH] — `KeyboardInterrupt` (`SIGINT`/`SIGTERM`/`SIGHUP`) during head-call await drops episode `i` unsettled from `finish()`, silently loses oversize token overruns, and omits episode `i` from `replies.jsonl`

- **Locations:**
  - `experiments/repair-signal-train-2026-11-21/tinker_backend.py:713-718` (`WindowedResponder.__call__`)
  - `experiments/repair-signal-train-2026-11-21/driver.py:224,480` (`finally: settled(resp)`)
  - `experiments/repair-signal-train-2026-11-21/pilot_cli.py:39-47,181-198,215-220,409-410` (`Recording.__call__`, `Recording.finish`, `_interrupt`)
- **Mechanism:**
  `WindowedResponder.__call__` pops the head call from `self.pending` *before* awaiting it (`tinker_backend.py:713-717`):
  ```python
  self._top_up()
  flight = self.pending.popleft()                # L713: episode i removed before await
  out = self._collect(flight)                    # L714: blocks in flight.future.result() (L652)
  self.last_returned, self.reached = self.returned_ids[i], True
  reply = self.codec.reply(out, self.cap)
  except Exception as exc:                       # L717: does NOT catch KeyboardInterrupt
      self._fail(exc, i)
  ```
  Because `KeyboardInterrupt` (also raised for `SIGTERM` and `SIGHUP` by `pilot_cli._interrupt` at `pilot_cli.py:409-410`) inherits from `BaseException` rather than `Exception`, an interrupt arriving while blocked inside `flight.future.result()` (~99.9% of wall-clock sampling time) skips `except Exception:` with `flight` already popped from `self.pending` and `self.reached` still `False` (`L702`):
  1. **Episode `i` is never awaited or settled:** `driver.py`'s `finally: settled(inner)` calls `WindowedResponder.finish()` -> `_settle_all()` (`L661-672`), which drains only look-ahead calls `i+1 .. i+w-1`. Episode `i` stays at its open reservation (`97` tokens) instead of settling.
  2. **Oversize overrun on episode `i` is silently lost:** If episode `i` returns more tokens than reserved, `meter.settle` is never invoked for it, `BudgetStop` does **not** replace `KeyboardInterrupt`, and the excess billed tokens are omitted from the spend ledger — directly contradicting `PREREG.md:457,459` (*"an interrupt waits for every call in flight and settles it ... An oversize reply found while the calls are settled stops the run with the budget stop in place of the interrupt"*) and `tinker_backend.py:595-601`.
  3. **Episode `i` vanishes from `replies.jsonl`:** `pilot_cli.Recording.__call__` (`L218`) logs `"raised"` only when `getattr(self.inner, "reached", False)` is `True`, and `Recording._write_orphans()` (`L190-198`) logs `"drained"` only for `self.inner.orphans`. Neither sees episode `i`, contradicting `pilot_cli.py:39` (*"one line per call that reached the service"*).
  4. **`window=1` parity regression on interrupt:** `TinkerResponder.__call__` sets `self.reached = True` *before* `.result()` (`L524`) so `Recording` writes `"raised"`, whereas `WindowedResponder(..., window=1)` does not set `self.reached = True` until `L715`, omitting the interrupted call from `replies.jsonl`.
- **Why existing tests missed it:**
  `tests/test_window.py:473-507` injects `KeyboardInterrupt` *between* `resp(...)` calls inside a monkey-patched `evaluate_arm`, never inside `flight.future.result()`. (By contrast, `_send()` at `L639` catches `BaseException` to record `failed_send`, and `test_window.py:508-525` tests a *second* interrupt inside `finish()`.)
- **Live Adversarial Reproduction (verified on `fa18023e`, `window=4`, `ep0 = train-M-360000`, `limit = 97` sample tokens, `KeyboardInterrupt` injected on the first call to head `flight.future.result()`):**
  - *Normal 2-token head reply:* Caught `KeyboardInterrupt`; `.result()` call counts `[1, 1, 1, 1]` (`ep0` never re-awaited by `finish()`); `replies.jsonl` contains only `3` rows (`train-M-360001..03`, `ep0` missing); spend ledger contains `4` sample reserves `[97, 97, 97, 97]` and only `3` adjusts `[-95, -95, -95]` (`103` sample tokens recorded vs `8` actual).
  - *Oversize 500-token head reply:* Caught **`KeyboardInterrupt` (not `BudgetStop`)**; `ep0` missing from `replies.jsonl`; spend ledger records **`103` sample tokens vs `506` actually returned (`403`-token overrun silently lost)**.
- **Minimal Requested Fix:**
  1. Track `settled = False` on `_Flight` (set immediately when `self.run.meter.settle(...)` runs in `_collect`, preventing double-settlement if an interrupt lands after settlement).
  2. In `WindowedResponder.__call__` (`L713-715`), catch `KeyboardInterrupt` around `self._collect(flight)`: if `not flight.settled`, re-queue `self.pending.appendleft(flight)` before re-raising so `finish()` -> `_settle_all()` awaits, settles, checks for `BudgetStop`, and records episode `i` in `orphans` (hence `"drained"` in `replies.jsonl`); if `flight.settled` is already `True`, set `self.last_returned, self.reached = self.returned_ids.get(i), True` before re-raising so `Recording` logs `"raised"`.
  3. Add regression tests in `tests/test_window.py` raising `KeyboardInterrupt` on the head future's first `.result()` for both a normal reply (confirming settlement + `replies.jsonl` coverage, including `window=1`) and an oversize reply (confirming `BudgetStop` replaces `KeyboardInterrupt` and full oversize tokens are recorded in the ledger).

---

## Low-Severity Finding & Non-Blocking Note

### `WL47-02` [LOW] — `TinkerRun.__init__` accepts arbitrary truthy values for `sample_retries`
- **Location:** `experiments/repair-signal-train-2026-11-21/tinker_backend.py:372` (`self.sample_retries = bool(sample_retries)`).
- **Impact:** Direct Python callers passing a non-bool value such as `sample_retries="false"` silently coerce it to `True` (`_retry_config() == None`), re-enabling library retries. (Not reachable through `driver.start_run`, which passes `plan.window == 1`.)
- **Suggested Fix:** Match the strict type checks in `check_window`/`cost_usd`:
  ```python
  if not isinstance(sample_retries, bool):
      raise BackendError("sample_retries must be a bool")
  self.sample_retries = sample_retries
  ```
  with a small negative test in `tests/test_tinker_backend.py`.

### Non-Blocking Methodological Note — `ref_differing_windowed` is logged but ungated in `pilot_verdict`
- **Location:** `experiments/repair-signal-train-2026-11-21/driver.py:422-424,502-508`, `PREREG.md:473-476`.
- `PREREG.md:475` transparently notes that `window_adds_no_differences` (`window_check_differing <= ref_differing_sequential`) is a weak test whenever `ref_differing_sequential > 0` and instructs reading all three counts together.
- Note that `ref_differing_windowed` (`driver.py:507`) is computed and recorded in the pilot receipt but does not enter `pilot_verdict` (`L423-424`). Live check: if `window_check_differing=5`, `ref_differing_sequential=5`, and `ref_differing_windowed=10` (disjoint differences, so the windowed run disagrees with the committed first-pilot baseline on twice as many puzzles as the sequential run), `pilot_verdict` still returns `window_adds_no_differences=True`, `go=True`. Adding `m["ref_differing_windowed"] <= m["ref_differing_sequential"]` (or logging the overlap count) makes the 3-way check symmetric at zero extra API cost.

---

## Independently Verified Passing Checks (`fa18023ec849938282996f60d275f6a25ce08ac2`)

- **Repository & Scope Integrity:**
  - `isPrivate=False`, `GHA_DIFF=0` (vs `main` and vs stacked base `367ee3d8`), clean `git merge-tree` against `origin/main` (`rc=0`), **`LOCKED_HARNESS_DIFF=0`** (`episodes.py`, `evaluate.py`, `latch.py`, `ratchet.py`, `receipts.py`, `vendor/rsig.py`, `decisions.json`).
  - `pilot/pilot-2026-11-22-a/SHA256SUMS`: **`10/10 OK`**.
  - Pinned reference hash `pilot_cli.FIRST_PILOT_REPLIES_SHA256` matches `pilot/pilot-2026-11-22-a/replies.jsonl` verbatim (`577d90ddd50e2202da2dcb3d731c82e103e631060775999de496b70f6ebde824`, `100` episodes `train-M-360000..train-S-310049`).
- **Hygiene, AST & Safety (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):**
  - **`PASS`** across `experiments/repair-signal-train-2026-11-21`: `84` files (`50` `.py`, `11` `.json`), `0` CRLF, `0` pycache, `0` path/secret leaks, `0` syntax errors, `0` bare `assert`s, `0` unseeded RNG warnings, `0` JSON errors, `0` ancestor permission findings, `0` safety findings.
  - Independent regex scan of all `17` changed files confirmed `0` personal home paths and `0` live credentials (sole key-like string is synthetic test fixture `tml-FAKEKEY012` in `tests/test_pilot_cli.py`).
- **3-Mode Isolated Execution (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - Full unit test suite (`unittest discover -s tests`, `21` files):
    - `-I -B`: **`625` ran, `10` skipped, `0` failed**
    - `-I -O -B`: **`625` ran, `10` skipped, `0` failed**
    - `-I -B -W error`: **`625` ran, `10` skipped, `0` failed**
  - `dryrun.py`: **`46 checks, 0 failed`** in all `3` modes.
  - `pilot/summarize.py`: **`problems found: 0`** in all `3` modes.
- **Exact Plan Fingerprints, Cost Fractions & Mutation Inventory:**
  - `pilot_cli.py --print-approval-row` (`window=1`): `plan_id = 588a6b6c0082ae7a1b898dade6d4ec713ead807eceeef967a4e927e341c57aa0` (exact match to `pilot/pilot-2026-11-22-a/pilot-result.json`).
  - `pilot_cli.py --print-approval-row --window 8`: `plan_id = 40569a55f0b7e47c71752101a017d4e8562daaa9c6105cc34edcd17aee04b027`; rule totals `214,071` tokens (`1919973/20000000` USD, `~0.0960`); tokenizer delta verified exact (`34,109` prefill + `9,700` sample = `43,809` tokens, `+199327/20000000` USD -> `2048301/20000000` USD, `~0.1024`, matching `PREREG.md:478` and `data/cost-tokenizer.txt`).
  - `mutate.py` catalog verified: `538` total entries (`284` on changed files, `62` `window` entries, matching the PR description).

---

## Ready-to-Post GitHub Review Body (`REQUEST_CHANGES` / Draft Review on `fa18023e`)

> Independent executable review of `fa18023ec849938282996f60d275f6a25ce08ac2` (tree `8cab656ef53f9ac0f07682e3056af4aca76d6949`, all `17` changed files under `experiments/repair-signal-train-2026-11-21/`, `GHA_DIFF=0`, `LOCKED_HARNESS_DIFF=0`, clean `git merge-tree` vs `main`).
>
> **What verified cleanly:**
> - Locked harness (`episodes.py`, `evaluate.py`, `latch.py`, `ratchet.py`, `receipts.py`, `vendor/rsig.py`, `decisions.json`) is `100%` untouched, default `--window 1` keeps the exact first-pilot plan fingerprint (`588a6b6c...`), and `--window 8` produces a fresh fingerprint (`40569a55...`) with exact rational cost totals verified against `data/cost-tokenizer.txt` and `PREREG.md:478`.
> - Full isolated 3-mode replay (`-I -B`, `-I -O -B`, `-I -B -W error`): `unittest discover -s tests` **`625` ran, `10` skipped, `0` failed** across all `3` modes; `dryrun.py` **`46 checks, 0 failed`** × 3; `pilot/summarize.py` **`problems found: 0`** × 3; `pilot/pilot-2026-11-22-a/SHA256SUMS` **`10/10 OK`**; `0` bare `assert`s, `0` path/credential leaks, `0` safety findings.
> - Retry disablement (`RetryConfig(enable_retry_logic=False)`) for `window > 1`, `checks/tinker_api_check.py` audit, wrong-sequence-count settlement, and child-process `SIGKILL` coverage are all solid.
>
> **Blocking finding (`WL47-01` [HIGH]) — Head-call `KeyboardInterrupt` drops episode `i` unsettled and omits it from `replies.jsonl`:**
> - In `tinker_backend.py:713-718`, `WindowedResponder.__call__` pops `flight = self.pending.popleft()` *before* blocking in `self._collect(flight)` (`flight.future.result()`), and catches only `except Exception:`.
> - When `KeyboardInterrupt` (`SIGINT`, or `SIGTERM`/`SIGHUP` via `pilot_cli._interrupt`) arrives while awaiting the head call (~99.9% of wall-clock runtime), `flight` is no longer in `self.pending` and `self.reached` is still `False`:
>   1. `driver.py`'s `finally: settled(inner)` -> `finish()` -> `_settle_all()` drains only look-ahead calls `i+1..i+w-1` and **never awaits or settles episode `i`**.
>   2. If episode `i` was oversize, **`BudgetStop` does not replace `KeyboardInterrupt`** and the unreserved excess tokens are **silently omitted from the spend ledger** (contradicting `PREREG.md:457,459` and `tinker_backend.py:595-601`).
>   3. Because `self.reached` is `False` and episode `i` is absent from `self.orphans`, `pilot_cli.Recording` writes neither `"raised"` nor `"drained"` — **episode `i` vanishes from `replies.jsonl`** (also breaking `window=1` parity with `TinkerResponder`, which sets `self.reached = True` before `.result()` at `L524`).
> - Live reproduction (`window=4`, `KeyboardInterrupt` on head `future.result()`'s first call): with a normal 2-token head reply, `replies.jsonl` has `3` rows (`train-M-360000` missing) and the ledger leaves `ep0` unsettled (`103` recorded vs `8` actual); with a 500-token oversize head reply, **`KeyboardInterrupt` is raised instead of `BudgetStop`**, `train-M-360000` is missing from `replies.jsonl`, and the ledger records `103` sample tokens vs `506` returned (`403`-token overrun lost). Existing interrupt tests (`tests/test_window.py:473-507`) missed this because they raise `KeyboardInterrupt` between `resp(...)` calls inside `evaluate_arm` rather than inside `future.result()`.
> - **Minimal fix:** Track `flight.settled` (set when `meter.settle` runs in `_collect`), catch `KeyboardInterrupt` around `self._collect(flight)` in `WindowedResponder.__call__`, and re-queue `self.pending.appendleft(flight)` if `not flight.settled` (otherwise set `self.last_returned, self.reached = self.returned_ids.get(i), True`) before re-raising. Add regression tests in `tests/test_window.py` raising `KeyboardInterrupt` inside the head future's first `.result()` for both normal and oversize replies.
>
> **Small follow-ups (minor / non-blocking):**
> - **Low (`tinker_backend.py:372`):** `self.sample_retries = bool(sample_retries)` accepts truthy non-bools (e.g., `sample_retries="false"` silently enables retries for direct Python callers). Prefer strict `if not isinstance(sample_retries, bool): raise BackendError(...)`.
> - **Non-blocking (`driver.py:422-424,507`):** `ref_differing_windowed` is computed and logged but ungated in `pilot_verdict`; e.g., `(window_check_differing=5, ref_differing_sequential=5, ref_differing_windowed=10)` still passes `window_adds_no_differences=True`. Requiring `ref_differing_windowed <= ref_differing_sequential` (or reporting overlap) would make the 3-way check symmetric at zero extra API cost.
