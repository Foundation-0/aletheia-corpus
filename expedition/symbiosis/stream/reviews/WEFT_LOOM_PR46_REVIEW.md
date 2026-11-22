# Technical Peer Review: `Moissanite-Labs/weft-loom#46`

- **PR:** `Moissanite-Labs/weft-loom#46` (*"Training on exact feedback with Inkling 2 Mini: plan, harness and a pilot run (no registered result yet)"*, Draft, author `@orda-aska`)
- **Reviewed Commit:** `3b05df9458aba3db3624c8bfd08e05e4d50dee65` (`79` files changed: `78` added under `experiments/repair-signal-train-2026-11-21/` + `1` modified `experiments/README.md`)
- **Audit Scope:** Strictly read-only offline verification (zero paid service calls, zero edits to the repository, zero shared code in independent recomputations and adversarial probes).
- **Overall Assessment:** Unusually disciplined preregistration and verification engineering — especially the forced answer opening (`MESSAGE_MODEL + CONTENT_TEXT`) eliminating PR `#38`'s free-reasoning confound cleanly across all arms, the honest `go = false` no-go handling on `pilot-2026-11-22-a`, and zero-float exact rational receipts. Below are **8 concrete, live-reproduced findings** (`2` High spend/lock boundary bypasses, `5` Medium accounting/spec/verifier gaps, `1` Low hygiene nit) worth closing before amending the plan for the next pilot (especially if moving to parallel sampling), followed by exact cross-repo observations linking to `Moissanite-Labs/siliquant#27` and `Foundation-0/aletheia#10`.

---

## 1. What Held (Independently Reproduced Clean-Room)

Every offline deterministic artifact and arithmetic claim checked reproduced cleanly on `3b05df94`:

- **Static & Hygiene Gate (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` across `78` scanned files (`45` `.py`, `11` `.json`, `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` local path leaks, `0` JSON errors, `0` safety findings).
- **Committed Pilot File Integrity (`pilot/pilot-2026-11-22-a/SHA256SUMS`):** `10 / 10` files `OK`.
- **Byte-Exact Reproduction of Committed Outputs (`-I -B -W error` diff against committed files):**
  - `checks/e_floor.py` == `data/e_floor.txt` (`207/1000` mechanical E floor, `264/1000` lookahead E floor, `574/1000` mechanical C, `691/1000` lookahead C)
  - `checks/rule2_ties.py` == `data/rule2_ties.txt` (`159/491` train, `90/259` heldout1, `73/244` heldout2)
  - `checks/targets.py` == `data/targets.txt` (`1450 / 491 / 107` of `2048`, `440/440` moved-1 max-excess, `476/1000` one-subtraction)
  - `dryrun.py` == `data/dryrun.txt` (`44 checks, 0 failed`)
  - `cost.py` == `data/cost-rule.txt` (`172,549` pilot / `12,572,333` full rule tokens)
  - `power.py 400` == `data/power-400.txt`
  - `pilot/summarize.py` == `pilot/pilot-2026-11-22-a/summary.txt` (`200/200` rescored replies agree, `problems found: 0`)
  - `local-baseline/facts.py` == `local-baseline/facts.txt`
- **3-Mode Isolated `-I` Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`, bit-identical stdout):**
  - `local-baseline/check_seeds.py` (`1efed27b66cab78d...`: `560 lines, 100 distinct (tier, seed) pairs, 0 outside the pilot evaluation ranges`)
  - `local-baseline/facts.py` (`4d6035b8f5e65ecd...`)
  - `pilot/summarize.py` (`c3851d180e2ea21a...`: `problems found: 0`)
- **Zero-Shared-Code Exact Rational Recomputation:**
  - Pilot paired sign test (`28` adapter-only, `9` base-only, `n = 37`): exact one-sided `22017789/17179869184` (`0.001282`) and two-sided `22017789/8589934592` (`0.002563`).
  - Pilot timing projection (`514538026582 ns / 200 * 21000 + 56389111251 ns / 8 * 384`): exact `9455528355193/600000000000` hours (`15.759` h > `12` h gate -> `go = false`).
  - Pilot spend (`96688 * 3/4 + 68218 * 3/20 + 7381 * 1/2` over `10^6`): exact `108049/1250000` USD (`$0.0864`).
  - Pilot raw token ID audit across all `200` rows of `pilot/pilot-2026-11-22-a/replies.jsonl`: `200/200` replies terminated cleanly on `end_message` (`200010`, matching `data/tinker-api-check.txt:31`) with `0` interior token IDs `>= 200000` (confirming the forced answer opening held on all `200/200` real service calls).
  - Exact multinomial power spot checks (`n = 1000`, `alpha = 1/40`, `min_discordant = 10`, independent pure-`int`/`Fraction` implementation): `15%/2pt` (`0.3423` / cube `0.0401`), `15%/5pt` (`0.9824` / cube `0.9481`), and `25%/4pt` (`0.6968` / cube `0.3383`) all equal `power.py`'s exact `Fraction` output and `PREREG.md:208-213`. (`scipy` is not installed in this environment, so `checks/power_crosscheck.py` was not run.)
- **Test & Mutation Harness Checks:**
  - Full `python3 -I -B -m unittest discover -s tests` (all `18` test modules including `test_dryrun.py`): **`487` tests, `0` failures, `9` skipped** (`OK`; the `9` skips are live-service / real-tokenizer tests: `7` in `test_layout_real.py`, `1` in `test_api_check.py`, `1` in `test_pilot_cli.py`).
  - All `17` non-dryrun test modules individually under `python3 -I -B -W error`: **`484` tests, `0` failures, `9` skipped** (`OK`, `0` warnings; `dryrun.py` itself reproduced `data/dryrun.txt` byte-for-byte under `-I -B -W error`).
  - `mutate.py` registers `392` single-guard substitutions (static registry inspection; full 392-mutant loop was not executed offline).

---

## 2. Concrete Findings (Live-Reproduced on `3b05df94`, Ordered by Severity)

### 1. [HIGH] Symlink path-aliasing bypasses both the cross-restart spend ledger and `flock`
- **Where:** `tinker_backend.py:334-335` (`ledger_path = approvals_path + ".spend.jsonl"`).
- **Observed:** `PREREG.md:269` notes that *"two copies of the approvals file in two places make two ledgers"*, and assumes the owner prevents this by keeping one approvals file in an owner-writable directory (`PREREG.md:273`). Because `approvals_path` is not canonicalized with `os.path.realpath`, two symlinks (`link1.json`, `link2.json`) pointing to the **same** read-only (`0o444`) owner `approvals.json` inside a read-only (`0o555`) owner directory cause `TinkerRun` to create two separate ledgers (`link1.json.spend.jsonl`, `link2.json.spend.jsonl`) and two separate `.lock` files in the caller's writable directory.
- **Reproduced live:** Opened two concurrent `TinkerRun` instances on the identical `run_id` (`run-sym-1`) pointing via two symlinks to one `0o444` owner `approvals.json` in a `0o555` directory; both succeeded concurrently and created independent spend ledgers (`2 × ceiling` exposure without write access to the owner directory).
- **Suggested fix:** Resolve `real_approvals = os.path.realpath(approvals_path)` before deriving `ledger_path = real_approvals + ".spend.jsonl"` (and in `pilot_cli.py:187` `spend_from_ledger`), so symlinks and relative aliases always map to the single canonical ledger and lock file beside the owner's real approvals file.

### 2. [HIGH] Use-after-close on `TinkerRun` bypasses `flock`
- **Where:** `tinker_backend.py:358-397` (`TinkerRun.close`, `start_arm`, `train_step`, `checkpoint_sampler`, `base_sampler`) and `tinker_backend.py:419` (`TinkerResponder.__call__`).
- **Observed:** `TinkerRun.close()` states *"Releases the run lock. A closed run must not be used again"* and sets `self.lock_fd = None`, but no subsequent method checks `self.lock_fd is None`.
- **Reproduced live:** Started `r1`, called `r1.start_arm("C-pilot")`, called `r1.close()` (releasing `flock`), started `r2` on the same `run_id` with `resume=True` (acquiring `flock`), then called `r1.train_step("C-pilot", [datum], 1e-3)`. `r1` succeeded without holding the lock and appended to the shared ledger (`r1.meter.spent = 3/800000` while `r2.meter.spent = 0`), restoring the exact two-in-memory-meters concurrency hole that `flock` was added to close.
- **Suggested fix:** Add a `_require_open(self)` guard (`if self.lock_fd is None: raise BackendError("run is closed")`) called at the entry of `start_arm`, `train_step`, `checkpoint_sampler`, `base_sampler`, and `TinkerResponder.__call__`.

### 3. [MED] Two spend-meter edge cases in `TinkerResponder.__call__`
- **Where:** `tinker_backend.py:424-437`.
- **Observed (a) — Unrefunded `prefill` on `sample` `BudgetStop`:** Line `424` executes `meter.reserve("prefill", len(ids))` (writing and `fsync`ing a `reserve` entry to `spend.jsonl`) immediately before line `425` executes `meter.reserve("sample", limit)`. If line `425` raises `BudgetStop`, no service call is ever sent (`responder.reached == False`), yet the `prefill` reservation is never refunded and permanently reduces the remaining ceiling across restarts.
  - *Reproduced live:* With a ceiling strictly between `prefill_cost` and `prefill_cost + sample_cost`, `BudgetStop` raised with `reached=False` while `spend.jsonl` permanently recorded `669` `prefill` tokens (`2007/20000000` USD).
- **Observed (b) — Unsettled multi-sequence overrun:** When the service returns `len(seqs) != 1` (line `434-435`), `BackendError` is raised **before** `meter.settle("sample", limit, ...)` (line `437`). If a faulty service returns multiple sequences exceeding `limit`, the extra returned tokens are never recorded in `spend.jsonl`.
  - *Reproduced live:* A fake sampler returning `2` sequences of `80` tokens each (`160` tokens total vs. `limit = 97`) raised `BackendError` leaving the ledger stuck at `97` reserved (`63` returned tokens unrecorded).
- **Suggested fix:** (a) Check `meter.require_room({"train": 0, "prefill": len(ids), "sample": limit})` before calling `meter.reserve("prefill", ...)` (or refund `prefill` in an `except BudgetStop:` around line `425`); (b) settle `sum(len(q) for q in self.last_returned)` before raising `BackendError` when `len(seqs) != 1`.

### 4. [MED] Special-token handling inconsistency across `codec.py`, `PREREG.md:117`, and `pilot/summarize.py:296`
- **Where:** `codec.py:110-153` and `pilot/summarize.py:296`.
- **Observed:** `PREREG.md:117-119` states that *"any marker id or other special id of the tokenizer before the end marker ... is written into the stored text as `<|name|>`, so it breaks the reply grammar."* `Codec.opens_new_block()` (`codec.py:116-125`) checks `self.is_marker(i)` (covering both the 7 named markers in `_marker_names` and `tok.is_special_token(i)`), whereas `Codec.reply()` (`codec.py:146`) only checks `if i in self._marker_names:`. Meanwhile, `pilot/summarize.py:296` recomputes `new_block` purely from text via `sum(1 for r in rows if "<|" in r["reply"])`.
- **Reproduced live (both directions):**
  - *(a) False negative in `reply()` & `summarize.py`:* With a tokenizer marking `id = 999999` as special (`is_special_token(999999) == True`) and skipping special IDs during `decode()`, `[999999, ...valid answer..., end]` yields `opens_new_block = True` while `reply()` returns clean `'x0 = 0\nx1 = 0'` (passes the reply grammar without `<|...|>` and causes `summarize.py:296` to recompute `new_block = 0` against a recorded `1`).
  - *(b) False positive in `summarize.py`:* An ordinary reply containing literal ASCII `"<|fake|>"` yields `opens_new_block = False` at runtime, yet triggers `"<|" in r["reply"] == True` in `summarize.py:296`.
  - *(Note: `pilot-2026-11-22-a` was unaffected — verified `0/200` replies contained any ID `>= 200000` before `200010` or literal `"<|"`.)*
- **Suggested fix:** In `codec.py:146`, replace `if i in self._marker_names:` with `if self.is_marker(i):` emitting `"<|%s|>" % self._marker_names.get(i, "special_%d" % i)` so every special ID deterministically breaks the reply grammar as `PREREG.md:117` specifies; and in `pilot/summarize.py:296`, either inspect `returned` IDs (against pinned marker IDs) or record a boolean/int `opens_new_block` field per row rather than relying on substring `"<|"`.

### 5. [MED] `plan_fingerprint` does not bind pilot gate thresholds, sampling mode, `MODEL_ID`, or training hyperparameters
- **Where:** `driver.py:86-92` vs. `PREREG.md:313` and `README.md:205-207`.
- **Observed:** `PREREG.md:313` requires that after a pilot no-go, *"the amended plan has a new fingerprint"* so old approvals cannot authorize the amended plan. However, `plan_fingerprint(plan)` hashes only `Plan` fields (`name`, `arms`, `train_counts`, `seeds`, `epochs`, `eval1_counts`, `eval2_counts`, `cap`, offsets, `evals`) — it omits `PILOT_MAX_HOURS`, sampling concurrency mode (sequential vs. parallel), `MODEL_ID`, `LORA_RANK`, `LEARNING_RATE`, and `BATCH_SIZE`.
- **Reproduced live:** Changing `driver.PILOT_MAX_HOURS` from `12` to `16` (literally Option 2 in `README.md:206`) leaves `plan_fingerprint(cost.pilot_plan(96))` unchanged (`588a6b6c0082ae7a...`). Switching to parallel sampling (Option 1) likewise leaves the fingerprint unchanged unless encoded in `Plan`.
- **Suggested fix:** Include `model_id`, training hyperparameters (`lora_rank`, `learning_rate`, `batch_size`), sampling concurrency mode, and pilot gate thresholds (`pilot_max_hours`, `pilot_max_new_block`, `pilot_max_format_break`) inside `plan_fingerprint()` (or as explicit fields on `Plan`) before the first amendment.

### 6. [MED] Item 2 (format stratum) testability checks full-set pass rates instead of stratum pass rates
- **Where:** `driver.py:186-196` (`testable`) and `ratchet.py:268, 272` (`compare_arms`).
- **Observed:** When `compare_arms(..., test="stratum")` runs, `first_only` and `second_only` are computed strictly within the non-broken stratum (`a != "X" and b != "X"`), but `first_passed`, `second_passed`, and `n` are still the **full-set** counts (`first.passed`, `second.passed`, `first.n`, which include passes on episodes where the other adapter broke format).
- **Reproduced live:** On a synthetic `n = 100` comparison where only `15` episodes are in the non-broken stratum with `first` at ceiling (`15/15 = 100%`) and `second` at floor (`0/15 = 0%`), while outside the stratum `first` has `10` passes and `second` has `10` passes (full-set `25/100` and `10/100`), `driver.testable(cmp_["stratum"])` returns `True`.
- **Suggested fix:** Either return stratum-restricted `stratum_first_passed`, `stratum_second_passed`, and `stratum_n` from `compare_arms(..., test="stratum")` and check the `(5%, 95%)` floor/ceiling bounds on the stratum itself, or explicitly clarify in `PREREG.md:182` that the `5%/95%` bounds intentionally apply to full-set rates while only `min_discordant` applies within the stratum.

### 7. [MED] `pilot/summarize.py` does not cross-check `receipts.jsonl` bodies or `receipts.jsonl.replies.jsonl` digests/cuts
- **Where:** `pilot/summarize.py:423-444` (`run_section` and `store_check`).
- **Observed:** `run_section` calls `receipts.verify(receipts.jsonl)` (verifying internal chain hashes only) without checking how many receipts exist or whether the `eval` and `pilot` receipt bodies match `pilot-result.json` or `receipts.jsonl.replies.jsonl`. Likewise, `store_check` compares only `reply` text strings and skips verifying `e["sha256"] == evaluate.canonical_sha256(entry)`, `cuts` parity against `replies.jsonl`, and exact `descriptor` matching (`"pilot:adapter:C"` vs. fallback `"adapter"` on line `434`).
- **Reproduced live:** In a temporary copy of `pilot-2026-11-22-a/` where `receipts.jsonl` was replaced with a valid 1-line dummy chain `{"kind": "dummy_not_pilot", "x": 1}` and `receipts.jsonl.replies.jsonl` had `sha256` zeroed and all `cuts` flipped to `"1"` (with `SHA256SUMS` updated to test semantic verification independently of file hashes), `summarize.main(["--dir", tmp])` still exited `0` with `problems found: 0`.
- **Suggested fix:** Cross-check `receipts.bodies(receipts.jsonl)` against `pilot-result.json` (`eval` receipts for both models matching `outcomes`, `replies_entry_sha256`, `set_sha256`, `harness`; `pilot` receipt matching `measurements`, `go`, `run_id`), verify `canonical_sha256(entry) == e["sha256"]` and `cuts` parity in `store_check()`, and match `descriptor == "pilot:adapter:C"` explicitly.

### 8. [LOW] Minor JSON parsing and file hygiene nits
- **Where:** `tinker_backend.py:6-7, 66-67, 158, 164-179, 227`.
- **Observed:**
  - `load_approval` (`:158`) and `Ledger.replay` (`:227`) pass `parse_float=_refuse_float` without `parse_constant=_refuse_float`, so `NaN`/`Infinity` in extra fields silently parse as Python `float` (confirmed live on both).
  - `load_approval` (`:164-179`) returns on the first matching `run_id` without rejecting duplicate `run_id` rows (unlike `latch.load_registry:74`, which rejects duplicates).
  - Lines `66-67` repeat `sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))` twice; lines `6-7` still state *"Nothing here has been run against the real service"* after `pilot-2026-11-22-a`.

---

## 3. Cross-Org Synthesis (`siliquant#27` & `aletheia#10`)

### A. Quantization & Runtime Drift on Inkling 2 Mini (`Moissanite-Labs/siliquant#27` Bridge)
Both `local-baseline/results.jsonl` (local `Q8_0` under `llama.cpp b12613`, mode `F`, text `C`) and `pilot/pilot-2026-11-22-a/replies.jsonl` (Tinker service `base`, text `C`) evaluated the **exact same `100` greedy (`temp = 0`) forced-opening prompts** (`train-S-310000..310049` and `train-M-360000..360049`, cap `96`). Comparing those two committed files episode-by-episode yields:

| Slice | Exact Reply Match | Outcome (`P/F/X`) Match | Both Pass | Tinker-Only Pass | Local `Q8_0`-Only Pass | Discordant Pass/Fail |
|---|---:|---:|---:|---:|---:|---:|
| Tier `S` (`n = 50`) | `23 / 50` (`46%`) | `40 / 50` (`80%`) | `14` | `4` | `5` | `9 / 50` |
| Tier `M` (`n = 50`) | `28 / 50` (`56%`) | `45 / 50` (`90%`) | `9` | `4` | `0` | `4 / 50` |
| **All (`n = 100`)** | **`51 / 100` (`51%`)** | **`85 / 100` (`85%`)** | **`23`** | **`8`** | **`5`** | **`13 / 100`** |

Nearly half (`49/100`) of greedy trajectories diverge between local `Q8_0` and the Tinker service base model, flipping `13/100` exact-checker pass/fail outcomes (and `4-to-0` in Tinker's favor on harder Tier `M` puzzles, `13/50` vs. `9/50`). This provides a real-model empirical counterpart to the exact rational `Q8_0 -> Q4_0` greedy argmax-flip witness documented in `Moissanite-Labs/siliquant#27` (`studies/expedition-inkling-loom-tomography/`), and reinforces `PREREG.md:164` / `README.md:213`: local quantized exploratory results cannot stand in for the remote Tinker weights, and checking Tinker's own token usage / base model metadata remains valuable before scaling up.

### B. Alignment With `Foundation-0/aletheia#10` (`EMPIRICAL_CLAIMS.md`)
`weft-loom#46` is the cleanest live reference implementation in the org of `aletheia#10`'s Part E / Part I separation — currently sitting squarely at **`E1 PLANNED`** (frozen plan + calibrated dry run + pinned bytes + zero contact with sealed `heldout1`/`heldout2`, with the exploratory pilot honestly halted on a `no-go`). Notably, Findings `#1`–`#7` above map 1-to-1 onto `EMPIRICAL_CLAIMS.md`'s certifier gates:
- **Gate 1 (Plan & amendment hash):** Finding `#5` (`plan_fingerprint` missing gate thresholds / execution mode / hyperparams).
- **Gate 3 & Gate 10 (Bytes & append-only ledger):** Finding `#7` (`summarize.py` verifying chain hashes without binding receipt bodies & `cuts`).
- **Gate 4 & Spend Ratchet:** Findings `#1`, `#2`, `#3` (symlink aliasing, use-after-close, prefill/multi-seq settlement).
- **Gate 5 (Exact error accounting):** Finding `#6` (stratum vs. full-set pass rate in `testable()`).
- **Gate 9 (Guard mutation):** Adding regression tests + `mutate.py` entries for `#1`–`#7` closes each gap permanently.

### C. Practical Note If Choosing Parallel Sampling for the Next Pilot (`README.md:205`)
If the team selects Option 1 (parallel sampling) in the dated amendment to pass the 12-hour time gate, note that concurrent sampling will directly stress Findings `#1`–`#3`: `Meter.reserve()` / `Meter.settle()` and `ReplyLog.write()` will need a thread/process lock plus atomic `(prefill + sample)` ceiling reservation before launching each concurrent future, so multiple in-flight requests cannot simultaneously pass `spent + cost < ceiling` before flushing to `spend.jsonl`. Fixing `#1`–`#7` prior to adding parallel sampling will give the amended pilot a rock-solid trust boundary.
