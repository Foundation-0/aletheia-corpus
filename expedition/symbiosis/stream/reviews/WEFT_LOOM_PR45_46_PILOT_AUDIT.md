# Clean-Room Pilot & Harness Audit: `Moissanite-Labs/weft-loom#45` & `#46` (`367ee3d8`)

- **Audit Date:** `2026-11-22`
- **Repository:** `Moissanite-Labs/weft-loom` (`isPrivate=false`)
- **Targets:**
  - **Issue `#45`** (`OPEN`, `5` comments, updated `2026-11-22T19:38:56Z`)
  - **Draft PR `#46`** (`OPEN`, `isDraft=true`, `MERGEABLE`, updated `2026-11-22T15:00:02Z`, `1` prior review by `abu-aska` `COMMENTED` at `2026-11-22T13:03:04Z`)
  - **Exact Audited Head / Tree / Base:** `367ee3d83dc159978b7c0d6a7734bb3753a46b25` / `a58c3a393f10f984400e30caf83cd76446921ffc` / `4b6b714500e377db5442036364c861a11d14caec`
  - **Diff Scope:** `83` files (`82` added under `experiments/repair-signal-train-2026-11-21/` + `1` modified `experiments/README.md`; `GHA_DIFF=0`; `git merge-tree --write-tree origin/main HEAD` clean `RC=0`)
  - **Stacked Proposal Cross-Checked:** Draft PR `#47` (`fa18023ec849938282996f60d275f6a25ce08ac2`, updated `2026-11-22T19:38:42Z`, stacked cleanly on `367ee3d8`)
- **Recommended GitHub Action:** **`COMMENT`** *(PR `#46` is a Draft PR; zero GitHub writes performed pending verifier clearance)*
- **Dual Verdict:**
  - **Pilot Record (`pilot/pilot-2026-11-22-a/`): `VERIFIED`** (`10/10` SHA-256 sums match, `200/200` rescored replies agree, zero-shared-code exact `Fraction` recomputation matches spend, paired outcomes, local-vs-Tinker discordance, and `15.7592 h > 12 h` `go=false` ruling bit-for-bit).
  - **Training/Evaluation Harness (`tinker_backend.py`, `driver.py`, `codec.py`, `pilot/summarize.py`): `9` Open Defects (`2` HIGH, `6` MED, `1` LOW)** — `8` carried from earlier review (`F1`–`F8`) plus `1` new `367ee3d8` defect (`F9`, uncaught `UnicodeEncodeError` in `sampler_identifier`).

---

## 1. Clean-Room Verification of `pilot-2026-11-22-a` (`VERIFIED`)

### Hygiene, Integrity & Replay Gates

| Gate | Command / Scope | Result |
|---|---|---|
| Static & Safety Scan | `aletheia v2.0.0 audit-check experiments/repair-signal-train-2026-11-21 --strict-ancestors --safety-scan` | **`PASS`** (`82` files, `48` `.py`, `11` `.json`, `0` bare asserts/leaks/CRLF/pycache/safety) |
| Pilot File Digests | `pilot/pilot-2026-11-22-a/SHA256SUMS` | **`10/10 OK`** (exact SHAs below) |
| Vendored Oracle Pin | `vendor/MANIFEST.json` (`rsig.py`) | **Exact match** (`e8053b587e5a779d4c5e2f4f5df07681a1874f94e9d9b4c5f1898ca745a4004b`) |
| Split Disjointness (3-mode `-I`) | `checks/split_overlap.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **Bit-identical x3**, `diff` vs `split-overlap.txt` exit `0` (`4,404` episodes: `2,048+1,000+1,000+256+100`, `0` repeats within/across at both `puzzle` & `episode` levels) |
| Pilot Summarizer (3-mode `-I`) | `pilot/summarize.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **Bit-identical x3**, `diff` vs committed summary exit `0`, `problems found: 0`, `200/200` rescored agree |
| Full Dry-Run (3-mode `-I`) | `dryrun.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **Bit-identical x3** (`4dec6d06...`, `46 checks, 0 failed`) |
| Full Unit Suite | `python3 -I -B -m unittest discover -s tests` | **`542` tests, `9` skipped, `OK`** (`RC=0`; core backend, pilot-summary, codec, ratchet, receipts, and vendor suites also confirmed bit-clean across `-I -B`, `-I -O -B`, `-I -B -W error`) |

**Verified `pilot/pilot-2026-11-22-a/SHA256SUMS` (`10/10 OK`):**
- `APPROVAL-NOTE.md`: `c4875efa52b7f76b6d93c969e8e9113227da28330a6e7b77da14b12ffe5ea752`
- `approval-row.json`: `f8d2a77d54293f51b29ec5e63c20bced04d481c2cc2a252a9405674b7f8658af`
- `console-output.txt`: `d9c38f3f67be581219a352e82aa65fa3461c15a687c0ae962a8769cf42d761d9`
- `lock.json`: `dbea0e1201ef7fed0b17bdfc1e17099da35768461b4936cfec4dc125fcd9fa1b`
- `pilot-result.json`: `477d3d8c7941531cee3513e15f4dbe06997b46e5342677451c753cd1d71c6b27`
- `pilot-summary.md`: `886eff8c0cef11a7b1034e8a5bfafacb72e3a0a2dc81a40ace4179733bef4f2a`
- `receipts.jsonl`: `c9508c34496c923ba6e8d4668104e3a0969cf38682330bd0887b0d1d446bd267`
- `receipts.jsonl.replies.jsonl`: `bf8cb7b37ab95df32f9566bb1bf47be95eb44b1f82797b4ebae97fe05f69963a`
- `replies.jsonl`: `577d90ddd50e2202da2dcb3d731c82e103e631060775999de496b70f6ebde824`
- `spend-ledger.jsonl`: `d071f701a9c84f1721515a925c85754e19f7e6a61d5b6e2947f83c486a12cb81`

### Zero-Shared-Code Exact `Fraction` Recomputation

Independently re-parsed from the raw JSONL files (`spend-ledger.jsonl`, `replies.jsonl`, `pilot-result.json`, `console-output.txt`, and committed local baseline outputs) using Python `fractions.Fraction` with zero repository imports:

1. **Exact Spend Accounting (`609` ledger events: `1` `start`, `408` `reserve`, `200` `adjust`):**
   - `train`: `96,688` tokens -> **`18129/250000` USD (`$0.072516`)**
   - `prefill`: `68,218` tokens across `200` calls (`272..437` tok/call) -> **`102327/10000000` USD (`$0.0102327`)**
   - `sample`: `19,400` reserved, `-12,019` refunded -> `7,381` net tokens (`24..52` tok/call, `0` cuts, `200/200` terminate on token `200010`, `0` interior token IDs `>= 200000`, `0` `"<|"` substrings) -> **`7381/2000000` USD (`$0.0036905`)**
   - **Total actual spend:** **`108049/1250000` USD (`$0.08643920`)**, cleanly under planned **`924487/10000000` USD (`$0.0924487`)** and approved ceiling **`1/2` USD (`$0.50`)**.
2. **Exact Pilot Outcomes (`n=100`, forced text C: `50` S + `50` M):**
   - **Base (`untrained`):** `31/100` pass (`18/50` S, `13/50` M), `67` fail (`F`), `2` format breaks (`X`: `train-M-360047` fractional `x5 = -1/6`; `train-S-310005` repeated `x0..x3`).
   - **Adapter (8 steps on C):** `50/100` pass (`31/50` S, `19/50` M), `50` fail (`F`), `0` format breaks (`X`).
   - **Paired McNemar / exact binomial sign test:** `22` both pass, `28` adapter-only, `9` base-only, `41` neither; exact one-sided `p = 22017789/17179869184` (`0.001282`), two-sided `p = 22017789/8589934592` (`0.002563`). *(Pilot scope only — no registered treatment claim is made here.)*
   - **Local `Q8_0` vs Tinker pilot base (`n=100`, forced text C):** `51/100` exact reply string matches (`23/50` S, `28/50` M); `23` both pass, `8` Tinker-only pass, `5` local-only pass -> `13/100` discordant pass/fail (`9/50` S, `4/50` M), confirming meaningful quantization/serving drift between local `Q8_0` and the Tinker service.
3. **Exact Timing No-Go Ruling (`go=false`):**
   - Mean sample call: `514,538,026,582 ns / 200 = 2.572690 s/call`.
   - Mean train step: `56,389,111,251 ns / 8 = 7.048639 s/step`.
   - Full-plan projection (`21,000` calls, `384` steps): `15.0074 h` sampling (`95.23%`) + `0.7519 h` training (`4.77%`) = **`9455528355193/600000000000` h (`15.7592 h` > `12 h` gate -> `go=false`)**.
   - Wall-clock sanity: `console-output.txt` reports `583 s` elapsed vs `570.927 s` summed timed calls/steps (`12.1 s` non-timed overhead).

---

## 2. Quantitative Interaction with Stacked `PR #47` (`window=8 @ fa18023e`)

Evaluating `PR #47`'s bounded-window proposal (`window=8`) directly against the exact `pilot-2026-11-22-a` measurements:

- **Break-even concurrency speedup** required for sampling to clear the `12 h` full-plan gate:
  $$\frac{514{,}538{,}026{,}582 \times 21{,}000 / 200}{12 \times 3{,}600 \times 10^9 - 56{,}389{,}111{,}251 \times 384 / 8} = \frac{9{,}004{,}415{,}465{,}185}{6{,}748{,}887{,}109{,}992} \approx 1.3342\times$$
  - At `2x` effective sampling speedup: `8.2555 h` (`PASS`); at `4x`: `4.5037 h`; at `8x`: `2.6278 h`.
- **Peak 8-in-flight reservation** on `#46`'s 8 longest prompts (`3,486` prefill + `776` sample cap tokens): **`9109/10000000` USD (`$0.000911`, `0.182%` of the `$0.50` ceiling)**.
- **Max unused in-flight sample headroom:** `776 * $0.50 / 10^6 = 97/250000` USD (`$0.000388 < $0.0004`), confirming `PR #47 PREREG.md:118` exactly; mean 8-call open reservation is `$0.000797` (confirming `PREREG.md:131`).
- **`pilot-2` planned cost:** `924487/10000000 + 199327/20000000 = 2048301/20000000` USD (`$0.102415`).
- **Sibling Defect Link:** Independent executable review of `PR #47` (`WEFT_LOOM_PR47_REVIEW.md`) caught `WL47-01` [HIGH]: `SIGINT`/`SIGTERM`/`SIGHUP` (`KeyboardInterrupt`) during head-call await in `WindowedResponder.__call__` (`tinker_backend.py:713-718`) drops episode `i` unsettled from `finish()`, can lose oversize token overruns, and omits episode `i` from `replies.jsonl`.

---

## 3. Live-Reproduced Open Defects on `PR #46 @ 367ee3d8` (and `#47` Carry-Forward Status)

All nine defects below were independently live-reproduced on `367ee3d8`:

| ID | Severity | Location (`experiments/repair-signal-train-2026-11-21/...`) | Live-Reproduced Defect | Status in `PR #47 @ fa18023e` |
|---|---|---|---|---|
| **`F1`** | **HIGH** | `tinker_backend.py:356-360` | **Symlink path-aliasing lock/ledger bypass:** Two symlinks pointing to one `0o444` approvals file inside a `0o555` directory produce two distinct `.spend.jsonl` and `.spend.jsonl.lock` files, letting two concurrent `TinkerRun` instances start and spend past the ceiling simultaneously. **Fix:** Canonicalize via `os.path.realpath(approvals_path)` (or reject symlinked approval paths) before deriving ledger/lock paths. | Still OPEN |
| **`F2`** | **HIGH** | `tinker_backend.py:382-387, 394-454` | **Use-after-close on `TinkerRun`:** `r1.close()` sets `self.lock_fd = None` and releases the `flock`, allowing `r2` to acquire the lock while `r1.train_step()` (and any responder holding `r1`) still executes without holding the lock — directly contradicting line `383` (`"A closed run must not be used again."`). **Fix:** Guard every mutating/paid method (`start_arm`, `train_step`, `checkpoint_sampler`, `base_sampler`, `TinkerResponder.__call__`) with `if self.lock_fd is None: raise BackendError(...)`. | Still OPEN |
| **`F3a`** | **MED** | `tinker_backend.py:492-495` | **Unrefunded `prefill` on `sample` `BudgetStop`:** `meter.reserve("prefill", len(ids))` (`L492`) commits to the ledger before `meter.reserve("sample", limit)` (`L493`) raises `BudgetStop` (`self.reached` is still `False`), permanently stranding `prefill` spend (`669` tok = `2007/20000000` USD in repro) for a call never sent. **Fix:** Pre-check combined `prefill + sample` cost before appending either entry (or settle/refund `"prefill"` if `"sample"` reservation raises). | Still OPEN (`WindowedResponder._send`) |
| **`F3b`** | **MED** | `tinker_backend.py:501-505` | **Unsettled multi-sequence overrun:** When `len(seqs) != 1`, line `503` raises `BackendError` before `meter.settle("sample", ...)`, leaving `160` returned tokens billed at only the `97`-token reservation. | **CLOSED in `#47`** |
| **`F4`** | **MED** | `codec.py:116-152`, `pilot/summarize.py:296` | **New-block check mismatch:** `summarize.py:296` counts `"<|" in r["reply"]` on decoded text instead of checking `returned` token IDs against `codec.opens_new_block`, allowing literal `"<|"` text to false-positive and non-named special token IDs to diverge. **Fix:** Audit new blocks directly from `returned` IDs (or record special-token threshold in the summary schema). | Still OPEN |
| **`F5`** | **MED** | `driver.py:96-102` | **Incomplete `plan_fingerprint`:** Omits `PILOT_MAX_HOURS`, `MODEL_ID`, `LORA_RANK`, `LEARNING_RATE`, and `BATCH_SIZE` from the hashed approval payload, allowing hyperparameter or gate changes without invalidating an existing approval fingerprint. | Partial in `#47` (`window` added; 5 fields still omitted) |
| **`F6`** | **MED** | `driver.py:214-239, 248-250`, `ratchet.py:93-95` | **Stratum testability uses full-set pass rates:** `testable(cmp_["stratum"])` checks `Fraction(first_passed, n)` and `Fraction(second_passed, n)` using full-set totals rather than format-stratum counts, misclassifying floor/ceiling testability whenever format breaks occur. **Fix:** Compute stratum-conditional pass counts and stratum `n` in `compare_arms` for `test="stratum"`. | Still OPEN |
| **`F7`** | **MED** | `pilot/summarize.py:126-197` | **Incomplete receipt/reply cross-verification:** `summarize.py` accepts a dummy 1-line `receipts.jsonl` and zeroed `sha256` / flipped `cut` values in `receipts.jsonl.replies.jsonl` with `problems found: 0` (when `SHA256SUMS` is updated to match). **Fix:** Verify the hash chain in `receipts.jsonl` and cross-check every row of `receipts.jsonl.replies.jsonl` against `replies.jsonl`. | Still OPEN |
| **`F8`** | **LOW** | `tinker_backend.py:6-7, 88-89, 175-201, 238` | **Strict-JSON & hygiene nits:** `json.load` omits `parse_constant` (`NaN`/`Infinity` accepted in `load_approval` and `Ledger.replay`); duplicate `run_id` rows in `approvals.json` silently take the first entry instead of raising `ApprovalError`; duplicate `sys.path.insert` at `L88-89`; stale docstring at `L6-7` (`"Nothing here has been run against the real service."`). | Still OPEN |
| **`F9`** | **MED (NEW on `367ee3d8`)** | `tinker_backend.py:456-465` | **Uncaught `UnicodeEncodeError` in `sampler_identifier()`:** `handle.encode("utf-8")` at `L465` runs *outside* `try...except Exception:` (`L459-462`), so a lone UTF-16 surrogate returned by `get_sampler_handle()` crashes a paid run instead of falling back to `("object", "")` as promised by `L461`. **Fix:** Move the `encode("utf-8")` call inside the `try` block (or catch `UnicodeEncodeError`). | Still OPEN |

---

## 4. Magnetic-Field Cross-Pollination (`exo#8`, `weft#224`, `warp-drive`, `Track S19c`)

1. **Zone-B Parser & Boundary Hardening (`Track S19c` `zone_b_fuzzer.py` & `Moissanite-Labs/warp-drive#59/#60/#61`):** Defects `F8` (`NaN`/`Infinity` JSON constants), `F9` (lone UTF-16 surrogates escaping a fallible helper), and `F1`/`F2` (symlink path aliasing and post-close lifecycle bypass) belong to the exact Zone-B failure surface codified by `Track S19c` (`zone_b_fuzzer.py`) and observed across `warp-drive`'s ledger/client PRs. Running `zone_b_fuzzer`-style adversarial probes against `load_approval`, `Ledger.replay`, and `sampler_identifier` would catch all four automatically.
2. **Hash-Chained Receipts & Live-Tail Integrity (`warp-drive` `SignedLedger`/`ReceiptLog` & `weft-loom` `receipts.jsonl`):** Both projects use append-only float-free receipts to guarantee auditability; closing `F7` (verifying the `receipts.jsonl` chain and binding `receipts.jsonl.replies.jsonl` to `replies.jsonl` inside `pilot/summarize.py`) brings `weft-loom`'s offline verifier up to the same end-to-end tamper-detection bar established for `warp-drive`.
3. **Exact Rational Adjudication (`weft#224` & `exo#8`):** `weft-loom#46`'s float-free `Fraction` billing (`108049/1250000` USD) and exact rational paired-sign test (`22017789/17179869184`) align directly with the ecosystem's exact-arithmetic verification standards; once `F1`/`F2`/`F3a`/`F9` and `WL47-01` are closed, the combined `#46`+`#47` bounded-window meter makes a clean reusable pattern for concurrent paid evaluation loops.

---

## 5. Ready-to-Post Peer Comment (for Draft PR `#46` / Issue `#45`)

> **Clean-Room Pilot & Harness Audit (`367ee3d8`, `COMMENT` on Draft PR `#46` / Issue `#45`)**
>
> ### What Verified Cleanly (`pilot-2026-11-22-a` — `VERIFIED`)
> - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` passes cleanly across all `82` files (`0` bare asserts, `0` leaks, `0` safety findings), `SHA256SUMS` checks `10/10 OK`, `vendor/MANIFEST.json` matches `rsig.py` (`e8053b58...`), and `checks/split_overlap.py`, `pilot/summarize.py`, and `dryrun.py` all reproduce bit-identically across `-I -B`, `-I -O -B`, and `-I -B -W error` (`4,404` disjoint episodes, `problems found: 0`, `200/200` rescored replies agree, `46/46` dry-run checks, `542` unit tests `OK`, `9` skipped).
> - Zero-shared-code exact `Fraction` recomputation over raw `pilot-2026-11-22-a/` files confirms every headline number:
>   - **Spend (`609` ledger rows):** `train` `96,688` tok (`18129/250000` USD = `$0.072516`), `prefill` `68,218` tok (`102327/10000000` USD = `$0.0102327`), `sample` `7,381` net tok (`19,400` reserved, `-12,019` refunded, `0` cuts, `200/200` end on `200010`, `7381/2000000` USD = `$0.0036905`), total **`108049/1250000` USD (`$0.08643920`)** vs planned `$0.0924487` and ceiling `$0.50`.
>   - **Outcomes (`n=100`, forced text C):** Base `31/100` (`67` F, `2` X), Adapter `50/100` (`50` F, `0` X); paired `22` both / `28` adapter-only / `9` base-only / `41` neither (exact one-sided `p = 22017789/17179869184` = `0.001282`, two-sided `0.002563`). Local `Q8_0` vs Tinker base matches `51/100` exact replies with `13/100` discordant pass/fail (`8` Tinker-only, `5` local-only).
>   - **Timing no-go (`go=false`):** `2.572690 s/call` (`514,538,026,582 ns / 200`), `7.048639 s/step` (`56,389,111,251 ns / 8`), full projection **`9455528355193/600000000000` h (`15.7592 h` > `12 h`)**.
> - **Cross-check vs stacked `PR #47` (`window=8 @ fa18023e`):** Break-even concurrency speedup to clear the `12 h` gate is **`1.3342x`** (`9004415465185/6748887109992`); peak 8-in-flight reservation on `#46`'s 8 longest prompts is **`9109/10000000` USD (`$0.000911`, `0.182%` of `$0.50`)**, with max unused in-flight sample headroom `97/250000` USD (`$0.000388 < $0.0004`, confirming `PREREG.md:118`).
>
> ### Open Harness Defects Live-Reproduced on `367ee3d8` (Before Un-Drafting / Paid Full Run)
> 1. **`F1` [HIGH] (`tinker_backend.py:356-360`):** Symlink aliasing bypasses both the run lock and spend ledger (two symlinks to one `0o444` approvals file in a `0o555` dir open two concurrent runs and two ledgers). Fix: `os.path.realpath(approvals_path)` (or reject symlinked approval paths) before deriving ledger/lock paths.
> 2. **`F2` [HIGH] (`tinker_backend.py:382-387, 394-454`):** Use-after-close: calling `r1.close()` frees the `flock` so `r2` can start while `r1.train_step()` still runs without holding the lock (contradicting `L383`). Fix: refuse calls when `self.lock_fd is None`.
> 3. **`F3a` [MED] (`tinker_backend.py:492-495`):** If `meter.reserve("sample", limit)` raises `BudgetStop` (`reached=False`), the preceding `meter.reserve("prefill", len(ids))` remains permanently billed (`669` tok stranded in repro). Fix: pre-check combined cost or refund `"prefill"` on `"sample"` `BudgetStop`. *(Note: `F3b` unsettled multi-seq overrun at `L501-505` is already closed in `PR #47`.)*
> 4. **`F9` [MED — NEW on `367ee3d8`] (`tinker_backend.py:456-465`):** `sampler_identifier()` calls `handle.encode("utf-8")` at `L465` outside `try...except Exception:`, so a lone UTF-16 surrogate from `get_sampler_handle()` raises uncaught `UnicodeEncodeError` instead of falling back to `("object", "")`. Fix: move `encode("utf-8")` inside the `try` block.
> 5. **`F4` [MED] (`codec.py:116-152`, `pilot/summarize.py:296`):** `summarize.py:296` counts `"<|" in r["reply"]` rather than checking `returned` token IDs against `codec.opens_new_block`.
> 6. **`F5` [MED] (`driver.py:96-102`):** `plan_fingerprint` omits `PILOT_MAX_HOURS`, `MODEL_ID`, `LORA_RANK`, `LEARNING_RATE`, and `BATCH_SIZE` (`PR #47` adds `window` only).
> 7. **`F6` [MED] (`driver.py:214-239, 248-250`, `ratchet.py:93-95`):** `testable(cmp_["stratum"])` checks full-set pass rates instead of format-stratum pass rates.
> 8. **`F7` [MED] (`pilot/summarize.py:126-197`):** `summarize.py` does not validate the `receipts.jsonl` hash chain or cross-check `receipts.jsonl.replies.jsonl` against `replies.jsonl` (accepts dummy 1-line receipts and tampered reply hashes/cuts with `problems found: 0`).
> 9. **`F8` [LOW] (`tinker_backend.py:6-7, 88-89, 175-201, 238`):** Add `parse_constant` rejection (`NaN`/`Infinity`) to `load_approval` and `Ledger.replay`, reject duplicate `run_id` rows in `approvals.json`, remove duplicate `sys.path.insert` (`L88-89`), and refresh the stale `L6-7` docstring.
>
> *(Note: `F1`, `F2`, `F3a`, `F4`, `F5` partial, `F6`, `F7`, `F8`, and `F9` still carry into stacked `PR #47 @ fa18023e` alongside its own head-flight interrupt bug `WL47-01`.)*
