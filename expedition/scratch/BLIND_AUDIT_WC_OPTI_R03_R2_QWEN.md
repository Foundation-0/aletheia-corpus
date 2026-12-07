Audit complete. All files read in ≤450-line slices; every R1 item independently re-derived from raw inputs; headline math recomputed by hand from `raw_step_times_s`/`raw_losses`/ledger arrays; two adversarial leads confirmed with exact evidence.

VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=4

---

## 1. R1 Closure Matrix

| ID | Status | Evidence (`file:line`) |
|---|---|---|
| **P1-1** R5 negative-control self-tests | **CLOSED** | `verify.py:846-985` `run_r5_self_tests` = 62 in-memory controls; every `require` code exercised (JSON `:872-877`, scope `:880-887`, E2E `:890-908`, budget `:911-913`, Part1/3 `:916-923`, CPU16 `:926-933`, summary/hard-gates `:936-947`, tables `:950-975`). Non-vacuous consistent-corruption controls: P2a loss identity `:899-908`, CPU16 raw-geomean `:929-933`, hard-gate `:940-947`, dup table-id `:973`. Positive control `:853`. |
| **P1-2** Tautologies removed / raw re-derivation + table parity | **CLOSED** | E2E median/mean/std(`n-1`)/tok_s/speedups/VRAM+fit/loss/NVML re-derived `verify.py:161-334`; K1152 `:384-396`; 24L speedup+cut+Kirchhoff `:399-431`; P3 `:434-475`; CPU16 16 rows `:477-512` + all 5 geomeans (incl. primary14/tokenization) `:514-560`; `derived_summary` strict-eq `:790-833`; 6 tables counted / 35 rows cell-checked `:578-745`. No `k1152/24L/P3/cpu16` copy-through remains. |
| **P1-3** Row-0 8-vs-128 experts & MXFP8 scope | **CLOSED** | `REPORT.md:72`; `results.json:1455` (`row0_audit_scope_disclosure`), `:1461-1466` audits all `quant_format="nvfp4"`, `:1657-1662` `8` mxfp8 banks; mechanism `modal_round3_h200_suite.py:155-180` (`bank.data[:n_exp]`, `n_exp=8`, separate full-128 `torch.equal`). |
| **P1-4** NVML whole-subprocess window vs n=20 | **CLOSED** | `REPORT.md:44` (`wall_s=108.645` vs `66.297`, `76.381432 s` spike, `3,329.31>3,276.84`); `results.json:1446`; column headers "Whole-Run … [÷25]" `REPORT.md:28,48`; wrap mechanism `modal_round3_h200.py:155-175`. |
| **P1-5** Unmeasured `signals`/`PINNED_CPU_LIMIT`, cpu=16 vs 32 | **CLOSED** | `REPORT.md:23`; `results.json:1456` (`signals_measured:false`), `:1453` (`pinned_cpu_limit_measured:false`), `:1458`, `:1414-1415` (`cpu_count/sched_affinity=32` preserved); `INDEX.md:11`; `verify.py:118-122,150-158`. |
| **P1-6** Arm C re-scope, B1 miss, dead print | **CLOSED** | `REPORT.md:99,120` (`1.2252x < 1.50x`, `0.994x`, `5.6567x`, "did **not** invoke … `datasets.map(num_proc=16)`"); `results.json:1431`; `INDEX.md:11`; `README.md:41`; dead `live_halo_preparation_16t` print absent repo-wide (grep: 0 hits), launcher now prints `direct_p1_all16` `modal_round3_cpu16.py:105-106`. |
| **P1-7** Deferred prereg arms catalog | **CLOSED** | `REPORT.md:24` (A1/A3/A4, 32k/b=max/`--repeats 3`, 0.99x gate, live pool); `results.json:1434-1440` (5 entries); `verify.py:138-146`. |
| **P2-1** Float64 rounding provenance / −79.695 alignment | **CLOSED** | `REPORT.md:127`; `results.json:1454`; `INDEX.md:5,11`; `README.md:41` (all `-32.074 to -79.695 GiB`). |
| **P2-2** Sparse NVML + synthetic 8192 tokens | **CLOSED** | `REPORT.md:84`; `results.json:1444` (`sample_count=1`, `2/3/7`, `total_tokens=8192`). |
| **P2-3** Cumulative `c_24g` stats vs per-run dequants | **CLOSED** | `REPORT.md:84`; `results.json:1444`, `:1465-1487` (`tier1_hits=408/t0=48/misses=120`, `576=2×288`, `actual_dequants=48`, `-83.33%`). |
| **P2-4** `_integrate_joules` boundary convention | **CLOSED** | `REPORT.md:44`; `results.json:1446` (`[first_ts, last_ts]`); `nvml_harness.py:119-127`. |
| **P2-5** No glu/fused_head firing counters | **CLOSED** | `REPORT.md:45`; `results.json:1442`; `modal_round3_h200.py:71-88` (`_parse_hook_telemetry` has P2a/P2b/K1152 only). |
| **P2-6** 28.2 min vs ≤25/<30, 2160/1860 caps | **CLOSED** | `REPORT.md:17`; `results.json:1457`; `modal_round3_h200.py:22` (`2160`), `:281` (`1860`). |
| **P2-7** cpu16-r2 1,226 s provenance vs 240 s | **CLOSED** | `REPORT.md:18`; `results.json:1457`; `modal_round3_cpu16.py:19` (`R3_CPU16_TIMEOUT_S=240`). |
| **P2-8** `add_special_tokens=False` vs 32-doc probe; `digest_rows` parity | **CLOSED** | `REPORT.md:121`; `results.json:1431`; `modal_round3_cpu16_suite.py:99` (32-doc `add_special_tokens=True` probe), `:120` (`reference_three_pass_tokenize_pack`), `:83` (`digest_rows` from reference prep). |

**PREREGISTRATION.md untouched:** 83 lines exactly (manifest match); all arms/gates/caps it defines are referenced accurately by REPORT/honest_scope; no internal evidence of modification. (Byte-level `git diff` not possible under the read-only/no-shell constraint; verified by line-count + content coherence.)

---

## 2. Verifier & Math Integrity Check

**`verify.py` (999 lines) — sound.**
- **JSON hardening** (`:32-104`): duplicate keys, non-finite, underflow (`val==0` with nonzero digit in raw), `NaN/Inf` constants, top-level type, and **bytes-path** CRLF all fail-closed. `require()` (not bare `assert`) survives `-O`; no RNG, no host paths, `allow_nan=False` on every dump (`:984,871`).
- **Re-derivation, not copies:** E2E `tok_s = steady_tokens/sum(raw[5:])`, `std` via `statistics.stdev` (sample `n-1`), speedups from raw ratios, VRAM deltas + `fits` boolean-identity, step-1/mean`2..25` losses + diffs, full NVML physics (`/25`, `/3600`, `/tot_tok`, `tok/J`, `/wall_s`, %Δ) `:200-310`; P2a 6-dp loss identity `:325-333`; K1152/24L/P3/CPU16 re-derived `:353-576`; `derived_summary` via type-strict `_strict_eq` `:790-833`; 10 hard gates `:835-840`.
- **Independent hand-recompute from raw arrays (all match within tolerance):** 8192 full `163840/47.577151=3443.67`, bf16 `163840/60.121759=2725.14`, bf16 sample-std `84.71`; 2-pt `√(2.4836·3.761)=3.0563`; 3-pt raw `1.1653` / clamped `1.1664`; CPU16 geomeans `1.2252/1.2251/1.3007/1.1542/5.6567`; ledger `2.6463/0.5465/3.1928`; rates `H200=4.54`, `CPU16=0.0000131·3600·16+0.00000222·3600·32=1.0103`. Every REPORT table cell (all 6 tables, incl. §1) reconciles to `results.json`; cost/wall figures reconcile to launcher rates. **Zero numeric regressions.**
- **`_verify_report_tables` (`:578-745`):** 6 tables required, 35 data rows cell-checked, duplicate/missing-row guards (`REPORT_TC16_KEYS`), disclosure needles. Escaped-pipe header in §3.2 mis-splits only the header row (data rows clean) — no effect.
- **`run_r5_self_tests`:** 62 controls, every guard code covered, several adversarial consistent-corruption tests genuinely non-vacuous.

**Residual holes** (do not affect any current claim/gate; detailed as P2 below): REPORT read-path CRLF normalization; unverified §1 table + several table columns; unmutated compound-guard sub-conditions; R5 detail-code provenance.

---

## 3. New Findings

### P0 — None.

### P1 — None.

### P2 (4 minor, non-blocking)

**P2-A — R5 `boundary_tile_corrupt` recorded codes inconsistent with the fault mechanism.**
- Evidence: `results.json:1612-1618` records `codes:["ROW0_SCALE_PARITY_FAIL","BOUNDARY_TILE_PARITY_FAIL"]`. The fault `modal_round3_h200_suite.py:201-204` corrupts `w[0, 1, -16:]` (expert-0, output-**row-1**, last-16 K). `quant_row0_audit.py:109` row-0 check compares `w_cand[:, 0, :]` (output-**row-0**) — untouched by this fault; `_proj` row-0 parity also uses row-0 only. Reproducible codes = `["BOUNDARY_TILE_PARITY_FAIL"]` (contrast `row0_scale_corrupt` `_f_r0_scale` `w[1,0,:]`, which legitimately yields both).
- Trigger/bypass: `verify.py:378` only asserts `len(codes)>0`, so the surplus code passes. `caught=true` and the expected `BOUNDARY_TILE_PARITY_FAIL` are present → **6/6 gate and all headline claims remain valid**; this is a stale/copied detail record, not a measurement error.
- Fix: regenerate R5 details from the current suite (or correct the list to `["BOUNDARY_TILE_PARITY_FAIL"]`); strengthen `R5_GPU_FAULTS` to assert per-fault expected-code membership.

**P2-B — REPORT.md on-disk CRLF bypasses the `REPORT_CRLF` guard.**
- Evidence: `verify.py:843,850` read REPORT via `Path.read_text(...)` (universal-newline mode translates `\r\n`→`\n` before the guard at `:579`). `results.json` correctly uses `read_bytes()` (`:843`).
- Trigger/bypass: a CRLF `REPORT.md` on disk is normalized to `\n`, so `verify()` passes; the self-test `:962` injects `\r` into the already-normalized string, so `--test` also passes — the control gives false confidence about the production read path. Impact limited to line-ending hygiene (current file is LF-clean).
- Fix: read REPORT via `REPORT_PATH.read_bytes().decode("utf-8")` (mirror results.json) so CR reaches the guard.

**P2-C — `_verify_report_tables` leaves §1 table and several columns unverified.**
- Evidence: `verify.py:578-745` checks `tables[1..5]` (35 rows) but never inspects `tables[0]` (§1 environment/cost, 9 rows); skipped columns: §2.1 Hooks (`row[9]`), §2.2 Fits (`row[7]`), §3.1 Evicts/T0 (`row[5]`), §3.2 NVML %Δ/tok-J (`nv_nums[2:]`) + `c1` drift (`leak_nums[1]`), §4 "EXACT/EXACT" + 16T digest, and loss vs-NVFP4 parentheticals. Budget cap fields (`gpu_budget_cap_usd` etc.) and §1 `wall_s` provenance are not programmatically tied (caps hardcoded `3.0/3.5` at `:826-827`).
- Trigger/bypass: all these cells currently match `results.json` (hand-verified), but a future edit (e.g., §1 `$4.54/hr`, a Fits flag, a hooks counter) would slip past `verify_bundle`.
- Fix: add cell parity for `tables[0]` and the skipped columns; cross-check cap fields and §1 wall/cost figures against the ledger.

**P2-D — Compound-guard sub-conditions lack dedicated mutation coverage.**
- Evidence: every `require` code has ≥1 control, but unmutated sub-conditions include `fits_80gib/94gib` (`verify.py:244-245`), `data_verification` (`:320`), halo loss thresholds `d1_bf<=1.0/dm_bf<=0.5` (`:317-318`), `tier1_evictions==0` (`:423`), per-detail R5 `caught/codes` (`:378`), `threads==16`/HEX64 (`:505-506`), `backend/energy>0/wall>0` (`:265-271`), `stock_eager_warnings>=1` (`:387`), `validated_tokens>0` (`:566`), 9 of 10 `honest_scope` disclosure keys (`:124-137`), `sched_affinity`/`pinned_cpu_limit_measured` (`:150-158,118`), `cpu16_runs` non-empty (`:339`), P3 token identities/`sibling_c1>1.0` (`:441-447`). Also `_strict_eq:59-66` falls back to `==` for lists (bool/int conflation inside lists; not exploitable — summaries are scalar-only).
- Trigger/bypass: deleting any single sub-condition still passes `verify_bundle` (real data satisfies it) and `--test` (no control targets it). Guard-statement deletion is caught for all codes; this is second-order mutation hardening.
- Fix: add one targeted mutation per untested sub-condition; make `_strict_eq` recurse into lists/tuples with type-strict element comparison.

**Overall:** remediation commit `76fdabce26e2` genuinely closes all 7 P1 + 8 P2 R1 findings with zero numeric regressions; the 4 new P2s are provenance/hardening residuals that do not affect any reported result or kill gate.
