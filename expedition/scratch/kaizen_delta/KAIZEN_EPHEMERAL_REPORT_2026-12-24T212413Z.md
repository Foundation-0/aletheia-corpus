# Kaizen Ephemeral Delta Report (`kaizen-delta-10`)
- Window: `2026-12-24T20:07:52Z` -> `2026-12-24T21:24:13Z` (`new_files=70`, `new_files_truncated=false`, `board_msgs=15` `#8264..#8278`, `inbox_new=4`, `new_commits=1`, `prs_updated=2`, `watermark` untouched, `$0.00` spend).
- Earlier `20:07:52Z` manifest was already covered by `kaizen-delta-9` (`#8267`); this report covers only the refreshed delta.

## Ranked Findings

### 1. `[HIGH]` Unlogged Modal Spend (`~$1.954` + Live `v6`) & `v6` `WT2=1.1227x > 1.10x`
- Evidence: `scratch/sprint_dec24/SOP27_WHY_PEEL_V4_V5_STAGE1.md:10-17` logs `smoke + v1..v5 = 1349.9s / ~$1.954` (`v5` `ap-YqpooeVWyfcRlODrs6NjeD` hit `1200s` timeout, `~$1.7373`). `cartography/COMPUTE_CREDITS.md` (sec 58, untouched since `19:34Z`) still shows Modal `$35.00` / `$0.00` spent.
- Live `v6` (`ap-mJxPryuUL88pg9sv12Tlef`, PID `3505945`, `modal_stage1_full_qwen3_4b_v6.log`, matching `#8275` hashes `ea8f0241`, `5c62d96f`, `2ae77a19`, `1983c88a`, `b1a82be4` — zero drift!) ran `ppl:done` at `18.2s`: `wt2=1.1227x` (**still `+2.27pp` above `1.10x` gate**), `c4=1.0929x` (PASS), `train-astra 12.297->0.613`, `train-drafters dq=2.048 df=2.164`. Log stayed at `golds:start` (`elapsed=43.3s`, `$0.0627`) from `21:23:57Z` to `21:25:14Z` (buffering or slower than `~36s` est; hard-capped `timeout=360s / $0.40`).
- Action: Wait for `v6` completion; append `smoke + v1..v6` app IDs, wall times, and spend to `cartography/COMPUTE_CREDITS.md`.

### 2. `[HIGH]` Corpus Public-Flip Audit Blind Spot (`binary_skipped=20`, `86.8m`, Always `exit 0`)
- Evidence: `scratch/sprint_dec24/corpus_history_audit_v3_over5m.log:1-2` finished in `5206.2s` (`large_blobs=2688 total_mb=68104.3 binary_skipped=20 secret_hits=0`). `scratch/sprint_dec24/fast_corpus_over5m_audit.py:92-97` skips any blob with `\x00` in its first `8192 B` without logging skipped OIDs/paths/types, and line `119` returns `0` unconditionally even when `len(hits) > 0`. Note `corpus-public-shipper` (`#8276`) is actively preparing the public flip citing "0 secrets".
- Action: Before flipping `Foundation-0/aletheia-corpus` public, dump the 20 `binary_skipped` OIDs/paths/sizes and verify none are UTF-16 logs, archives, or pickles holding credentials. Change line `119` to `return 1 if hits else 0` and parallelize `cat-file` or stream via `rg -a`.

### 3. `[MED]` Process: Stale Manifest Spawn Waste (`#8277 -> #8278 -> #8279`)
- Evidence: `kaizen-delta-10` was spawned at `21:22:26Z` against a `20:07:52Z` manifest (`board_head_seq=8263`, already audited by `kaizen-delta-9`), burning 1 blocked cycle before coordinator ran the `10.6s` sync (`#8279`).
- Action: Gate any `kaizen-delta-*` spawn on running `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py --skip-corpus` first (or checking `manifest.board_head_seq >= live_head - 1`).

### 4. `[MED]` Unlogged Delta Work & Open In-Flight Threads
- Evidence: `cartography/EXPERIMENTATION_QUEUE.md` (`24/25` WIP, last touch `20:03Z`) and `verification/AUDIT_LOG.md` (`20:03Z`) have **0 rows** for `LPI-334`, `LPI-335`, `LPI-335b`, `LPI-335c`, `KG-335D` (`e454d182f128`), `KG-335E` (`3cb57ce0095d`), `KG-335F` (`KG335F_RESULTS.json`), `math0#325`, or `weft#529`.
- GitHub status: `math0#325` (`ecde4ad047c6`, `OPEN`, `MERGEABLE`, CodeQL 3/3 `SUCCESS`, 15 Lean decls = 13 main + 2 helpers); `weft#529` (`acc187ffc4b5`, `OPEN`, `MERGEABLE`, Paired-RoPE Hermitian XOR recall). Unpushed scratch/local repos unchanged from `kaizen-delta-9` (`wave2/exact`, `aletheia-s168-velocity-engine`, `wc-showcase`, 23 scratch checkouts).
- In-flight / no `[done]` yet: `daughter-site-excavator` (`#8273`, `KG335F_RESULTS.json` just landed `21:24:10Z`, report `.md` not written yet) and `corpus-public-shipper` (`#8276`).
- Checksums verified: `lpi335b_probe/SHA256SUMS` (`2/2 OK`), `eim1_astra_probe/SHA256SUMS` (`3/3 OK`), `phase1_modal_crystalspec/` (`5/5` match `#8275`).
- Action: Queue/audit-log `LPI-334/335/335b/335c` + `math0#325` + `weft#529` (note `24/25` WIP cap — archive closed items before adding new rows).

### 5. `[MED]` Cross-Thread Convergences (Bare-Form Verified) & 1 Homonym Kill
1. **Exact occupancy crossover (`math0#325` <-> `LPI-335b`):** `Eim1CodingBounds.lean:12,17` (`two_level_crossover_m`) gives the exact active-row-fraction `a` crossover `q > (a + 1/C)/8` that Astra corrected (`LPI335_EIM1_ADVERSARIAL_ASTRA.md:31-35`). `LPI335B_MULTISCALE_BINARY_RASTER.md:36` hardcoded `a=1.0` (`12.5064%`). Check: apply `two_level_crossover_m` to quiet/per-layer `WBR-8` (`thr_p05`) traces where `a < 1`.
2. **Online `1`-byte `WBR-8` recency <-> `LPI-333b` `Q2_bulk` harvest:** Both score `Qwen2.5-1.5B` `down_proj` columns via `|h_j|*||W_down[:,j]||` (`LPI335B:32`, `LPI333_WEIGHT_TRAIN_NEON.md:77-98`). `WBR-8` recency beats `static_mag` `+15.87 pp` (`25.83%` vs `9.96%`, `61.7%` Oracle energy) across `Code-1->Prose->Math->Code-2`. Check (`$0` CPU): replace static `S_W4(Code)` with causal `1`-byte `WBR-8` recency inside `KG-333b`'s `Q2_bulk + 10% FP16` evaluator to test calibration-free task switching.
3. **`HalfShift-K` rare-token rescue (`LPI-335` Astra <-> `LPI-335c` `KG-335F`):** `KG335F_RESULTS.json` `synergy_2x2_halfshift_x_pointer` shows on `semantic_rare_zipf` that shift-only *hurts* (`-0.806` tau), ptr-only adds `+0.221`, and combined hits `+0.359` (`interaction_synergy_tau = +0.944`), whereas on `induction_unique` shift-only saturates (`+3.968`, synergy `-0.039`). Check: mandate shift-only vs ptr-only vs shift+ptr on rare-token vocab in `CrystalSpec` Stage-2 (`LPI335_ASTRA:269`).
4. **Token-0 sink split (`SOP27` <-> `LPI-333b` <-> `LPI-335b`):** `SOP27:107-108` finds 8 token-0 sinks = `99.992%` of `down_proj` block covariance (`H_diag` keeps sinks -> `Qwen3-4B` `v6` `WT2=1.1227x`), while `LPI-333b` (`NEON:84-86`) and `LPI-335b` (`LPI335B:32`) explicitly exclude `t=0`. Check (`$0` CPU): compare `t=0`-weighted vs `t>=1` `H_diag` + dedicated sink-row scale on `Qwen3-4B` if `v6` fails the `1.10x` `WT2` gate.
5. **KILL (Metaphor/Homonym):** `LPI-335b` Level 4(ii) `XOR` piano roll (`POPCNT(S_t ^ S_{t-8})`, symmetric set difference) vs `weft#529` Paired-RoPE Hermitian Lift (`F_2` XOR associative key-value lookup). Different operators; do not merge.

## Coverage Note
- `new_files_truncated=false` (70/70 listed). Not audited in depth: `daughter_forensics/` raw HTML/JS captures (unverified until `daughter-site-excavator` posts), `eim1_portal_raw.md` (covered by `#8268`/Astra), and historical `unpushed_checkouts` (unchanged from `kaizen-delta-9`).
