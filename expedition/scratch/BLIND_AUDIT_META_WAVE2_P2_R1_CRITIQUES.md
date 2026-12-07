# Blinded External Panel Critiques — Meta Wave-2 Phase-2 Pre-Spend Audit (`R1`)

- **Audit ID:** `AUDIT-META-WAVE2-P2-R1`
- **Date (UTC):** `2026-12-05T21:42Z`
- **Directive:** `council-meta-p2` (`#6887`, `SOP-11` / `H4` Strict Zero-Claude Tier-P1 Pareto Panel, `$0.00` live spend, `0` `chabi/meta.txt` reads)
- **Blinded Prompt:** `PROMPT_BLIND.md` (`9037 B`, `sha256:b2c480033743dcd3f9b9e15230e182fb33327ad2fe4a635c8dbb60fcc31da785`, zero reviewer model/vendor/tier/CLI mentions)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/meta_p2_audit/r1/snap/` (`chmod -R a-w`, `run_meta_wave2.py @ 2910390a`, `test_meta_wave2.py @ 559968dc`, `staged_phase2/SHA256SUMS` `17/17 OK`, `staged/SHA256SUMS` `14/14 OK`, `staged/state.json @ df27436d`, `META_WAVE2_PHASE2_PREP_RECEIPT.md @ 6d90c9d0`)

---

## 1. Panel A (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `212.8s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --prompt .../PROMPT_BLIND.md --log .../hermes.log --cwd .../snap --timeout 420`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Log SHA-256:** `281c7a43d8fd7db69ff8e263f6bc4bb13661806b4bd0a91b2253f02aa661e27e` (`95 L`, `13223 B`)
- **Raw Verdict:** `FIX_REQUIRED` (`P0: 0 | P1: 3 | P2: 6`)

`````markdown
## 1. Verdict & Counts

```
VERDICT: FIX_REQUIRED
COUNTS: P0=0 | P1=3 | P2=6
```

No money-safety break found: every reachable CLI path that starts from the documented Phase-2 command is capped at `$58.00` before any HTTP call, and the documented worst case recomputes exactly from the manifest. Three P1s are (a) a supported flag path that silently drops the Phase-1 *output* dedup invariant, (b) a billing-accounting hole on retry-exhausted 5xx, and (c) a false "verified parameter envelope" claim in the receipt that the Phase-1 telemetry does not support. All three are cheap to fix; none requires re-pricing.

**Exact-Fraction recompute (independently, from `pretty_dryrun_manifest.json` token totals):**

```
wonder   80 rows : 100,628·4.00/1e6 +   491,520·20.00/1e6 = 0.402512 + 9.830400 = 10.232912
spark   720 rows : 909,213·1.25/1e6 + 4,423,680· 4.25/1e6 = 1.136516 +18.800640 = 19.937157
ember 8,000 rows :10,108,928·0.10/1e6 +49,152,000· 0.50/1e6 = 1.010893 +24.576000 = 25.586893
TOTAL                                                     = 55.75696105 = 1115139221/20000000
```
- `55.75696105 <= 56.00` (margin `0.24303895`), `<= 58.00` (headroom `2.24303895`), `<= 62.8526809` credits (`7.09571985` cushion).
- `11,118,769 = 100,628 + 909,213 + 10,108,928` ✓; `54,067,200 = 6144 × 8,800` ✓; rows `80 + 720 + 8,000 = 8,800` across 16 shards ✓.
- Phase-1 ledger re-derived exactly from `staged/state.json` (10 chat shards): Track A `6.9886610`, Track B `23.5286581`, total `30.5173191` → **bit-identical** to `PHASE1_ACTUAL_SPENT_USD = 305173191/10000000` (`run_meta_wave2.py:92`). Credits `93.37 − 30.5173191 = 62.8526809` ✓.
- Canary: wonder `0.639364`, spark `0.1383875`, ember `0.0159872`, total `0.7937387` — matches `7937387/10000000` and the `$1.00` cap; ember-only subset `0.0159872 <= 0.10` auto-cap ✓.
- Tier branch is per-request (`:1888`, `:1907`), not per-shard, so ember's 200K `in_gt` bucket never triggers (max per-request prompt 1,294 tokens). Correct reading, and it is the only reading consistent with the Phase-1 actuals.
- Every one of the 17 `staged_phase2/SHA256SUMS` digests matches the corresponding `jsonl_sha256` in the manifest, by inspection.

## 2. Scope Check Table

```
Area                                        Result    Evidence
Budget & Pricing                            PASS      :106-137, :1888-1895, :3313-3348, :3088-3134;
                                                      manifest:295-297,319-325; receipt:14,97-100
Real-Time Abort & Resume                    CONCERN   :8631-8669, :8876, :8915-8935, :8549-8567,
                                                      :8580-8602, :1654-1673, :1739-1745, :8777-8795
Canary Quality Gate & Params                CONCERN   :5950-6015, :9063-9120, :9217-9262, :9347-9408,
                                                      :9543-9563; receipt:44,67,71 vs state.json:280
Phase-1 Prompt & Output Dedup               FAIL      :9170-9180 (chat) vs :6959-6973 (batch, absent);
                                                      :2833,2841,3262-3271 (literal-hash tautology)
Lean 4.36.0 Prompt & Verifier Quality       CONCERN   :2655-2669, :2843-2844, :3991-4084, :4302-4336,
                                                      :4420-4441, :4495-4574, :4619-4705
Atomicity / Strict JSON / Hygiene / P1 Iso  PASS      :343-379, :395-430, :528-587, :590-640, :669-714,
                                                      :9999-10005, :8437-8501, :7623-7732
Tests t32-t35 & Receipt Parity              CONCERN   test:6603-6880, 6882-7104, 7107-7372, 7375-7658,
                                                      harness 78-103; receipts numbers all reconcile
```

## 3. Findings

### P1-1 — `--phase2 --mode batch` (the CLI default) skips Phase-1 verified-**output** dedup
`run_meta_wave2.py:6959-6973` seeds `per_shard_hashes` from sibling Phase-2 shards only. The Phase-1 branch exists in the chat path (`:9170-9180`) and nowhere in `execute_live_batches`. `--mode` defaults to `batch` (`:9850-9854`), and the branch `elif poll_batches:` (`:7103`, reached with `--poll`) writes `verified_outputs/<shard>_verified.jsonl` (`:7039-7047`).
Trigger: `--phase2 --live --confirm-live-spend --poll` (i.e. receipt §6.3 with `--mode chat` omitted). Prompt-hash dedup cannot help: the Phase-2 prompt text differs from every Phase-1 prompt even when the model returns a byte-identical proof. Result: a Phase-2 record duplicating one of Phase-1's 4,709 verified records is accepted into `staged_phase2/verified_outputs`, contradicting receipt §2.3 ("verified outputs cannot duplicate Phase-1 either") — after a $55.76 irreversible spend.
Fix: after `:6967` insert the same block as `:9170-9180` (`eff_p1 = DEFAULT_OUTPUT_DIR if phase1_dir is None else phase1_dir`, `_load_existing_verified_dedup_state(output_dir=eff_p1, track=spec.track, exclude_bkey="", state_batches=None)`, union into `per_shard_hashes/_rids`), then add a `t36` negative control that reuses the t35 duplicate fixture through `execute_live_batches(poll_batches=True)` and asserts `duplicate_count == 1`.

### P1-2 — Retry-exhausted 5xx is released, not tombstoned → under-reported spend and re-dispatch
`:1654-1673` and `:1739-1745` raise `Wave2Error("ERR_CHAT_RETRY_EXHAUSTED")` for 429/500/502/503/504 when `attempt == retries_cap`. That is *not* `ChatAmbiguousBillingError`, so `:8777-8795` releases the reserve and records no ledger row and no tombstone (contrast `:8766-8776`). The row is then still "pending" on resume (`:8580-8602`), so the next `--live` run re-POSTs it.
Trigger: a gateway 504 (or 500) returned after the upstream generated and billed the completion, on the last retry attempt. Real spend rises by that row's cost; `actual_spent_total` does not, so the `$58` guard runs on an under-count, and the retry becomes a genuine double-bill. Bounded at one row per in-flight slot (≤ ~$0.128) per occurrence, but it breaks the "never re-bills a dispatched row" invariant the receipt claims.
Fix: split the two statuses in both raise sites — `if status_code in (500, 502, 503, 504): raise ChatAmbiguousBillingError("ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS", ...)` (routes through `:8671-8740` worst-case tombstone + halt); keep 429 as `Wave2Error` since a 429 is never billed. Negative control: mock returns 504 for all attempts → assert one tombstone with `worst_case_usd_q`, `budget_halted`, and that an immediate re-run reports `rows_skipped_ambiguous == 1` with `http_calls == 0`.

### P1-3 — Receipt asserts low@6144 compatibility for all three families; telemetry supports only ember
Receipt `:44` — "switching **ALL** wonder, spark, and ember … to `reasoning_effort="low"` @ `max_completion_tokens=6144` (verified against Meta's Phase-1 API envelope)". Against the specs and `staged/state.json`:
- `muse-wonder-1.0`: `medium`/6144 in both Phase-1 shards (`:1941`, `:2035`). **`low` never sent.**
- `muse-spark-1.3`: `low`/4096 only (`:1954`); `6144` only at `medium` (`:2049`). **`low`@6144 never sent.**
- `muse-ember-1.0`: `low`/6144, 900 rows, 95.2% static-valid (`state.json:307-423`). **Verified.**
Mechanism: `main()` has no canary prerequisite before full dispatch (`:10164-10187`), so a council that approves on the strength of line 44 and runs §6.3 directly gets a fail-closed 400 on the first wonder/spark row (`:1746-1753`), `halt_event` aborts (`:8762`), and the run (plus up to 8 in-flight rows) is wasted. Money exposure ≈ $0.03–0.10 (400s are unbilled, 0 retries), but the *claim* is what a pre-spend sign-off rests on.
Fix: rewrite receipt `:44` to "ember verified at low@6144; spark verified at low@4096 and medium@6144; wonder only at medium@6144 — §6.2's 3-family canary is the required first proof for wonder/spark", and optionally make full dispatch fail closed unless `state.chat.canary_quality_gate.passed` for all three model families is present.

### P2-1 — Phase-2 template dropped the anti-trivial instruction that Phase-1 had
`:2843-2844` asks only for "self-contained, non-vacuous" theorems; the Phase-1 template explicitly said "non-trivial … (distinct from trivial `a + 0 = a`)" (`:2745`). The static gate rejects only True/False-shaped goals (`:4333-4335`, `:3991-4084`), so `theorem t (a : Nat) : a + 0 = a := by simp` passes everything. With 200 rows per ember sub-domain from one 6-line template, "verified records" inflates while distinct-theorem value deflates — exactly the class of proof used in the t34/t35 fixtures (`test:7227`, `:7455`).
Fix: add to `:2843` "State something non-trivial (NOT `a + 0 = a` or `a + b = b + a`); include at least one non-trivial hypothesis or structural claim, and prefer ≥ 2 lemmas."

### P2-2 — The "0 Phase-1/Phase-2 duplicates" audit is structurally unfalsifiable
Every Phase-2 prompt carries a unique `record_id` (`:2833`) and `seed #NNNNN` (`:2841`); `:3262-3271` strips only the `record_id` line before hashing. Raw/normalized/user-body hashes therefore cannot collide with any Phase-1 prompt regardless of semantic duplication, so `phase1_phase2_overlap_count: 0` over 5,604 × 8,800 proves nothing about content reuse. The load-bearing control is the output-side dedup — which is missing in batch mode (P1-1).
Fix: hash a modality-stripped skeleton (drop the `record_id` line, the `seed #`, `variant #`, `(k=…, m=…)` fragment) as a fifth key, and rename the receipt/manifest field to `phase1_phase2_literal_prompt_overlap_count`.

### P2-3 — `--output-dir` nested under `--phase1-dir` is not blocked
`:9999-10005` only rejects equal resolved paths. `--phase2 --output-dir staged/p2` passes and writes `state.json`, `inputs/`, `results_chat/` inside the tree receipt `:6-8` certifies as byte-untouched. No hash is overwritten, but a later Phase-1 integrity/audit scan now sees foreign artifacts.
Fix: `require(not effective_output_dir.expanduser().resolve().is_relative_to(effective_phase1_dir.expanduser().resolve()), "ERR_PHASE2_OUTPUT_DIR_COLLISION", ...)`.

### P2-4 — Budget invariant is "≤ cap + one row", not "≤ cap"
`:8645-8656` reserves `row.worst_case_usd`; `:8876` then adds unbounded `eff_cost`; the halt only fires afterwards (`:8915-8935`). If actual prompt tokens exceed the estimate, `actual_spent_total` can pass `max_budget_usd` by `eff_cost − worst_case` before dispatch stops. Breaching `$58` requires actual prompt tokens ≈ `1.88×` the estimate (headroom `2.2430` ÷ `2.538` per unit multiplier across 11.12M estimated prompt tokens) — unreachable given the `2.5 B/token + 192` estimator (`:1813`) versus ~3.4 B/token real text, but the invariant should be stated as it is.
Fix: in `:8874-8878`, if `eff_cost > res_delta`, set `halt_event`/`budget_halted` at that row (or state the "one-row overshoot window" explicitly in the receipt).

### P2-5 — Full 8,800-row run has no aggregate acceptance floor
`:9347-9354` evaluates `evaluate_canary_quality_gate` only when `max_rows is not None or canary_rows_per_model is not None`; the full path fails only on `len(accepted) == 0` (`:9409-9425`). A shard returning 8,000 rows at 1% acceptance (80 records) is still labelled `verified_lean_kernel` and exits 0. The receipt's projected ~4,955 records could degrade to ~100 with a clean exit.
Fix: apply the same gate unconditionally for `is_phase2` (or require `accepted_unique_count * 4 >= total_output_lines`) and fold it into `overall_pass` at `:9475`.

### P2-6 — "Zero-axiom" prompt vs a non-empty axiom allowlist
`:2657` promises "zero-axiom … verification"; `ALLOWED_LEAN_AXIOMS = {propext, Classical.choice, Quot.sound}` (`:161-163`) and `:4513-4515` accepts them. Models are told to avoid axioms the gate permits, which suppresses exactly the Prop-level proofs that need `propext`, and the receipt's "`[]`" column mixes two definitions.
Fix: change `:2657` to "no user-declared axioms; only `propext`, `Classical.choice`, `Quot.sound` are permitted", or tighten `ALLOWED_LEAN_AXIOMS` to `frozenset()` and accept the yield loss.

## 4. What I could not verify (stated as limits, not findings)
- File digests/modes in the receipt (`df27436d…`, `2910390a…`, `0600`, `14/14 OK`) were not recomputed — no hashing tool was used in this read-only pass; only content-level and cross-file consistency was checked.
- The `35/35 PASS`, `0 B stderr`, and `84948877…` stdout hash are self-reported; `check()` does raise (`test:78-80`), so a failure would have produced a nonzero exit and stderr, which is consistent with the claim but not proof of it.
- `staged_phase2_slices/slice_*.json` could not be sampled: the directory cannot be enumerated with the permitted read-only tool, and no manifest lists the slice filenames. Prompt content was instead derived exactly from the deterministic generator (`:2785-2863`) plus the manifest's per-shard prompt-token totals, which pin the rendered text.
- Vendor `$/1M` rates cannot be confirmed from the snapshot; what is confirmed is that `MODEL_PRICING_USD_PER_1M` reproduces every Phase-1 shard's recorded USD to the last digit and that the `1.0x` standard / `0%` batch-discount assumption is the conservative direction.

session_id: local-8367c46337538ac1851ecdf29ebad98bb53e98b4582cc1cdb467e2a0ac5af210
`````

---

## 2. Panel B (`vibe` — `mistral-large-4-0`, `85.9s`, `rc=0`, `29` RO `file_system.read_file` effects)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt .../PROMPT_BLIND.md --log .../vibe.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Raw JSON Log SHA-256:** `7abe793c8088866c511bda71c8b10fbb8b1b885712bde86706b108a3ba2b3fd6` (`411974 B`)
- **Extracted Critique SHA-256:** `e40ab503139b61f6c8a6ba275af57b094b736a7e27de0f225aebd1a442ffba23` (`38 L`, `4278 B`)
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 2`)

`````markdown
All audit areas checked. Here is the final report.

---

# Adversarial Pre-Spend Audit — Meta Wave-2 Phase-2 (`--phase2` / `--phase2-canary`)

**VERDICT: CLEAR_FOR_LIVE_SPEND**
**COUNTS: P0=0 | P1=0 | P2=2**

(Static review only; no commands were executed. All arithmetic below was independently recomputed from the constants and tables in the snapshot.)

## Scope Check Table

| Audit Area | Citations | Result |
|---|---|---|
| Budget & Pricing | `run_meta_wave2.py:99-108` (pricing), `:1821-1872` (`estimate_request_worst_case_usd`, exact `Fraction`), `:3044-3110` (`validate_phase2_budget_caps`), `:3176-3395` (`build_and_price_plan`), `:9990-10020` (CLI defaults) | PASS |
| Real-Time Abort & Resume | `:8632-8675` (`_try_reserve_row`), `:8677-8725` (`_record_ambiguous_tombstone_locked`), `:8870-8935` (post-200 persist + post-reconcile cap), `:8937-8990` (sliding-window dispatch), `:6048-6230` (committed/ambiguous accounting) | PASS |
| Canary Quality Gate & Params | `:5940-6010` (`evaluate_canary_quality_gate`), `:8993-9010` (early-continue gate), `:9211-9225` (partial-canary gate), `:9346-9360` (full-shard/`--max-rows` gate), `:3112-3140` (`select_phase2_canary_default_budget`), `:7493-7520` (`ERR_PHASE2_ROW_PARAM_MISMATCH`) | PASS |
| Phase-1 Prompt & Output Dedup | `:2906-3030` (`load_phase1_prompt_hash_index`, `assert_zero_phase1_phase2_prompt_overlap`), `:8430-8442` (live-chat prompt dedup), `:9155-9170` (Phase-1 verified-output dedup in both partial-canary and full-shard paths), `:6650-6660` (batch-mode plan dedup) | PASS |
| Lean 4.36.0 Prompt & Verifier Quality | `:2646-2660` (`TRACK_B_PHASE2_LEAN_SYSTEM_PROMPT`), `:2128-2467` (pillars/angles/specs), `:2750-2870` (`_generate_track_b_phase2_requests`), `:3396+` (lexer/auditor), slices in `staged_phase2_slices/` | PASS |
| Atomicity / Strict JSON / Hygiene / Phase-1 Isolation | `:268-791` (strict JSON, symlink-safe atomic I/O, redaction), `0600` writes at `:8722-8731`, `:9401-9404`; `:9990-9996` (`ERR_PHASE2_OUTPUT_DIR_COLLISION`), `:9578-9585` (`ERR_PHASE2_TRACK_A_FORBIDDEN`) | PASS |
| Tests t32–t35 & Receipt Parity | `test_meta_wave2.py:6603-7731`, receipt vs `staged/state.json`, `staged_phase2_slices/pretty_chat_dryrun_manifest_canary_rpm_5.json` | PASS |

## Key independent recomputations

- Worst-case Phase-2 total from receipt token totals: wonder `(100628×4 + 491520×20)/1e6 = $10.232912`; spark `(909213×1.25 + 4423680×4.25)/1e6 = $19.93715625`; ember `(10108928×0.10 + 49152000×0.50)/1e6 = $25.5868928`; sum = **$55.75696105 = 1115139221/20000000**, matching receipt exactly and satisfying `$55.756961 ≤ $56.00 ≤ $58.00 ≤ $62.852681` (= 9337/100 − 305173191/10000000).
- Canary 3-family: 5×$0.639364/5 (wonder) + $0.138388 (spark×5) + $0.015987 (ember×5) = **$0.793739 ≤ $1.00**, matching the canary manifest; ember-only 5 rows = $0.015987 ≤ $0.10 auto-cap; wonder row wc ≈ $0.1279 > $0.10 confirms the $1.00 fallback.
- No CLI combination bypasses ceilings: `validate_phase2_budget_caps` runs in `main` (`:10013-10019`) AND again inside `execute_live_chat` (`:8395-8401`) and `build_and_price_plan`; `--only-shard`/`--max-rows` only shrink scope; `--track track_a` and output-dir collision fail closed.
- Real-time accounting: reserve-before-dispatch (`actual + reserved + delta ≤ cap`), tombstones charged at worst-case and deduped by row key, retry-ambiguous charges only the positive delta, post-200 failures tombstone fail-closed — no double-count or overshoot path found.

## Findings

- **P0:** none.
- **P1:** none.
- **P2-1** (`run_meta_wave2.py:3396+`, informational): the conservative prompt estimator (`max((2b+4)/5, 2w)+192`) is the sole basis of worst-case pricing; it is fail-closed by design, but its exact over-estimate ratio vs real BPE was not independently re-derivable statically. No action required.
- **P2-2** (`META_WAVE2_PHASE2_PREP_RECEIPT.md` §3): receipt spark subtotal `$19.937157` is a rounding of exact `$19.93715625`; total `$55.756961` is exact. Cosmetic only; no fix required.

**Bottom line:** the $58.00 hard ceiling, $1.00/$0.10 canary caps, zero Phase-1 overlap, fail-closed canary gate, and crash-safe resume accounting all hold under static inspection. Clear for live spend within the stated envelopes.
`````
