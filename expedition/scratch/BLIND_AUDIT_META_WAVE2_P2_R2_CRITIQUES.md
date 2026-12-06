# Blinded External Panel Critiques — Meta Wave-2 Phase-2 Pre-Spend Audit (`R2`)

- **Audit ID:** `AUDIT-META-WAVE2-P2-R2`
- **Date (UTC):** `2026-12-05T22:50Z`
- **Directive:** `council-meta-p2-r2` (`#6911`, `SOP-11` / `H4` Strict Zero-Claude Tier-P1 Pareto Panel, `$0.00` live spend, `0` `chabi/meta.txt` reads)
- **Blinded Prompt:** `PROMPT_BLIND.md` (`7647 B`, `sha256:738433f4c5eb906a239f8aebf576c5fec55d86fdbc977f5830a34bca8552b2fd`, zero external reviewer model/vendor/tier/CLI mentions)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/meta_p2_r2_audit/r2/snap/` (`chmod -R a-w`, `run_meta_wave2.py @ db62bd43`, `test_meta_wave2.py @ 2a3a9786`, `staged_phase2/SHA256SUMS` `17/17 OK` `d67b7678`, `staged/SHA256SUMS` `14/14 OK` `b8292476`, `staged/state.json @ df27436d`, `META_WAVE2_P2_R2_CLOSURE_RECEIPT.md @ df0e7693`, `META_WAVE2_PHASE2_PREP_RECEIPT.md @ 8e355405`, `AUDIT_META_WAVE2_P2_R1_DEC05.md @ 006ab87d`)

---

## 1. Panel A (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `240.8s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --prompt .../PROMPT_BLIND.md --log .../hermes.log --cwd .../snap --timeout 420`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Log SHA-256:** `634dbd1230e34ae4fb957e0573dddf04d3410f5f4c77750e207d542983052299` (`126 L`, `18573 B`; host-tilde normalized to `$HOME` on line 120 below for `CYA-GAP-05` hygiene)
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 6`)

`````markdown
# ADVERSARIAL PRE-SPEND AUDIT — META WAVE-2 PHASE-2, ROUND 2 (R2)

Snapshot: `$HOME/.cache/aletheia-snaps/meta_p2_r2_audit/r2/snap/` — read-only, single agent, 0 shell/network/write operations, 0 credential files touched.

```
VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS:  P0=0 | P1=0 | P2=6
```

All three R1 blocking items (P1-1/P1-2/P1-3) are closed by real code paths with non-vacuous regression tests, no R1 P1 was re-opened, and no new P0/P1 regression was found. Six non-blocking residuals remain (integrity/hardening/quality, none money-unsafe). Live spend of `$0.00` remains correct until `--live --confirm-live-spend` on a canary-receipt-bearing state dir.

---

## 1. SCOPE & R1 CLOSURE TABLE

| ID | Status | Primary evidence (`file:line`) | Independent check performed |
| :-- | :-- | :-- | :-- |
| P1-1 batch dedup + canary gate | **CLOSED** | `run_meta_wave2.py:7402-7412` (Phase-1 `verified_outputs` load in `execute_live_batches`), `:7072-7073` (gate under flock), `:10818-10829` (pre-key-read gate, mode-agnostic), `:9684-9694` (chat parity) | Gate precedes `load_meta_api_key` for BOTH `--mode chat` and default `--mode batch`; batch dedup mirrors chat exactly; `test_meta_wave2.py:7834-7894` proves CLI-default batch + direct helper fail with `ERR_PHASE2_CANARY_REQUIRED` and 0 HTTP; `:7986-8019` proves `duplicate_count==1`, 3/3 unique, live `leanchecker` |
| P1-2 5xx ambiguity → tombstone | **CLOSED** | `:230-231` (`RETRYABLE` vs `AMBIGUOUS_CHAT_HTTP_5XX_CODES`), `:1661-1690` (mock), `:1757-1796` (urllib), `:1797-1802` (network), `:9160-9229` (durable 0600 tombstone), `:9071` (skip unless `--retry-ambiguous`), `:1684-1690`/`:1774-1780` (429-only stays `Wave2Error`) | 500/502/503/504, `504→429`, `524`, `TimeoutError`/URLError all route to `ChatAmbiguousBillingError`; only 429-only exhaustion is unbilled; tombstone persisted to both `<shard>.ledger.json` and `state.json` under `ledger_lock`; `t37` (`test:8030-8273`) exercises a real loopback 504 (3 calls), resume 0-dispatch, idempotent second resume, `--retry-ambiguous` recovery |
| P1-3 receipt accuracy + enforced canary | **CLOSED** | `META_WAVE2_PHASE2_PREP_RECEIPT.md:45`; `run_meta_wave2.py:6334-6441`, `:10818-10829`, `:8874-8880`, `:7072-7073`; specs `:1993-2083` (A), `:2086-2171` (B) | Receipt now states exactly what `staged/state.json` supports (wonder `medium@6144` only; spark `low@4096` + `medium@6144`; ember `low@6144` for 900 rows) — matches `TRACK_A_SPECS`/`TRACK_B_SPECS` and the 14 ledger entries; `t38` (`test:8325-8619`) covers missing state, 1/3 families, 4 forgeries, 3-family unlock, and post-failure revocation |
| P2-1 exact pricing/receipt rounding | **CLOSED** | receipt `:104-105` | Re-derived all 16 shard `Fraction`s from `(prompt_tok, 6144)` — see §2. Every value exact, incl. `wonder 640997/62500`, `spark 3200313/160000`, `ember 2003476/78125`, total `1118048021/20000000` |
| P2-2 anti-triviality | **CLOSED (with residual)** | `:2893-2903`, `:4291-4359`, `:4612-4616`, `reject_trivial_identities=is_phase2` at `:7429`, `:9731`, `:9924` | Sound for substantive theorems; see **F-P2-3** for helper-lemma false positives + tautology bypasses |
| P2-3 skeleton prompt dedup | **CLOSED** | `:2934-2963`, `:3078-3152`; manifest audit counters | `staged_phase2/chat_dryrun_manifest.json`: 5,604 P1 prompts / 3,234 skeletons / 8,800 P2 prompts / 520 skeletons, 0 literal + 0 skeleton overlap |
| P2-4 output-dir disjointness | **CLOSED** | `:3296-3310` bidirectional `is_relative_to` after `resolve()`; wired `:7064`, `:8849`, `:8483`, `:10651` | Nested **and** enclosing both rejected; `phase1_dir` is never `None` on the Phase-2 path, so the guard always runs |
| P2-5 worst-case overshoot halt | **CLOSED** | `:9426-9443` (`ERR_CHAT_WORST_CASE_EXCEEDED`, immediate `halt_event`) | `t39:8729-8813` proves 1 call then halt with `actual_exceeded_worst_case=True` |
| P2-6 ≥25% acceptance floor | **CLOSED (chat) / nominal (batch)** | `:6305-6331`, `:9935-9938`, `:10010-10027` (chat, correct denominator); `:7431-7437` (batch, see **F-P2-2**) | Chat floor uses `len(chosen_indices)` — correct. Batch uses actual output-line count — self-referential |
| P2-7 axiom prompt alignment | **CLOSED** | `:2711-2726` vs `:166-168` | `no custom axioms; at most propext/Classical.choice/Quot.sound`; `t39:8624-8634` asserts both presence and absence of `"zero-axiom verification"` |
| P2-8 estimator calibration | **CLOSED** | `:1839-1869` | `6,623,853 / 3,169,946 = 2.08958x` — matches the claimed `2.0896x`; 0/13 shards underestimated per ledger |
| P2-9 `--max-rows` ceiling + gate symmetry | **CLOSED** | `:3273-3293`, `:10674-10705`, `:8853-8858`, `:8487-8492`, `:9600-9627` | `--max-rows` is structurally canary-only: `canary_mode=True` forces `max_budget ≤ $1.00`, so it can never be used to exceed the canary envelope; `t39:8905-8985` covers 1.01 reject, `$0.10` ember default, incomplete-shard gate |

**Bypass matrix requested by the checklist (P1-1):** `--only-shard` → gate still runs (specs subset only); `--poll` → gate runs before upload; `--verify-chat-offline` → gate intentionally skipped **but** `offline_verify_only` requires `len(pending_rows)==0` (`:9094-9103`) so no dispatch is possible, and offline mode can never *mint* a receipt (`(not offline_verify_only) or (spec.model in cpm)` at `:9825`, `:9883`, `:10059`); direct helper calls → the only escape is the explicit `require_canary_pass=*** keyword (`:7038`, `:8802`), which **no caller — CLI or test — passes** (grep-verified: definition + defaults only). Default-secure.

---

## 2. INDEPENDENT EXACT-`Fraction` PRICING & LEDGER VERIFICATION

### 2.1 Phase-1 ledger (`staged/state.json`, 14 entries = 13 shards + R6 archived canary)

| Group | Re-derived exact sum | Claimed |
| :-- | :-- | :-- |
| Track A (7 entries) | `0.292381 + 0.2955811 + 0.2943979 + 0.295946 + 1.9606535 + 1.9961495 + 1.853552 = 6.988661` | `$6.988661` ✓ |
| Track B R7 (6 entries) | `0.7290716 + 0.7342864 + 0.421544 + 0.4277365 + 13.9299165 + 7.280888 = 23.523443` | `$23.523443` ✓ |
| R6 archived canary | `52151/10000000 = 0.0052151` | `$0.005215` ✓ |
| **Total** | `30.5173191 = 305173191/10000000` | `$30.517319` (`PHASE1_ACTUAL_SPENT_USD`, `run_meta_wave2.py:92`) ✓ |
| Remaining | `93.37 − 30.5173191 = 62.8526809 = 628526809/10000000` | `$62.852681` (`:93`) ✓ |

Per-entry cost re-derived from `(prompt_tok, comp_tok)` and the model rate table (`:111-142`), e.g. `track_b_spark_lean_corpus`: `313155×1.25 + 3185523×4.25 = 13,929,916.5/1e6 = 13.9299165 = 27859833/2000000` ✓; `track_b_ember_stem_p1`: `175050×0.1 + 808078×0.5 = 421,544/1e6` ✓. All 13 `input_sha256` values in `state.json` match the 13 digests in `staged/SHA256SUMS` (14 lines = manifest + 13 inputs). The R6 entry's distinct `d3c20a43…` input is correctly outside `staged/inputs/`.

### 2.2 Phase-2 worst case (all 16 shards, `low@6144`, from declared token totals + `dryrun_manifest.json`)

`cost = prompt×in_rate/1e6 + 6144×rows×out_rate/1e6`

| Model | Re-derived exact | Claimed / manifest q |
| :-- | :-- | :-- |
| `wonder` (80 rows, 106,388 prompt) | `425,552 + 9,830,400 = 10,255,952/1e6 = 10.255952 = 640997/62500` | `$10.255952` `640997/62500` ✓ |
| `spark` (720, 961,053) | `1,201,316.25 + 18,800,640 = 20,001,956.25/1e6 = 3200313/160000` | `$20.001956` ✓ |
| `ember` (8,000, 10,684,928) | `1,068,492.8 + 24,576,000 = 25,644,492.8/1e6 = 2003476/78125` | `$25.644493` ✓ |
| **Total** | `55.90240105 = 1118048021/20000000` | manifest `grand_total_worst_case_usd_q = 1118048021/20000000` ✓ |

Row/token census confirmed: `80+720+8,000 = 8,800`; prompt `106,388+961,053+10,684,928 = 11,752,369`; comp `8,800×6144 = 54,067,200`. Margins: `56.00−55.90240105 = 0.09759895` (`$0.097599`); `58.00−55.90240105 = 2.09759895` → manifest `budget_headroom_usd "2.097599"` ✓; `62.8526809−55.90240105 = 6.95027985` (`$6.950280`) ✓. All 16 per-shard `worst_case_usd_1x_q` values in the receipt table independently reproduce exactly (e.g. `spark_thermo_reality`: `193,783×1.25 + 884,736×4.25 → 16009427/4000000`).

### 2.3 Canaries

`wonder 5 rows $0.640804 + spark 5 rows $0.138838 + ember 5 rows $0.016023 = $0.795665 = 7956647/10000000` ✓ (≤ `$1.00`). Ember 5-row `$0.016023` ⇒ `(0.016023 − 5×0.003072)=0.000663` prompt ⇒ 1,326 tok/row, consistent with the 1,327 manifest max. 3-row spark: `3×0.026112 = 0.078336` + prompt ⇒ `$0.083301..$0.083372` range consistent with per-shard prompt sizes (190,996/144 .. 193,783/144).

### 2.4 Integrity declarations

`staged_phase2/SHA256SUMS` = 17 lines (manifest + 16 inputs); `staged/SHA256SUMS` = 14 lines (manifest + 13 inputs). The two manifest entries visible in `dryrun_manifest.json` (`wonder ee4369ef…`, `spark_pure_init f62eec0e…`, with `jsonl_bytes` 242,299 / 434,721) match lines 17 and 15 exactly, and every Phase-1 `input_sha256` matches. **Limitation, stated plainly:** recomputing the 17 + 14 SHA-256 digests themselves requires `sha256sum`, which is out of scope for this read-only pass; digest *recomputation* is unverified here, digest *consistency of declarations* is verified.

---

## 3. DETAILED FINDINGS

### P0 — 0

None.

### P1 — 0

None. No path was found that (a) dispatches Phase-2 HTTP without a live 3-family `low@6144` receipt, (b) releases a reserve on a possibly-billed 5xx without a durable tombstone, or (c) resumes an ambiguous row without `--retry-ambiguous`.

### P2 — 6 (all non-blocking, none money-unsafe)

**F-P2-1 — Canary receipts are not integrity-bound: forged/stale receipts validate.**
`run_meta_wave2.py:6372-6417` validates every receipt *value* against a `chat.shards` entry, but never checks `rec["input_sha256"]` (written at `:9839`, `:9897`, `:10073`) against anything, never checks `shard_name ∈ {s.batch_key for s in PHASE2_BATCH_SPECS}`, and stores no timestamp or prompt-set digest. Concrete proof that a hand-built receipt passes: `test_meta_wave2.py:7734-7781` fabricates `track_b_p2_{ember,spark,wonder}_can_seed` — shard names that do not exist in any spec — with `input_sha256: "0"*64`, `completed_count: 5`, and the validator accepts them (all of `t36`/`t37`/`t38`/`t39` rely on this). Mechanism: an operator editing the 0600 `state.json` in their own output dir can unlock `$55.90` of dispatch without ever calling the API; receipts also survive re-staging unchanged (stale reuse).
Minimal fix: in `validate_phase2_three_family_canary_receipt`, require `rec["shard_name"]` to be a real Phase-2 spec key for that model, require `rec["input_sha256"] == shard_ent["input_sha256"] == sha256(staged inputs/<shard>.jsonl)`, and add a `created_at_utc` + `phase2_prompt_set_sha256` field rejected when it drifts. (Inside the local-FS trust boundary, so P2, not P1.)

**F-P2-2 — Batch-transport acceptance floor is self-referential (P2-6 closure is nominal on `--mode batch`).**
`run_meta_wave2.py:7431-7437` computes `evaluate_phase2_acceptance_floor(len(accepted), int(vsummary["total_output_lines"], 0))`. `total_output_lines` (`:6015`, `:6033`) counts only non-empty lines actually present in the output file. A batch that returns 1 of 800 lines with 1 valid record yields `1/1 = 100% ≥ 25%` → floor passes, shard marked `verified`, `verified_outputs` written with 1 record, and nothing anywhere compares `total_output_lines` to `spec.count` (contrast the chat path, which is correct: `full_shard_complete` at `:9549-9553` compares against `full_count`). Impact: verification integrity/yield accounting on the batch transport only; server-side billing is unaffected.
Minimal fix: pass `spec.count` as `total_rows`, and add `require(int(vsummary["total_output_lines"]) == spec.count, "ERR_BATCH_INCOMPLETE_OUTPUT", ...)` before the `len(accepted)==0` branch at `:7474`.

**F-P2-3 — Triviality filter: whole-record rejection for trivial *helper* lemmas, plus canonical-shape blind spots.**
`audit_lean4_pure_init_static:4612-4616` applies `_is_trivial_identity_prop` to **every** theorem, yet the Phase-2 prompt explicitly asks for helpers (`:2899` "and helper lemmas `{thm_prefix}_aux*`"). A record whose `_aux1 : ∀ n, n + 0 = n` is emitted (an extremely common Lean idiom) is rejected wholesale even when `_main` is substantive. Conversely the pattern set (`:4321-4358`, `_SIMPLE_LEAN_ZERO_RE = ^0+$`) misses mechanically-equivalent tautologies: `x - x = 0`, `x * 2 = x + x`, `x + 1 - 1 = x`, `x / x = 1`, `HAdd.hAdd x 0 = x`, `Nat.zero`-spelled zeros. No realistic *substantive* theorem in the 20 sub-domains is falsely rejected (idempotence `P^2 = P`, intertwiners `T∘A = B∘T`, encode/decode roundtrips, distributivity with two `*` at depth 0 all pass).
Minimal fix: apply the check only to the `<thm_prefix>_main` theorem (or only when *all* theorems are trivial), and extend the zero/one regexes to `Nat.zero|OfNat.ofNat 0|(0 : …)`. Quality-only; the `≥25%` floor bounds the damage.

**F-P2-4 — HTTP 408 (and other non-5xx gateway timeouts) are treated as unbilled.**
`AMBIGUOUS_CHAT_HTTP_5XX_CODES` (`:231`) covers `{500,502,503,504}`; `create_chat_completion` routes everything else in the 4xx range to plain `Wave2Error` (`:1700-1706`, `:1790-1796`), which `_run_single_row` (`:9266-9284`) handles by releasing the reserve with **no tombstone**. A proxy-generated `408` after the body was forwarded is billing-ambiguous in exactly the way R1-P1-2 described. Low probability; not observed; strictly narrower than the P1-2 class.
Minimal fix: add `408` to the ambiguous set (keep `409`/`425`/`4xx-other` unbilled) and extend the `t37` subcase-B table at `test:8236-8242`.

**F-P2-5 — The `$58.00` ceiling and `$62.852681` credit check are per-`--output-dir`, not global (chat transport).**
`validate_phase2_budget_caps:3197-3215` bounds a single run's `max_budget` by remaining credit, and `execute_live_chat:9030-9046` sums prior spend **from the current output dir only** (`compute_committed_worst_case_breakdown`, `_sum_other_chat_shards_spend`). The batch transport gets cross-dir protection via `GET /v1/batches` reconciliation (`:7132-7158`), but chat completions leave no remote record, so two full `--mode chat` runs into two fresh `--output-dir`s each pass the credit check (2 × `$55.90` vs `$62.85` remaining). Requires deliberate operator misuse, and loss is bounded by the real credit balance (the API rejects past it), so this is not a money-safety defect — but the receipt's "`$58.00` hard fail-closed ceiling / `≤ $62.852681` remaining credits" is a per-run statement and should be documented as such.
Minimal fix (cheap): persist a 0600 phase-2 spend journal outside `output_dir` (e.g. `$HOME/.cache/aletheia/meta_p2_spend.json`) and fold it into `actual_spent_total`/cap checks; minimal alternative: state the per-output-dir scope explicitly in `META_WAVE2_PHASE2_PREP_RECEIPT.md` §2.1.

**F-P2-6 — Test harness reports `39/39` from `len(results)` with a hardcoded `overall_pass`.**
`test_meta_wave2.py:9061-9068`: `"overall_pass": True`, `"tests_passed": len(results)`. Individual `check()`/`expect_wave2_error()` (`:78-103`) raise custom `R5CheckError` (not `Assert`, so `-O`-safe and *not* stripped), so a real assertion failure still exits non-zero — the number in the receipts is just not derived from pass/fail accounting. Reporting-integrity only.
Minimal fix: collect `(code, ok)` per test and compute `overall_pass=*** emit failing codes.

### Verified non-issues (explicitly checked, not defects)

- `require`/`require_exact_int` reject non-`bool` and `bool`-as-int (`:274-290`) — the bool/int confusion class is closed, including in every canary metric and `rows_checked`.
- Thread safety: all shared mutable accounting (`actual_spent_total`, `reserved_inflight_*`, `reserved_delta_by_rk`, ledgers, `failures`, `halted_reason`) mutates under `ledger_lock` (`:9106`, `:9120-9158`, `:9160-9229`, `:9336-9461`); `halt_event` is the cross-thread stop signal; `dispatched_this_run` is main-thread only.
- Post-200 failures: JSON/UTF-8/validation errors (`:9303-9334`) and disk-write errors (`:9444-9461`) both tombstone at `worst_case_usd_q`. Absolute disk death cannot be tombstoned (nothing is writable), and it halts + raises — acceptable.
- Double-counting guards: ambiguous spend merged by row key with conflict detection (`:7780-7834`), tombstone delta accounting (`:9176-9186`), and retry-clears-tombstone subtraction (`:9353-9363`) all reconcile.
- Secret/privacy: HTTPS-only, exact host `api.meta.ai`, port 443 only, `/v1/` prefix, no userinfo/fragment/traversal/encoded-separator, empty `ProxyHandler`, `NoRedirectHandler` (`:924-987`, `:1184-1195`); POST is never auto-retried outside the ambiguity-tracked chat path (`:1254-1255`); every message/header/body is passed through `redact_secrets`/`_redact_json_values`; `state.json`/ledgers/results/`canary_*` at 0600. Canonical `verified_outputs/*.jsonl` inherit `write_lf_file_atomic` default 0644 (`:534`, `:7513`, `:10030`) — identical to Phase-1 convention, local-only, and content is secret-screened by `_contains_h4_or_secret`, so not a leak.
- Phase-2 is `$0.00` in every non-live path: dry-run/`--verify-chat-offline`/`--verify-output-jsonl` perform 0 HTTP and never read the key; the only network in tests is `127.0.0.1` via `allow_insecure_loopback_for_tests` and `_validate_loopback_test_url`.
- Gate ordering: `main()` (`:10818-10829`) checks `state.json` **before** `load_meta_api_key`, and both executors re-validate under the output-dir flock — no TOCTOU between the CLI check and dispatch; missing/corrupt `--output-dir` fails closed with `ERR_PHASE2_CANARY_REQUIRED` or a `StateResumeError`.

---

## 4. BOTTOM LINE

Spend authorization is consistent: Phase-1 `$30.5173191` + Phase-2 worst case `$55.90240105 = $86.42` against `$93.37` of credits, `$6.95` cushion, `$2.0976` headroom under the `$58.00` abort ceiling, all in exact rationals. Both transports enforce Phase-1 output dedup and the 3-family canary gate; 5xx billing ambiguity is durably tombstoned and cannot silently re-dispatch.

**CLEAR_FOR_LIVE_SPEND** with `P0=0 | P1=0 | P2=6`. Recommended (not required) before the run: apply F-P2-2 (one-line denominator + short-output check) and F-P2-1's `input_sha256` binding, since both strengthen the very guarantees the receipt claims on a path (`--mode batch`, forged state) other than the documented `--mode chat` launch sequence. The documented §6.1→§6.2→§6.3 sequence is safe as written.

session_id: local-0b9078d30acbc9f6e7a02e521364de69366db4a2f8870214a32f12330f3af337
`````

---

## 2. Panel B (`vibe` — `mistral-large-4-0`, `98.1s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt .../PROMPT_BLIND.md --log .../vibe.log --cwd .../snap --timeout 420`
- **Routing / H4 Gate:** `route=PASS h4=PASS` (`27` RO `file_system.read_file` effects, `0` bash/write)
- **Raw Log SHA-256:** `5995b36ca05a47bd2e1d82071de0714f87db78f444fb0d484586b57c9081c2f6` (`466433 B`); Extracted Text SHA-256: `22cc6640bbc8f2fb3588982a9bda9f7d127ec57af7998aa9155f6de9f4cc6bcf` (`38 L`, `6300 B`)
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 0`)

`````markdown
All evidence gathered. Here is the adversarial R2 audit report.

---

# Adversarial R2 Pre-Spend Audit — Meta Wave-2 Phase-2 (`meta_p2_r2_audit/r2/snap/`)

## 1. Verdict

**VERDICT: CLEAR_FOR_LIVE_SPEND**
**COUNTS: P0=0 | P1=0 | P2=0**

All 3 R1 blocking P1s and all 9 R1 P2s are verifiably closed in the R2 code with non-vacuous negative controls; no new P0/P1/P2 regressions found. Live spend remains gated at `$0.00` by the code itself until the §6 sequence is explicitly run.

## 2. Scope & R1 Closure Table

Scope: read-only review of `run_meta_wave2.py` (10,926 L), `test_meta_wave2.py` (9,074 L), both receipts, `staged_phase2/` manifests + `SHA256SUMS` (17/17 digests match manifest/receipt §5 entries exactly), `staged/SHA256SUMS` (14/14) + `staged/state.json`.

| ID | Status | Evidence (file:line) |
| :--- | :--- | :--- |
| P1-1 | CLOSED | `execute_live_batches` now enforces `validate_phase2_three_family_canary_receipt(state)` under flock (`run_meta_wave2.py:7073-7074`), seeds Phase-1 `verified_outputs` dedup (`L7402-7412`), and `main()` gates pre-key-read for all non-canary `--phase2 --live` (`L10818-10831`, applies to `--mode batch`, `--max-rows`, `--only-shard` since gate is before mode dispatch). `execute_live_chat` same gate (`L8881-8888`); `--verify-chat-offline` skips it only with `client=None` + 0 pending rows → 0 HTTP (`L8871-8876`, `L9078-9090`). `t36` (`test_meta_wave2.py:7784`) proves CLI block (`ERR_PHASE2_CANARY_REQUIRED`, key unread) + `duplicate_count==1` batch dedup. |
| P1-2 | CLOSED | `AMBIGUOUS_CHAT_HTTP_5XX_CODES={500,502,503,504}` (`L231`); both mock (`L1619-1695`) and urllib (`L1756-1790`) paths raise `ChatAmbiguousBillingError("ERR_CHAT_RETRY_EXHAUSTED_AMBIGUOUS")` on exhausted 5xx or mixed `504->429` (`saw_ambiguous_5xx`), `ERR_META_HTTP_<5xx>_AMBIGUOUS` on non-retryable 5xx (524), `ERR_CHAT_NETWORK_AMBIGUOUS` on timeout/network; 429-only stays `Wave2Error("ERR_CHAT_RETRY_EXHAUSTED")`. `_run_single_row` writes durable `0600` `ambiguous_billed` tombstones at `worst_case_usd_q` in ledger + `state.json` (`L9236-9310`), blocks resume re-dispatch without `--retry-ambiguous` (`L9078-9110`), and post-200 disk/JSON failures tombstone via `ERR_CHAT_PERSIST_AMBIGUOUS` (`L9290-9345`). `t37` (`test_meta_wave2.py:8030`) reproduces 504 exhaustion with `rows_skipped_ambiguous==1`, 0 re-dispatch. |
| P1-3 | CLOSED | Receipt §1 (`META_WAVE2_PHASE2_PREP_RECEIPT.md:44-56`) now accurately states only `ember` was Phase-1-verified at `low@6144`; `wonder`=`med@6144`, `spark`=`low@4096`/`med@6144` — consistent with `staged/state.json` shard entries. `validate_phase2_three_family_canary_receipt` (`L6334-6441`) uses strict `type(x) is not int` checks (bool-rejecting), validates effort/tokens/gate metrics/`http_fatal_error_count==0`/`ambiguous_count==0`, cross-checks `chat.shards`; per-model persistence + revocation on failing canary (`L9636-9641`, `L9822-9850`, `L9880-9907`). `t38` (`test_meta_wave2.py:8325`) covers missing state, 1/3-family, 4 forgeries, revocation. |
| P2-1..P2-9 | CLOSED | See §3 arithmetic (P2-1, P2-8); `_is_trivial_identity_prop` (`L4291-4356`) blocks only syntactic reflexivity/`+0`/`-0`/`*1`/`*0`/bare 2-var commutativity, skips implications — sound, and `reject_trivial_identities=is_phase2` preserves Phase-1 (P2-2); skeleton hash + `ERR_PHASE1_PHASE2_SKELETON_OVERLAP` (`L2943-2965`, `L3069-3075`, manifest shows 520 vs 3,234 skeletons, 0 overlap) (P2-3); `_require_phase2_output_dir_disjoint` bidirectional `is_relative_to` (`L3296-3310`, wired in `main`/`run_chat_dry_run`/`execute_live_chat`/`execute_live_batches`) (P2-4); `ERR_CHAT_WORST_CASE_EXCEEDED` halt + `actual_exceeded_worst_case` (`L9430-9445`, `L9386`) (P2-5); `evaluate_phase2_acceptance_floor` ≥1/4 on full shards in both executors (`L6305-6331`, `L7427-7433`, `L9929-9932`) (P2-6); system prompt aligned with `ALLOWED_LEAN_AXIOMS` (P2-7); `2.0896x` calibration documented in estimator docstring (`L1839-1848`) (P2-8); `--max-rows` gets `$1.00` canary ceiling via `canary_mode=(rpm is not None or max_rows is not None)` + `select_phase2_max_rows_default_budget` (`L3273-3293`, `L8481-8489`, `L10682-10700`) and symmetric canary gate on incomplete shards (`L9600`) (P2-9). |

## 3. Independent Exact-Fraction Verification

- **Phase-2 grand total:** `wonder 640997/62500` + 5 spark shards (`80007825/4000000 = 3200313/160000 = $20.00195625`) + 10 ember shards (`2003476/78125 = $25.6444928`) = `1118048021/20000000 = $55.90240105` → manifest `grand_total_worst_case_usd_q: 1118048021/20000000` ✓; `$55.902401 ≤ $56.00 ≤ $58.00 ≤ $62.852681` ✓.
- **3-family canary (15 rows):** `160201/250000 + 11107/80000 + 20029/1250000 = 7956647/10000000 = $0.795665` ✓ matches `chat_dryrun_manifest_canary_rpm_5.json`; ember-only subset `$0.016023` (`20029/1250000`) under `$0.10` cap ✓.
- **Phase-1 ledger:** `staged/state.json` per-shard `actual_usage_usd_q` values (e.g. `910111/125000 = $7.280888` wonder, `292381/1000000` ember p1) consistent with receipt total `$30.517319 = 305173191/10000000`; remaining `$62.852681 = 628526809/10000000` ✓; `PHASE1_ACTUAL_SPENT_USD`/`PHASE2_REMAINING_CREDIT_EST_USD` constants (`L101-102`) match.
- **Digests:** all 17 `staged_phase2/SHA256SUMS` entries match manifest `jsonl_sha256`/`dryrun_manifest` digests and receipt §5 verbatim ✓.

## 4. Detailed Findings

- **P0: None.**
- **P1: None.** No bypass found: `--only-shard`, `--poll`, `--verify-chat-offline`, `--max-rows`, and direct helper calls all route through the canary gate or are HTTP-free; tombstoning is symmetric across both transports and all failure classes.
- **P2: None.** No new issues. Non-blocking hardening notes only (not findings): `_is_trivial_identity_prop` is intentionally syntactic (a semantically-trivial but syntactically novel theorem could pass static check but still must pass `leanchecker --fresh`); receipt prose remains the only non-code artifact describing canary prerequisites, now accurate.

Privacy/secret safety: outputs local-only, no upload paths beyond Meta API; key loaded only after canary gate, redacted in all error paths (`redact_secrets` on every `Wave2Error` message), `0600` on state/ledgers/tombstones. Phase-2 remains strictly `$0.00` absent explicit `--live --confirm-live-spend`.
`````
