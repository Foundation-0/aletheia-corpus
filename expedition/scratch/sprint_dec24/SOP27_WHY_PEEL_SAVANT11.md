# SOP-25 x SOP-27 False-Bedrock Peel — Savant 4M Sweep #11

- **Task:** clear `[ALETHEIA AUTO-SOP27 SURPRISE/FALSE-BEDROCK TRIGGER]` on `SAVANT_4M_SWEEP_11_REPORT.md` (SHA-256 `dc51bffc5e37d51992b3ddabe22883f3fa32651d8fec8113479cd01c381bb77e`).
- **Method:** SOP-27 retrodictive future-back inversion + recursive "Why?" peeling, terminated by the mandatory T1–T4 false-bedrock sieve.
- **Verification window:** all disk checks re-run 2026-12-27T10:14–10:20Z, i.e. *after* the sweep snapshot (10:12Z). Several items changed state in those 8 minutes; deltas are recorded in §2.
- **Discipline:** read-only; no git mutations, no PRs; every claim below was checked against a primary file on disk (evidence log in §8).

---

## 1. The surprise under the sieve

Sweep #11 (like Sweep #10 before it) reports systemic drift — stale canonical ledgers, duplicate `LPI-356`, inbox/ledger status drift, unreviewed M1 Max PRs, unshipped/unrecorded receipts, unbraided discoveries — *recurring across waves despite existing SOPs* (SOP-21/22b/25/26 all predate this recurrence). The auto-trigger asks: is this a genuine structural surprise, or a false bedrock (an artifact of measurement, a hidden shared prior, or a boundary effect)?

## 2. State deltas verified between sweep snapshot (10:12Z) and this peel (10:20Z)

The sweep's own snapshot was taken while files were still being written; five items moved after it read them:

| Item | Sweep #11 claim (at 10:12Z) | Verified state at 10:20Z |
|---|---|---|
| `math0#367` review (R-7/S-14) | "no receipt exists; leanchecker timed out at 120s; Stopped: deadline" | **Review completed and comment posted** 10:06Z: `NANO_REVIEW_MATH0_367_RECEIPT.md`, comment `issuecomment-8117622732`; all checks PASS except `leanchecker --fresh` timeout at **60s** (scope limit, disclosed in comment) |
| `math0#365`, `definition#38`, `kernels#63` reviews | listed as 0-review PRs | **Reviewed** per `VIBE_HOUSEKEEPING_DEC27_RECEIPT.md` (comments `8116552369`, `8116218074`, `8116542970`; kernels#63: 5,501 triples, 0 failures) |
| `weft-loom#59`, `silic0n#19/#20`, `verge#40` | — | **Reviewed PASS** per `ORDA_ASKA_BATCH_REVIEW_RECEIPT_DEC27.md` |
| `silic0n#23` review (R-7/S-14) | unreviewed | **Still unreviewed**; re-review relaunched ~10:09Z (`PROMPT_NANO_REVIEW_SILIC0N_23.md`, `NANO_REVIEW_SILIC0N_23_R2.log` = keyring line only, no receipt yet) |
| Ledger sync (R-1/R-2/R-3, S-1..S-5 etc.) | not started | **Launched 10:15Z** (`PROMPT_FLASH_SAVANT11_LEDGER_SYNC.md`); `FLASH_SAVANT11_LEDGER_SYNC.log` still keyring-only at 10:20Z; ledgers still show **0 hits** for `Family 387`, `Dujella`, `frontier_v6`, `HighDimDivisorTower`, `SphereMap-v3-LUT4`, `RailCert`, `blood_ir_continuum`, `definition#41/#42/#43`, `math0#364/#368` (grep re-verified) |
| V10 fusion divertor (Strike 1) | prompt-only, empty `deliverable/` | `deliverable/` still empty, but `OPUS56_V10_FUSION_DIVERTOR.log` actively writing (1.19 MB at 10:17Z) — **run in flight** |
| RailCert-Q (S-20) | "0 ledger hits, no queue row" | **Shipped as `definition#44`** (commit `5c6e1b3b`, `civ_strike20_rail_cert_q/NANO_SHIP_RAIL_CERT_Q_RECEIPT.md`, CI PASS, 522/522 mutants killed); ledger row still absent |
| `definition#39/#40/#41/#42/#43`, `math0#368`, `silic0n#22` | shipped PRs with no queue rows | Confirmed shipped/open with green CI (`VIBE_HOUSEKEEPING_DEC27_RECEIPT.md`, `NANO_SHIP_V6_M2_RECEIPT.md`, `NANO_SHIP_V3B_STELLARATOR_RECEIPT.md`, `NANO_SHIP_V5_METAMATERIALS_RECEIPT.md`); queue rows still absent |

**Peel consequence:** part of what the sweep labeled "STILL-OPEN" is ALREADY-RESOLVED or IN-FLIGHT; the triage summary (`SAVANT11_TRIAGE_SUMMARY.md`) classifies against the 10:20Z state, not the 10:12Z snapshot.

## 3. SOP-27 future-back inversion (retrodictive)

**Target state, 2026-12-28:** drift of the five classes (stale ledgers, duplicate IDs, status drift, unreviewed PRs, unbraided finds) is *structurally impossible*, not merely rare. Inverting backwards from that state:

1. For drift to be impossible, every artifact-completion event must atomically produce its canonical registration. → registration must be part of the *same transaction* as shipping, not a later wave.
2. For that, registration must be *mechanically checkable* (a script can verify it), because prose SOPs are executed by heterogeneous agents (Opus/Nano/Flash/M1 Max peers) with different disciplines — verified: the Dec 27 wave used at least 6 distinct worker types, and compliance varied per worker, not per SOP.
3. For checkability, artifacts need stable unique IDs and a single authoritative status field. → the ID generator and status store must be single-writer.
4. For reviews not to stall, timeout must be an *escalation state*, not a terminal state. → review tasks need receipts with verdict ∈ {PASS, FAIL, TIMEOUT-ESCALATED} and an automatic retry with a budget derived from measured build time.
5. For discoveries not to wait for periodic sweeps, artifact creation must *emit an event* consumed by the braid/weave process. → sweeps become auditors of a live graph, not the graph's only writer.

Each backward step terminates in a concrete mechanism (§6). This is the certified shape of the fix: **coupling, not more prose.**

## 4. Recursive "Why?" peel on the recurrence

- **Why are ledgers stale?** Because ledger updates are batched into separate "housekeeping/sync" waves that run *after* shipping waves, and can stall independently (verified live: the 10:15Z sync task had produced zero output 5 minutes in; the Dec-26 `LEDGER_CORPUS_SYNC_RECEIPT_DEC27.md` sync covered only the artifacts its prompt listed — `Dujella`, `Family 387`, `frontier_v6*` were not in its scope and remain at 0 hits).
- **Why are they batched separately?** Because nothing couples "PR opened / CI green / receipt written" to "ledger row exists". Shipping receipts live in `scratch/sprint_dec24/`; ledgers live in `cartography/`; no shared key, no shared commit, no CI check spans both.
- **Why no coupling?** Because the system's unit of work is the *wave* (a batch with a prompt and a deadline), while its unit of truth is the *artifact*. Wave completion is asserted by a receipt; artifact registration is asserted by nothing. Sweep #10 found the same gap (its R-1..R-11), a sync pass was run, and the gap *recurred* in wave 11 — direct empirical proof that wave-level process SOPs cannot close an artifact-level invariant gap.
- **Why did `LPI-356` duplicate?** `PI_INBOX.jsonl` is appended by multiple concurrent agents with no uniqueness gate (verified: duplicate rows at lines 363 and 406; 407 rows; other duplicate IDs `LPI-350/351/...` per sweep; `LPI-379` verified free for renumbering).
- **Why did reviews stall?** Review tasks run with fixed wall-clock deadlines and fixed tool timeouts (120s sweep-era, 60s in the #367 re-review) while `leanchecker --fresh` on a 334-theorem module exceeds both; "Stopped: deadline" was accepted as a terminal state with no receipt, no retry, no escalation (verified in `NANO_REVIEW_M1MAX_NEW_PRS.log` tail and `NANO_REVIEW_SILIC0N_23.log` tail).
- **Why are discoveries unbraided?** Braiding (SOP-22b) is invoked *inside sweeps*, which are periodic and read-only; artifact creation emits no event, so the braid graph only updates when someone remembers to run a sweep.
- **Why did all of this recur despite SOPs?** **Bedrock candidate:** every existing SOP governs *how to run a wave*; none defines a *per-artifact invariant with a mechanical check*. Compliance is therefore voluntary per worker, and volunteers vary.

## 5. T1–T4 false-bedrock sieve

- **T1 (empirical/structural surprise check):** GENUINE. Re-verified on disk at 10:20Z: ledger mtimes (`UNLOCK_FRONTIER.md` Dec 26 00:40, `EXPERIMENTATION_QUEUE.md` Dec 26 16:32, `UPSTREAM_PR_QUEUE.md` Dec 26 17:23, `CONVERGENCE_WEAVES.md` Dec 26 16:25, all -0600) predate the entire Dec 27 wave; 0 hits for 12 probe terms across the five ledgers + `HF_MODEL_CATALOG.md`; duplicate `LPI-356` present at `PI_INBOX.jsonl:363` and `:406`; 24 bare `assert` in `frontier_v4_open_conjectures/deliverable/verify_conjecture_result.py`; 0 `.lean` files under `frontier_v3b_stellarator_coils/`. The surprise is not a measurement artifact — though §2 shows the sweep's *snapshot* undercounted in-flight resolutions, which is itself an instance of the same root cause (no live registration state to read).
- **T2 (hidden-basis / shared-prior check):** The hidden shared prior is **"an SOP that exists is an SOP that is enforced."** Falsified by recurrence: SOP-25/26 existed before Sweep #10, Sweep #10 reported drift, a sync wave ran, and Sweep #11 reports the same drift classes. A second hidden prior — "a deadline-bounded review that times out has failed" — is also false: `math0#367` passed every check except the 60s `leanchecker` timeout, i.e. the timeout measured the *budget*, not the *PR*.
- **T3 (counterexample / boundary-limit check):** Two boundary cases sharpen the diagnosis. (a) *Counterexample to "one sync pass fixes it":* the Dec-26 sync (`LEDGER_CORPUS_SYNC_RECEIPT_DEC27.md`) successfully recorded everything in its prompt scope — and everything outside that scope stayed at 0 hits. Scope-limited batch fixes cannot cover an unbounded artifact stream. (b) *Boundary of the review-timeout class:* `weft-loom#59`/`silic0n#19/#20` reviews completed PASS within budget; `math0#367` completed with a disclosed timeout caveat; `silic0n#23` is the only one still open — the class is "no escalation path on timeout", not "reviews don't happen".
- **T4 (certified bedrock stopping criterion):** STOP at: **"No mechanical invariant couples artifact completion to canonical registration, ID uniqueness, status authority, review completion, or braid emission; all five drift classes reduce to this single missing coupling, and no prose SOP can substitute for it (proven by the #10→#11 recurrence)."** This is certified, not hand-waved: each of the five drift classes was traced to a concrete missing check (§4), each check maps to a mechanism (§6), and the recurrence across two consecutive sweeps falsifies the alternative hypothesis (insufficient prose). No metaphysics remains: every link in the chain is a file, a grep, or a log tail listed in §8.

## 6. Mechanical invariants (one per root cause)

| ID | Root cause (from §4) | Mechanical invariant | Concrete implementation |
|---|---|---|---|
| I-1 | Ledger staleness (R-1, S-1..S-3) | **Ship-transaction invariant:** a PR/receipt is not "done" until its row exists in `UPSTREAM_PR_QUEUE.md` + `PI_IDEAS_LEDGER.md` in the same commit as the push | Pre-push hook + CI job `ledger-row-exists`: fail if the PR URL/SHA appears in no canonical ledger; sweep watermark records `last_ledger_sync_utc` and any artifact mtime > watermark auto-opens a sync task |
| I-2 | Duplicate IDs (R-2, S-4) | **Single-writer ID invariant:** `PI_INBOX.jsonl` appends only via one script holding an exclusive lock, rejecting duplicate IDs | `flock`-guarded append script + daily CI validation: valid JSON per line, zero duplicate `id` fields (the sync prompt already specifies this check — make it a gate, not a task) |
| I-3 | Status drift (R-3, S-5, S-21) | **Single-source status invariant:** `PI_IDEAS_LEDGER.md` is the only writable status store; `PI_INBOX.jsonl` status is a generated mirror | Drift detector script comparing the two, exit nonzero on mismatch; receipts update ledger status in the same transaction as I-1 |
| I-4 | Stalled reviews (R-7, S-14) | **Review-receipt invariant:** no review task may end without a receipt whose verdict ∈ {PASS, FAIL, TIMEOUT-ESCALATED}; timeout auto-retries with budget = 3× measured `lake build` time and files an issue if it times out again | Review wrapper script; `leanchecker` budget ≥ 900s for >300-theorem modules; "Stopped: deadline" becomes a non-terminal state |
| I-5 | Unbraided discoveries (S-6..S-11, S-16..S-18) | **Emission invariant:** creating any `FINDINGS.md`/`*RECEIPT.md` with a SHA emits a record to a braid queue consumed continuously by the SOP-22b weaver | Append-only `braid_queue.jsonl` written by the same artifact-finalizing script; sweeps audit the queue instead of being its only producer |
| I-6 | Scope/claim drift (R-4..R-6, R-8..R-13, R-15..R-21) | **Verdict-tag invariant:** every `FINDINGS.md` carries a machine-readable verdict (`PASS`/`PARTIAL`/`KILL`/`FALSIFIED`/`WITHDRAWN`) that must match its ledger row and any prose that cites it | Verdict field parsed by the I-1 CI gate; stale local drafts (e.g. `org_prs_triple/PR_BODY_DEFINITION.md`) auto-flagged when their SHA differs from the live PR body |
| I-7 | Snapshot skew (this peel's §2) | **Live-state invariant:** sweeps read registration state from the ledgers + a `registration_log.jsonl`, never by inferring from file mtimes mid-write | Sweep brief requires a final re-check pass after T^0 hashing; items found in-flight are labeled IN_FLIGHT, not OPEN |

## 7. What this peel does NOT change

- The scientific content of C-1..C-7 and BR-1..BR-6 is untouched; no convergence was re-derived (read-only discipline, zero Lean/GPU per brief).
- `R-20` stands: all verify-the-verifier steps rely on existing receipts; the §5 kill gates specify what to re-run before shipping.
- No git repository was modified and no PR was opened; only this file and `SAVANT11_TRIAGE_SUMMARY.md` were written.

## 8. Evidence log (primary files checked directly, 2026-12-27T10:14–10:20Z)

- `cartography/PI_INBOX.jsonl`: duplicate `LPI-356` at lines 363 (`pi_insight_golden_ratio_keystone`, 2026-12-26T01:14:05Z) and 406 (`portal` openai/math Dec 25, 2026-12-27T08:18:00Z); 407 rows; `LPI-379` free (IDs present: 370–376, 378).
- `cartography/` mtimes + greps: `UNLOCK_FRONTIER.md` 12-26 00:40, `EXPERIMENTATION_QUEUE.md` 12-26 16:32, `UPSTREAM_PR_QUEUE.md` 12-26 17:23, `CONVERGENCE_WEAVES.md` 12-26 16:25 (-0600); 0 hits for `Family 387`, `Dujella`, `frontier_v6`, `SphereMap-v3-LUT4`, `RailCert`, `blood_ir_continuum`, `HighDimDivisorTower`, `definition#41/#42/#43`, `math0#364`, `math0#368`, `definition#27`/`EvidCert` (in `UPSTREAM_PR_QUEUE.md`); `kernels#54` present only in `EXPERIMENTATION_QUEUE.md:62`.
- `NANO_REVIEW_MATH0_367_RECEIPT.md` + log tail: comment `issuecomment-8117622732` posted; all checks PASS; `leanchecker --fresh` TIMEOUT at 60s (disclosed).
- `NANO_REVIEW_SILIC0N_23.log` tail: `Stopped: deadline`; `NANO_REVIEW_SILIC0N_23_R2.log`: keyring line only (re-review in flight, no receipt).
- `VIBE_HOUSEKEEPING_DEC27_RECEIPT.md`: `definition#39` (`be36a7eb`), `#40` (`a1e6772a`), `silic0n#22` fix (`33cc87b9`), reviews of `definition#38`, `math0#365`, `kernels#63` (5,501 triples, 0 failures).
- `NANO_SHIP_V6_M2_RECEIPT.md`: `definition#41` (`a44e4e03`), `math0#368` (`1f702c99`). `NANO_SHIP_V3B_STELLARATOR_RECEIPT.md`: `definition#42` (`93c37faf`, R2 renames applied). `NANO_SHIP_V5_METAMATERIALS_RECEIPT.md`: `definition#43` (`a82fb4f2`, 14/14 Lean). `civ_strike20_rail_cert_q/NANO_SHIP_RAIL_CERT_Q_RECEIPT.md`: `definition#44` (`5c6e1b3b`, 522/522 mutants).
- `ORDA_ASKA_BATCH_REVIEW_RECEIPT_DEC27.md`: `weft-loom#59`, `silic0n#19`, `silic0n#20`, `verge#40` all PASS with posted comments.
- `frontier_v4_open_conjectures/deliverable/verify_conjecture_result.py`: `grep -c 'assert '` = 24 (R-5/S-13 confirmed).
- `frontier_v3b_stellarator_coils/`: `find -name '*.lean'` = 0 files (R-8/S-12 confirmed; blueprint self-labels "None of this has been compiled").
- `frontier_v10_fusion_divertor_wall/`: `deliverable/` empty; `OPUS56_V10_FUSION_DIVERTOR.log` 1,197,664 bytes and actively writing at 10:17Z.
- `org_prs_triple/PR_BODY_DEFINITION.md:5-7`: still contains withdrawn `112.13x`/`phi strictly wins` framing; live PR corrected per `opus56_definition22_fix/FINDINGS_DEF22_FIX.md` (commit `62d11aed`, reply `8105607484`, "Withdrawn" line verified).
- `gemma4_e4b_lut4_rtx3080/BLINDED_AUDIT_GEMMA4.log`: FAIL driven by expedition-wide hygiene scan (40 `.safetensors`, 49 `.gguf`, 2,121 `.pyc`, 182 `__pycache__`), release directory itself clean (R-6 confirmed as hygiene-scope issue, not release content).
- `arch_genesis_v4_gpu_scale/FINDINGS_CDQI_1M_R2.md:1`: "KILL (5/9 gates passed)" (R-12/S-19 confirmed as correctly-labeled negative result).
- `frontier_v3_qldpc_breakthrough/UNITARY_CHALLENGE_PR_RECEIPT.md`: `#18384/#18385/#18386` CI PASS; `#18389` held in `action_required` (maintainer approval) (R-14 confirmed still open).
- `civ_strike21_water_cert_q/`, `civ_strike22_ammonia_cert_q/`: logs last written 06:35Z/06:36Z, deliverables still engine-only, no `FINDINGS.md` (S-20: strikes stalled, not active).
- `PROMPT_FLASH_SAVANT11_LEDGER_SYNC.md` + `FLASH_SAVANT11_LEDGER_SYNC.log`: sync task launched 10:15Z, zero output at 10:20Z (I-1/I-2/I-3 work IN_FLIGHT).
- `LEDGER_CORPUS_SYNC_RECEIPT_DEC27.md`: prior sync recorded `meridian#32`, `fulcrum#25`, `OpenStriker#1`, `definition#28/#29/#30`, `silic0n#17`, `kernels#62` into `PI_IDEAS_LEDGER.md` (LPI-354) and `frontier_portals.md` (PORTAL-831) — partial prior resolution for S-15/S-16.

---

*Bottom line:* the recurrence is genuine (T1), caused by a false shared prior that prose-SOPs enforce behavior (T2), bounded by the failed batch-sync counterexample and the review-timeout boundary (T3), and certified to stop at one missing mechanism — per-artifact mechanical coupling of completion to registration (T4). Seven invariants (I-1..I-7) close it; five are executable this week with existing scripts.
