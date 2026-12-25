# 4M-Context Retroactive Convergence & Lost/Forgotten Value Sweep

**Model:** `subquadratic/subq-savant-1.5` (4M context, `opencode-go/subq-savant-1.5`, `--sweep-4m`) · **LPI:** `LPI-346` · **Mode:** CPU-only, READ-ONLY across all repos/corpus, ZERO GPU, ZERO Lean, ZERO git push/PRs, ZERO touching `chabi/`.

**Audit window:** `2026-12-22 10:22` → `2026-12-25 11:45` **local time (UTC-6)**, i.e. `2026-12-22T16:22:00Z` → `2026-12-25T17:45:00Z`.

**Boundary precedent:** the previous `subq-savant-1.5` sweep completed `2026-12-22 10:22` local in `scratch/lpi294_doors_deep_strike/SAVANT15_MANUSCRIPT_EXCAVATION.md` (14 candidates C01–C14). This sweep starts where that one stopped and covers every later activity through the 11:45 local cutoff.

**Deliverables:**
- This report (identical copy at `SUBQ_SAVANT15_RETRO_SWEEP.md`)
- `LOST_VALUE_INVENTORY.json` (machine-readable, 45 lost items, 39 portals, 13 collisions, 10 strikes, ledger gaps, transcript stats, source hashes)
- `SUBQ_SAVANT15_RECEIPT.md` (≤30-line executive summary + SHA-256s)

---

## 0. Method, coverage and exact counts

### 0.1 Primary `T^0` sources ingested

| Source | What was ingested | Count / range |
|---|---|---|
| Session transcript `.../e0430754-5639-4194-91e2-3172eb96863c/.system_generated/logs/transcript.jsonl` | Full line scan for 2026-12-22 10:22Z → 2026-12-25 11:47Z; all assistant prose replies, all user inputs, all checkpoints; direct read of L84936–L85248 | 85,282 lines on disk; **6,712 entries extracted from 10:22Z** (L78224–L84935); **5,714 entries inside the true 16:22Z–17:45Z window**; 75 user inputs in window; 260 non-empty assistant prose replies; 36 checkpoints; 627 entries with `truncated_fields` (full text pulled from `transcript_full.jsonl` where used) |
| `transcript_full.jsonl` | Full untruncated content for lines flagged by `truncated_fields` and for all post-84935 lines | 85,282 lines |
| `cartography/PI_INBOX.jsonl` | All Dec 22–25 records | 74 records L280–L353 (LPI-280 … LPI-346); includes `LPI-327` ×3 |
| `cartography/PI_IDEAS_LEDGER.md` | LPI-294…LPI-335f (L1945–L2233) + live LPI-346 (L2235–L2242) | 53 `###` entries in range |
| `cartography/EXPERIMENTATION_QUEUE.md` | Dec 22–25 rows `EXP-Q-LPI294`…`EXP-Q-LPI345` + CrystalSpec Phase-0/1 | open rows at L45, L385, L390, L405 |
| `cartography/frontier_portals.md` | Portals 793–807 (L6658–L6763) | last sections of the 2.16 MB file |
| `cartography/UNLOCK_FRONTIER.md` | Full check for Dec 22–25 content | **0 entries**: last entry L1373–1376 is `LPI-125` Wave-4 U-2 dated 2026-12-17 |
| `verification/AUDIT_LOG.md` | Dec 22–25 range | L10909–L11050 |
| `cartography/KAIZEN_CHANGELOG.md`, `COMPUTE_CREDITS.md`, `UPSTREAM_PR_QUEUE.md`, `claim_ledger.sqlite` | Dec 22–25 tails | cycles 126–136, delta-9..12, LPI-346 |
| Scratch / portal trees | `sprint_dec24/`, `overnight_wave_dec24/`, `portal_sweep_dec23{, _b, _c}/`, `lpi296/297/298/302/303`, `strike_a/b/c1/c2`, `portals/` | 39 portals / workstreams scored |

Six parallel sub-audits (math portals; ML/agent/hardware portals; model/architecture work; cartography ledgers; transcript mining; overnight/sprint strikes) wrote evidence tables to `/tmp/opencode/notes/sub1..sub6*.md`; every item below was cross-checked against the primary file on disk before being included.

### 0.2 Machine-readable counts (same numbers as `LOST_VALUE_INVENTORY.json`)

| Counter | Total |
|---|---:|
| Lost / forgotten / dropped / pending items (`lost_items`) | **45** |
| — `UNSHIPPED_MECHANISM` | 11 |
| — `UNRUN_EXPERIMENT` | 9 |
| — `OPEN_CHECK` | 10 |
| — `PORTAL_NUGGET` | 6 |
| — `DORMANT_TOOL` | 2 |
| — `UNFIXED_BUG` | 2 |
| — `LEDGER_GAP` | 2 |
| — `IN_FLIGHT_AT_CUTOFF` | 2 |
| — `EXTERNAL_PENDING` | 1 |
| Portals / workstreams scored (`portals`) | **39** |
| — `FULLY_EXTRACTED` | 7 |
| — `PARTIALLY_EXTRACTED` | 25 |
| — `SKIMMED_OR_DORMANT` | 7 |
| Cross-pillar bare-operator collisions (`collisions`) | **13** |
| Top-10 ranked recovery / breakthrough strikes | **10** |
| PI_INBOX Dec 22–25 IDs absent from `PI_IDEAS_LEDGER.md` | **10** (LPI-339, 339b, 340, 341, 341b, 342, 343, 343b, 344, 345) |
| Dec 22–25 transcript USER_INPUTs (in true window) | 75 (88 from the 10:22Z lead-in) |

### 0.3 Timezone and cutoff honesty

Transcript timestamps are UTC; the filesystem and brief times are local (UTC-6). The extraction from `transcript.jsonl` began at 10:22Z, a 6-hour lead-in before the true boundary 16:22Z; that lead-in overlaps the previous sweep's close and was used only to read the final LPI-294/manuscript wave and the 10:52Z blog pivot. The transcript continued past the 11:45 local cutoff to L85248 (`2026-12-25T17:47:32Z`); those tail lines were read directly and are used only to complete statuses of items already in flight. `LPI-344`, `LPI-345` and `LPI-346` were all created at 11:36–11:41 local, within the window.

---

## 1. PART 1 — Lost / forgotten / dropped high-value findings & formulae

Each entry has an ID used identically in `LOST_VALUE_INVENTORY.json`, exact `file:line` evidence, the verbatim quote/equation, why it was lost, the recovery action and the falsifiable kill gate. Status reflects the state at the 11:45 local cutoff.

### 1.1 Weight-space training and interpretability tooling (highest-value dormancy)

#### LV-01 — Quantized-proxy functional-slice harvesting (`LPI-333b`) stopped at the CPU proof; no training pipeline, no `KG-333-P1` run

- **Evidence (verbatim):**
  - `scratch/sprint_dec24/LPI333_WEIGHT_TRAIN_NEON.md:5`: “Quantized-Proxy Functional Slice Harvesting (`LPI-333b`, Raz's Breakthrough): **EMPIRICALLY CONFIRMED (`KG-333b` PASS ON REAL `Qwen2.5-1.5B`!)**.”
  - `LPI333_WEIGHT_TRAIN_NEON.md:80`: W4 proxy vs FP16 active-support overlap `Jacc / Rec / Cos = 0.7976 / 88.7% / +0.9954` (differential `S(Code \ Prose)` `0.6894 / 81.6% / +0.9751`, `10.3x` > magnitude `0.0671`).
  - `LPI333_WEIGHT_TRAIN_NEON.md:83-84`:
    - `FP16 Causal Ablation S(Code \ Prose)`: `Code dNLL / Prose dNLL / Spec = +4.496 / +0.104 / 43.19x` (Oracle `+4.672 / -0.0002`).
    - `Harvest 10% FP16 into Q2_bulk (Code PPL, KL cut vs 213.07)`: **`35.83` (`+63.8%` KL cut)** (Oracle `36.34`, `+62.0%`); magnitude slice `156.73` (`+10.1%`), random `172.57` (`+9.5%`).
  - `LPI333_WEIGHT_TRAIN_NEON.md:96-98` (the unrun gate, verbatim):
    > “`$0` Local Phase-1 Kill Gate (`KG-333-P1`, Plug Into `transverse-interp` & `CrystalSpec` Edge/Q2): 1. Cross-Scale Giant-Slice Distillation (`Gemma-4-E4B 15 GB` -> `E2B 9.6 GB` or `31B-W4` proxy -> `Qwen3-4B` student): Harvest ONLY the `5%` modular functional slice `S_W4(T_1 \ T_2)` in BF16 via byte-range shard read, compute single-shard sliced MLP/head outputs on `T_1`, and distill into a LoRA/student adapter. **PASS:** beats matched-byte random/magnitude slices by `>= 20%` held-out `T_1` NLL reduction (`Holm p < 0.01`, `0` regression on `T_2` `> 1%`).”
  - `LPI333_WEIGHT_TRAIN_NEON.md:98`: “2. ... **PASS:** cuts `Q2` 0-shot C4 PPL `>= 35%` (`40.57 -> <= 26.4`) at `<= 1.08x` wall! **KILL:** drop if `< 15%` PPL cut or `> 1.15x` wall.”
- **Why lost:** `EXPERIMENTATION_QUEUE.md:54-55` closes `EXP-Q-LPI333-WEIGHT-TRANSFER` as `STAGE1_DONE` at 20:18Z Dec 24 and the $129.19 budget was redirected to CrystalSpec. `lpi333_stage1_probe/` has only `probe.py`, `cache_check.py`, logs and `SHA256SUMS` — no training output. No repo PR exists.
- **Recovery action:** run `KG-333-P1` on locally cached `Qwen2.5-1.5B`/`Gemma4` pairs; connect the dormant `weight_group_v1` store (LV-07) as the slice mask; publish a minimal student-distillation study.
- **Kill gate:** as quoted above (`>=20%` held-out NLL reduction vs matched random/magnitude slices, Holm `p<0.01`, `<=1%` regression on `T_2`; Q2 precision harvest `>=35%` C4 PPL cut at `<=1.08x`).
- **Compute tier:** CPU exact-Q + RTX 3080 $0.

#### LV-07 — Interp-Suite v2 saved weight groups (`weight_group_v1`), 3D landmark pins, lab notebook, atlas export and token/s pacing limiter built, verified, and dormant since 2026-12-23 06:53

- **Evidence (verbatim):**
  - `scratch/lpi303_interp_suite/RECEIPT_GROUPS_BE.md:3`: “**Verdict: PASS** | **Date:** 2026-12-23”; L17: “All 9 `/api/groups*` routes PASS: `GET /api/groups` (+`?model_id`), `POST /api/groups`, `GET/PATCH/DELETE /api/groups/<id>`, `POST /api/groups/<id>/notes`, `PATCH/DELETE /api/groups/<id>/notes/<note_id>`, `GET /api/groups/export?format=json|md`”; L21: “Fingerprint invariant (order-independent + dedup) PASS”.
  - `scratch/lpi303_interp_suite/PROTOCOL_V2.md:13`: “**Token-per-Second Speed Limiter** (`0.2`, `0.5`, `1`, `2`, `5`, `10`, `MAX` tok/s + optional `ms/layer` slow-mo `0..250ms`), adjustable **live mid-generation**.”
  - `transcript.jsonl:79971` (user, 2026-12-23T05:50:13Z): “im closing the interp-interface dashboard for now. when the work is done, dont bring it back up right away. let the session stop so i can restart the machine and we can use the gpu.”
  - Last wrap-up `transcript.jsonl:80102` (06:53:28Z, 2026-12-23): `98/98` offline checks, live PyTorch E2E `60/60`, saved groups, landmark pins, lab notebook and atlas export all PASS.
  - Note: the string “TPS throttle” does not exist on disk; the implemented mechanism is the `tok_per_sec` pacing limiter (`live_interp_server.py:794-999`), default `2.0`, clamp `[0.05, 200.0]` (`:452-462`), with `ms_per_layer` clamp `0..1000` (`:465`) vs protocol's advertised `0..250`.
- **Why lost:** the dashboard was closed by the PI at 05:50Z and never reopened; no later message references it. It was not wired to `LPI-333b` or to the planned training-interface despite the explicit “phase-agnostic Training-Interface-ready `hook_program_v1`” design (`PROTOCOL_V2.md:28-29`, `phase: "inference"` only).
- **Recovery action:** expose a headless CLI over `weight_groups.py` + `hook_engine.py` and feed saved groups directly into the `LPI-333b` slice harvester and training-interface experiments.
- **Kill gate:** `weight_group_v1` fingerprint must reproduce exact sorted `node_ids` across sessions (order-independent SHA-256) and replay the same hook op with `0.0` forward parity before any training use; fail if node_ids drift or group replay is not exact.
- **Compute tier:** CPU exact-Q / RTX 3080 $0.

#### LV-08 — Training-process manipulation dashboard (PI “later explore”) never built

- **Evidence:** `transcript.jsonl:79842` (user, 2026-12-23T04:58:12Z): “i do also want to later explore a similar dashboard that allows for similarly granular manipulation over the training process, so if theres anything relevant for that which comes up during this we can port it over, but we will mostly get to that work later, after we get a good feel for this first step.”
- **Why lost:** only the inference/weight dashboard was built; `hook_program_v1` has `"phase": "inference"` only (`PROTOCOL_V2.md:28-29`) and no backward/optimizer implementation. No later mention in the transcript.
- **Recovery action / kill gate:** implement the planned `backward_grad`/`optimizer_step` phases in `hook_engine.py`; require bit-identical forward output and zero weight-on-disk mutation; fail if forward parity != 0.
- **Compute tier:** CPU exact-Q / RTX 3080 $0.

### 1.2 Formal mathematics / Lean / certificates

#### LV-34 — `PI_IDEAS_LEDGER.md` is missing 10 Dec 24–25 IDs (LPI-339…LPI-345); `UNLOCK_FRONTIER.md` has zero Dec 22–25 entries

- **Evidence:**
  - Direct comparison of `cartography/PI_INBOX.jsonl` L343–L352 vs `cartography/PI_IDEAS_LEDGER.md`: **missing** `LPI-339`, `LPI-339b`, `LPI-340`, `LPI-341`, `LPI-341b`, `LPI-342`, `LPI-343`, `LPI-343b`, `LPI-344`, `LPI-345`. `LPI-346` was backfilled live at 11:54 local (`PI_IDEAS_LEDGER.md:2235-2242`).
  - `LPI-315` appears nowhere in either file.
  - `cartography/UNLOCK_FRONTIER.md:1373-1376` last entry is `LPI-125` Wave-4 `U-2` dated `2026-12-17`; `grep -c 'LPI-29[4-9]\|LPI-3[0-4][0-9]'` = 0.
  - `cartography/EXPERIMENTATION_QUEUE.md:385` `EXP-Q-LPI307-FOLLOWUPS` = **OPEN**; `:390` `EXP-Q-LPI313` = **OPEN**; `:405` `EXP-Q-CRYSTALSPEC-PHASE1` = **QUEUED / BLOCKED_ON_PATCH**.
  - Status divergence: `PI_INBOX` has `ALIVE`/`OPEN` for many IDs that `PI_IDEAS_LEDGER` lists as `SHIPPED`/`VERIFIED`/`DONE` (LPI-294, 297–307, 310, 328, 330–333, 335–338, 335f, 339–343b). `LPI-327` appears three times in `PI_INBOX` (L318, L321, L327) with different kinds/status.
- **Why lost:** overnight shipping outpaced the mechanical ledger sync; `KAIZEN_CHANGELOG.md` stops at `kaizen-delta-12` (L3641) yet refers to `kaizen-delta-19` (L3650). The `kaizen_delta_14/15/16/17/18/19` and 10 `opus56_*_lean/` dirs are not ledgers.
- **Recovery action:** backfill ledger rows for LPI-339…LPI-345 and the unlogged Lean dirs; add a mechanical check that fails on any PI_INBOX ID absent from the ledger.
- **Kill gate:** zero missing IDs (`missing == 0`) under a mechanical diff; any missing row fails the gate.
- **Compute tier:** CPU exact-Q.

#### LV-42 — Claims-lock transitive-definition digest is only an open PR (`aletheia#172`); `con-leche --compare` can exit 0 with nothing compared

- **Evidence:** `scratch/overnight_wave_dec24/wave1e_math_closure/SUMMARY_WAVE1E.md:6-7`: “claims-lock: gap confirmed on PR #171's code, prototype closes it. 15 cases. Edits to helpers, instances and notation in a dependency pass the text lock; the digest lock and con-leche both refuse them. con-leche --compare exits 0 with nothing compared if the challenge has real proofs, so the wrapper checks each claim by name. Kernel replay is still required.”
  - Shipped to `Foundation-0/aletheia#172` (`SUMMARY_PR_SHIP.md:7`: “OPEN, MERGEABLE. Off main, new files only, independent of #171”).
- **Why lost:** prototype was not merged into the main claims-lock flow; #172 and #171 both remain open.
- **Recovery action:** merge #172, enforce per-claim name checks, add kernel replay.
- **Kill gate:** helper/instance/notation edits in a dependency must be refused by both digest lock and `con-leche`; `con-leche --compare` must compare every named claim, not exit early.

#### LV-41 / LV-13 / LV-05 — Wave 1E and Wave 1A formal work: shipped late with caveats and open tests

- **Corrections to early notes (important):**
  - `CollatzExcursion.lean` **was** shipped in `Foundation-0/quotient-lp-bounds#20` (OPEN, MERGEABLE, stacked on #19) — not unshipped: `overnight_wave_dec24/wave1_pr_ship/SUMMARY_PR_SHIP.md:3` and `:7` (“#20: `lake build` OK, `lake env leanchecker --fresh ExcursionDeficit.CollatzExcursion` OK (under flock), no sorry; Python verifier passes in `-I -B`, `-I -O -B`, `-I -B -W error`, identical output (sha256 `b5f02235...6fa1f`), 0 bare asserts.”). The earlier `SUMMARY_WAVE1E.md:1` line “Nothing was committed, pushed or posted” was true when written but superseded by the later ship wave.
  - `claims_lock_proto` **was** shipped as `aletheia#172` (still open).
  - `Tighter.lean` **was** shipped in `Foundation-0/math0#320`, but **not rebuilt** at ship time: `SUMMARY_PR_SHIP.md:12`: “`Tighter.lean` (#320) was NOT rebuilt: the upstream Lean package and Mathlib are not available locally. The PR says it is previously verified, not freshly verified.”
  - `MLC` and `Hilbert 16` from Wave 1E remain open (`MLC_AUDIT_DELTA_AND_HILBERT16_SURVEY.md:30-34`); the delta did not close the two current-version analytic checks because it covered older versions.
- **Verbatim mathematical content:**
  - `SUMMARY_WAVE1E.md:2-4`: “Collatz: proved, with the brief corrected. L27's run of 1s is exactly the `L=infinity` case of the PR #19 excursion program. ... Sharp threshold: a potential exists iff `L <= 1`, for every `2^k`. Every `L >= 2` fails on the 3-edge cycle `-5, -7, -10` (ratio `9/8`). ... Repair: `>= R` even steps after each run, iff `3^L < 2^(L+R)`.”
  - `MLC_AUDIT_DELTA_AND_HILBERT16_SURVEY.md:30-34`: “Our verdict is unchanged: likely sound, unverified preprint.” “Still open”: the two analytic checks; Hilbert 16 “static survey only, not replayed. H(2)=4; 5,839 files; 3 sorry, all challenge placeholders.”
- **Commits/caveats:** `wave1a` matrix-completion Lean extension reduced the constant from `C = 2^43` to `383897395288` with `C' = 4C` (`SUMMARY_WAVE1A.md:2`); `Tighter.lean` exists at `overnight_wave_dec24/wave1a_math_agentfound/verification/Tighter.lean` (20,459 B) and needs a fresh rebuild.
- **Recovery action:** rebuild `Tighter.lean` with Mathlib; run the three Wave-1A Agent Foundations tests (`SUMMARY_WAVE1A.md:11-13`); finish the two MLC analytic checks.
- **Kill gates:** Lean `rc=0` with `0 sorry`; exact Wave-2 test counts (`196` rank-one recover, `34` strict certificate; line `1/45`, ring `0`, mixed field `9/128`; pooling loses `484/1,093` returns); MLC verdict upgrades from `LIKELY_SOUND` to `HARD_VERIFIED` only if both estimates pass.

#### LV-22 — MLC two provisional estimates and `glazer/mlc-audit` version diff remain open

- **Evidence (verbatim):** `scratch/portal_sweep_dec23_b/SUMMARY_MLC_WHY_PEEL_ASTRA.md:22-26`:
  > “The two provisional rows depend on analytic estimates that I have not independently reproduced in full. **Two checks before relying on the result** 1. Reproduce continuous passage through critical visits with uniform errors, `25559521` Lemmas 20.2, 20.6 and Prop 21.3, 6107–6144, 6385–6394, 6675–6688. 2. Reproduce the near-identity limit as periods vary, `25559519` Lemma 10.2 and Prop 10.3, 1708–1788, 1988–2054.”
- `EXPERIMENTATION_QUEUE.md:385`: “Remaining: 2 MLC analytic checks (`25559521` L20.2/20.6/P21.3, `25559519` L10.2/P10.3; diff `glazer/mlc-audit` T v2->v3, P v3->v4 first).”
- **Why lost:** the queue row stayed OPEN and the sprint pivoted to ML on Dec 24.
- **Recovery action / kill gate:** independent reproduction by Astra 6.3 + Opus 5.6; verdict stays `LIKELY_SOUND` until both pass (`3 VERIFIED_STEP`, `2 PLAUSIBLE_NEEDS_CHECK` in `SUMMARY_MLC_WHY_PEEL_ASTRA.md:4-8`).

#### LV-23 — Hexagon `L(28)` minimality and density limit: computational / hand proof only

- **Evidence:** `scratch/strike_c1_hexagon_l28/STRIKE_C1_REPORT.md:106`: “**Not formalized:** minimality of H, Lemma 5.2, the density limit in Thm 3.1, and Thm 4.2.” And `:18`: “That nothing smaller works rests on our program, not on a formal proof.”
- All four claims were independently verified, with `L(28) = 14,189,300,403,201` confirmed by a 64 s C sieve over `886,831,275,200` groups and Lean 4.37.1 proofs for the algebraic parts (`SUMMARY.md:1-25`). Shipped in `Foundation-0/math0#318`.

#### LV-24 / LV-25 / LV-26 / LV-27 / LV-38 — Portal verification gaps (see Part 2 for full scorecard)

- `openai/math` docs 382–386: **never compiled** by us or any third party (`portal_sweep_dec23_c/PORTAL_EXCAVATION_DEC23_C.md:62`: “Not compiled by me or, to my knowledge, by any third party — **do not treat 382–386 as verified**.”). `242.md` consequence unformalized. 462 comparator configs unused as a regression corpus. `master_key_trio_lean`/`astra_hard_peel`/`opus_manuscript_peel` artifacts have no ship receipt.
- `diophantine-z-q` / `hilbert-16-quadratic`: not kernel-replayed. `portal_sweep_dec23_c/SOP27_WHY_PEEL_PORTALS_DEC23_C.md:26`: “Independent kernel replay of `diophantine-z-q` (37 GiB RAM class — NOT run on 31 GiB host!) and `plasma-ai/hilbert-16-quadratic` (H(2)=4, 5,839 files)”. `erdos-267` static only, review pending.
- `anthropics/crypto-notes`: 223 notes, 15 deep-read, 4 strike-tested. `portal_sweep_dec23/PORTAL_CRYPTO_NOTES.md:154`: “no note's Lean proofs were compiled or replayed in this sweep (that is the N0 kill gate, not a completed step).” `tools/` verification swarm only partially ported (claims.lock done; dual-kernel replay, definition mutation, mutation testing, Aeneas, ct not).
- `LPI-298`: 145 new unportalled solves (21 P0 / 49 P1 / 75 P2); “Top 3 Portals to Excavate Next” (Vojta height/GCD pair, Kalai `3^d`) never excavated; `RECEIPT_LPI298_SWEEP.md:12`: “Web fetches this pass: 0”.

#### LV-28 — `eim1_pure_math`: open problems and unverified cited figures

- **Evidence:** `scratch/sprint_dec24/eim1_pure_math_opus56/PROOFS_AND_BOUNDS.md:393-407`:
  > “5. **Audited figures.** ... The value `2289/346` for SW, the "100/100 permutations" and the `20.13%` dividend need the raw matrix, which the specification does not contain, so they are **not** verified here.”
  > “6. **Open here.** (a) A unimodality theorem for SW. (b) The sharp Gini curve between the attained points of (6). (c) The exact global ratio when `W>8`, `W/gcd(W,k)>8` and `ϱ>min(T,C,W)`; there Theorem 4.3 is an upper bound only.”
- Shipped to `Foundation-0/math0#325` with 13 Lean 4.37.1 theorems + 188,445 exact checks. The open items were not later closed.

### 1.3 EIM-1, Daughter and the binary temporal register

#### LV-02 / LV-03 / LV-04 — Promoted EIM-1 operators never folded into a real model or serving

- **Evidence (verbatim):**
  - `scratch/sprint_dec24/DAUGHTER_SITE_FORENSICS.md:15-21` (7 mechanisms, 5 new):
    - Mechanism 1 `A4_ptr_postblock_shift` (**PROMOTE**): `ind 5.000` (NLL `0.0029` vs `0.0433`, **15× lower**), `ext2x 5.000` (`0.0060` vs `0.1307`, **22× lower**), `rare 4.358`, `null NLL 2.9991` (`+0.0062` vs `+0.0276`).
    - Mechanism 3 `LogPower-Pos` (**PROMOTE** on pointer + 1 local head; MODIFY global head): `b_h(d) = c_h - alpha_h * ln(2 if d==0 else d)`; `code_ambig_recency` jumps from `3.645` to `4.9688 / 5.000` (NLL `0.1795 -> 0.0174`, **10.3× lower**); weights: `position.0` `0, 2.5`; `position.1` `0, 0.7`; `position.2/ptr` `+0.7, 0.45` (`max_err <= 9.54e-7`).
    - Mechanism 4 factored embedding `W_word + W_meaning @ D` (**MODIFY -> PROMOTE**): `A11_crystalspec_optimal` hits **#1 across all 12 arms on rare** (`tau=4.4792`, `first_acc=86.98%`, `NLL=0.1117`, **-56.9% vs A0_std**) and #1 on `fresh_rule` (`0.0149`); `0.000%` decode params/FLOPs if `E_0`-bridge folded offline.
  - `scratch/sprint_dec24/EIM1_PORTAL_EXCAVATION.md:148`: “**Explicitly `PENDING` (Stage-2 Silicon):** Real wall-clock GPU `tok/s` and `J/tok` gains of `TBR-8` async multi-stream serving, `VarnSpec` asymmetric speculative trees, and `HalfShift-Pointer-KV` 1-layer drafters on real `Qwen3-4B` checkpoints remain empirical Stage-2 tests gated by the falsifiers in §4.1.”
  - `EIM1_PORTAL_EXCAVATION.md:113`: “**Stage-2 Falsifier:** Train matched 1-layer `W4` drafters (standard attention vs `HalfShift-Pointer-KV`, identical param budget and `65M`-token `Qwen3-4B` distill budget). Kill if mean draft acceptance `tau` ... fails to beat standard 1-layer drafter by `>= +0.15` tok/cycle (Holm `p < 0.01`).”
  - `scratch/sprint_dec24/LPI335_EIM1_ADVERSARIAL_ASTRA.md:14`: “The wall-clock and model-quality gates remain open.” Table also KILLs `VarnSpec` root (`0/16` wins vs probability-greedy) and `Syndrome-Mux` free multiplexing; PROMOTEs Daughter `HalfShift-Pointer-KV` with `100%` 2-hop induction accuracy and `+0.436` tok/cycle.
  - `scratch/sprint_dec24/LPI335B_MULTISCALE_BINARY_RASTER.md:5-10,164`: `WBR-8` saves `40.31%` at `p=10%` (`30/30` vs `Null-R`), 8-token XOR AUC `0.9977`, `TWCR-v1 146.63 B/tok` (`53.47x`); next gate: long-context `8K-32K` PPL check. `SOP-28` exact OR-mipmap next step.
  - `EIM1_PORTAL_EXCAVATION.md:138` `U-1` (HalfShift-Pointer-KV in 1-layer W4 drafter) was never run in-window; the later CrystalSpec v7 work used MTP-4 instead.
- **Why lost:** Stage-1 exact-Q proofs were strong, but the sprint moved to CrystalSpec v7/Dory; only `math0#325`/`#326` (pure math + blog) shipped. No code in `CrystalSpec`, `weft`, or `kernels` implements `A4`, `LogPower-Pos`, `A11`, `WBR-8`, `TWCR-v1` or `TBR-8`.
- **Recovery action:** fold `A4`+`LogPower-Pos`+`A11` into the next drafter and run the already-specified matched 1-layer ablation; add `TWCR-v1` wire protocol to `transverse-interp`; test `TBR-8` async batching with a real serving trace.
- **Kill gate:** drafter `tau` gain `< +0.15` tok/cycle kills `HalfShift-Pointer-KV`; OR-mipmap online skipped mass `< 26.6%` or missed mass `> 3%` kills; `TBR-8` must cut `M=16` GPU waves `>= 4x` vs lockstep and have `0` FIFO drops.
- **Compute tier:** CPU exact-Q → RTX 3080 $0.

#### LV-39 / LV-36 — PI judged the EIM-1 `math0` writeup under-covered the mathematics; Peer 12-24 extraction also incomplete; `LPI-344`/`LPI-345` were OPEN at cutoff

- **Evidence:**
  - `transcript.jsonl:85136` (user, 11:35 local): “two things i feel like we didnt get the full value out of are for math, the eim-1 patterns and formulae from them because when i was reading the writeup you had made for the math0 site it barely covered the brilliance of all the contained mathematical patterns. ... i dont think we extracted the full value there either so we should give it the same treatment as eim-1”.
  - `transcript.jsonl:85197` (11:44 local): “the raw vision pass on Peer `12-24` already caught **38 unextracted items**”.
  - `cartography/PI_INBOX.jsonl:351-352`: `LPI-344` and `LPI-345` status `OPEN`, ts `2026-12-25T17:36:00Z`.
  - `scratch/sprint_dec24/retro_peer1224/PEER1224_MECHANISMS_INVENTORY.json`: `status_counts = {"BUILT_AND_VERIFIED": 10, "PARTIALLY_USED_WATERED_DOWN": 25, "COMPLETELY_UNEXTRACTED_OR_DROPPED": 39}`, `total_mechanisms = 74`. Examples of dropped mechanisms: `P03` “1x→4x zero-drift length extrapolation (+0.0008 bpb)”, `P04` “True contracting attractor K=6→8 λ_L=-0.183, 88.2% kick recovery”, `P07` “+73% linear readout R² (0.316)”, `M04` “Depth extrapolation past K_train (K=8→12 63.5%, K=16 bounded 60.2%, 145× step decay)”, `V01` “Muon × SU(2) outlier-suppression interaction”, `V02` “4x NTK-aware RoPE extrapolation control”, `V09` “Genuine negative 4× length drift (-0.0331 bpb) on TinyStories”, `V10` “K=6→8→12→16 test-time depth extrapolation wall (9.40→17.02 PPL)”.
  - `retro_peer1224/RAW_IMAGES_HIGHRES_FORENSIC_TRANSCRIPT.md:5-14`: “more/1.jpeg and more/2.png were 100% absent from LPI-341 excavation ... 6 pixel-level & exact-arithmetic recoveries missed even by PEER_IMAGES_VERBATIM.md ... 32 distinct unextracted mechanisms/controls/equations (M1–M32, 38 total items)”. Example recoveries: `silc.png` Muon doubles activation outliers (`S_act 22.94 -> 47.98`, `2.09×`) and W8A8 degradation (`+0.0148 -> +0.0304`, `2.05×`) on StandardGPT, but on `M3 SU(2)+Glial` leaves `S_act = 2.62` identical while tightening 4× drift `3.5×` (`+0.0028 -> +0.0008`); `more/1.jpeg`: `1,282 − 1,266 = 16 = C` proves one learnable precession scalar per spinor channel, and `771` vs `1,266` diff `511 = 2C² − 1` proves 512 learned neighbor params replaced by one scalar `g_0`.
- **Why lost:** summary-of-summary compression; PI flagged it at 11:35 local; sibling retro audits were still running.
- **Recovery action:** complete `LPI-344`/`LPI-345`, then apply the lossless coverage gate (`SILENTLY_DROPPED == 0`) from `LPI-346`.
- **Compute tier:** CPU exact-Q.

#### LV-43 — PRs still unmerged / awaiting human review at cutoff (not lost math, but pending value)

- **Evidence:** `kaizen_delta_15/FINDINGS.md:11-16` lists GREEN CI / `BLOCKED: REVIEW_REQUIRED` for `math0 #328..#334`, `weft #540`; `math0 #327` merged; `#335` CLEAN stacked on `#331`; merge order `#331` before `#335`. The last assistant log at 11:44 (`transcript.jsonl:85197`) says `LPI-346` routing work is in progress. `nrdxp/grounding-necessity#1` is an issue only (see LV-26).
- **Recovery action:** human review/merge in dependency order; no science is missing from these PRs.

### 1.4 Inference, GPU, quantization and hardware MCP

#### LV-05 / LV-40 — Diffusion convergence PR ships verifiers + blueprint only; no model implementation

- **Evidence:** `scratch/sprint_dec24/SUMMARY_LPI327_DIFFUSION_CONVERGENCE.md:3-12`: verdict **PARTIAL / SHARP SEPARATION**; survivors `32761/20736`, `136/136`, `1/2`, `D7 TV=1/2`, Layer-0 `0.0` drift; 11/11 semantic faults caught. `DIFFUSION_CONVERGENCE_LPI327_REPORT.md:5`: “Keep the Gaussian Schur certificate. Reject automatic shared routing, exact layerwise cache reuse and a universal late-budget rule. ... **The sparse versus cuBLAS crossover is empirically unidentified.**” `SUMMARY_LPI327_DIFFUSION_CONVERGENCE.md:11`: “Hardware Porting Blocker: `sm_86` crossover is unidentified (`896/64=14` mod-4 packing blocker; shape ridges `131..154` / `K,V` unreachable)”.
- **Unimplemented upgrade (verbatim):** “(1) exact Layer-0 pre-attention cache (`0.0` drift); (2) replace `pact_sites()`'s positional `gap=8..1` heuristic (`run_open_dcoder.py:126-153`) with a `65x65` sequential Woodbury-Schur downdate selector on open-slot hidden-state Gram/correlation `C` (`<20 us` CPU); (3) add `2x2` off-diagonal witness to `H:F3` tightening loop.” (shipped as `Moissanite-Labs/diffusion#10`, commit `ee165780e4e4`, `SUMMARY_DIFFUSION_PR.md`).

#### LV-06 / LV-40 — Neutrino-2 transfer blueprint U-3..U-5 and KG-337A..D never executed

- **Evidence:** `scratch/sprint_dec24/NEUTRINO2_COLLIDER_EXCAVATION.md:170-180` defines four kill gates; e.g. `KG-337A`: “PASS iff (i) R4 3-mode CPU/local parity max diff `<= 1e-3` vs `TritonW4Linear` across `B in {1, 2, 4, 8}`, (ii) `0` Python dispatch calls per layer during graphed `B=1` decode on local RTX 3080, (iii) local `sm_86` `B=1` W4 tok/s strictly beats BF16 by `>= 1.50×`”. `KG-337C`: “PROMOTE iff `S220` `k2v2` matches or beats uncentered `k3v2` PPL (`<= 1.01×`) at `>= 15%` smaller KV footprint.” The report also logs an upstream bug: `server.py:591-624` silently corrupts truncated tool JSON (`finish_reason="tool_calls"` with wrong integer) in `fermion-research 0.3.30`.
- **Why lost:** only U-1/U-2 were folded into Dory; U-3..U-5 remained a written plan.

#### LV-21 — `riemannzeta.fun` submission still queued; higher `mk1 1 3` candidate unproved; no acceptance record

- **Evidence:** `scratch/strike_b_zeta_delsarte/SUMMARY_TRACK1_SUBMIT.md:3-6`: candidate `1821503/1864813` (`97.6775151181%`) vs prior `130144/133253` (`97.6668442737%`), gain `26516187/248491926689`, job `68f64105-603b-4111-80db-38000b9f50b9` **queued**; `wave3_wrap_ship/SUMMARY_WAVE3_4_SHIP.md` says queue position 2; no later status. `STRIKE_B_REPORT.md:153`: `mk1 1 3` gives `4061265542324/4157771773255` (`97.6788954230%`) but “The marked mixed terms still require analytic verification in Lean.” `Foundation-0/math0#319` OPEN. Last assistant mention of zeta status is `transcript.jsonl:81507` (Dec 24 06:23Z): still queued.
- **Unshipped exact identity from Strike B:** `\frac{1821503}{1864813}-B_4(t)=\frac{1864813}{21772800}(t-\frac{3329760}{1864813})^2` (STRIKE_B_REPORT.md:141-145); weights `(-741600,-689295,0,104055)/1864813`.

#### LV-32 / LV-33 — Shipped Dory and host-guard defects still open

- **Evidence (verbatim):**
  - `scratch/sprint_dec24/DORY2_STAGE1B_REPORT.md:103`: “**Systems Discovery — `relu2_compact_kernel` Warp-`atomicAdd` Nondeterminism on `margin == 0.000` Ties (`task-219`):** Running identical `M=1` `k=4` twice (`run1` vs `run2`) produced `0/64` mismatches on `math`, but `45/64` on `code` (first flip at idx `18`), `32/64` on `prose` (idx `14`), and `7/64` on `chat` (idx `57`) due to warp-`atomicAdd` summation order permuting by 1 BF16 ULP on exact `margin == 0.000` ties.”
  - `DORY_STAGE1B_HF_PUBLISH_RECEIPT.md:8-9`: “MTP-4 with suffix lookup had 41/192 greedy mismatches on repeatable prompts. Each of the other three variants had 0/192.” “After an 8K prefix, shared last-loop caching changed 67/1,024 top predictions. Both cache modes recovered 2/2 passkeys. Fixed conditioning across loops four to eight gave a Lyapunov exponent of -0.0493, versus +0.33993 with rescaled conditioning.”
  - `kaizen_delta_14/FINDINGS.md:11`: “`dory2_stage1b_kit` receipt drift: `stage1b_train.py:354` ... changed loss to `0.45*sft+0.20*kd+0.35*mtp+0.15*aux+0.02*l_align+0.05*l_k5` (sum `1.17` / `1.22` w/ `run_k5=True`), leaving `DORY2_STAGE1B_PREFLIGHT_RECEIPT.md:59` (`0.50/0.175/0.175/0.15`) stale.”
  - `kaizen_delta_16/FINDINGS.md:16-19`: “`scripts/host_resource_guard.py` concurrency & fault-detection gaps: Line `69` gives `"lean"` `max_slots=2` with `default_skip_proc_scan=True` and **no mutual exclusion against `heavy` (GPU)**; line `452` `_GPU_RESET_SIGNAL_RE` lacks `0x62`/`GCx pre-requisite`/`Xid 119` kernel-log checks, and neither `leanchecker` nor `lake` appears in the guard.”
  - `transcript.jsonl:82408`: “`ngspice` is not installed on this host yet, so the `mpai17/ankhdjet#1` transistor corner replay would need `ngspice`/PDK installed first.”
- **Recovery action:** fixed-order reduction (already drafted in `wave2_prep/lop3_mu4_prep/lop3_mu4_kernel.cu`, described as “Stable sparse compaction and fixed-order FP32 FMA target the PR #43 tie flip”), re-run the 41/192 prompt, reconcile preflight receipt, patch host guard.
- **Kill gate:** repeated M=1 k=4 runs must give `0` mismatches across `math/code/prose/chat`; emit `min_t |logit_1 - logit_2|` and require no flip when margin > 1 ULP; host guard must block a Lean build concurrent with a GPU job and detect injected `Xid 119`/`0x62`.
- **Compute tier:** RTX 3080 $0 / CPU exact-Q.

#### LV-31 / LV-40 — Passive-chip / Ankhdjet / live sensors: proxies only, no silicon / ngspice

- **Evidence:** `scratch/sprint_dec24/ankhdjet_mcp_prototype/ANKHDJET_PORTAL_AND_MCP_REPORT.md:52`: “We have not installed `ngspice` or `openroad` locally yet, so transistor-level corner checks remain unrun on our side.” `WRITEUP_HARDWARE_MCP_SENSORS_AND_ANKHDJET.md:47`: “The `76.78%` energy cut is also a capacitance proxy; measuring true row-decode and precharge cost requires replaying the compiled `.wmat` through `ngspice` across `tt/ss/ff` corners.” `brain_density_passive_mcp/BRAIN_DENSITY_PASSIVE_MCP_REPORT.md:24`: “**Evidence boundary.** Energy ranges above are sensitivity inputs. ... Never multiply the five effects into a brain speedup.” `:57`: “No matched GPU package area is assumed. Sweeping `z` to `0.020` raises area to `39.596 mm²`. Layout and port sharing are unproven.”
- GPU V1–V5 all **FAIL overall** but real wins: V5 `3.0341x / 2.1909x / 1.9950x / 2.0357x` projection at `B=1/2/8/32`, `B=1 EDP 9.7812x`, `KG-325e-1 PASS` (`Normal PPL 19.948621`, `KL 0.089523`, Full W4 `17.942234`, Cool `21.917676`, `600/600` wins, Holm `6/601 = 0.009983361`), while `KG-325e-2` (+3.21944% > +1.5%), `KG-325e-3` (Cool 14.82799% < 15%, KL 0.0803801 > 0.001) FAIL (`SUMMARY_LPI325E_GPU_V5.md:3-15`). `PI_IDEAS_LEDGER.md:2095` keeps `LPI-324` ALIVE with “trained checkpoint perplexity vs shuffled null still pending.”
- **Kill gate:** real trained ternary checkpoint must beat dense W4 as locked in `KG-325e`/`KG-325c`; ngspice must confirm 6-bit error and 10 ns budget; fail if capacitance proxy overstates energy by >2×.
- **Compute tier:** RTX 3080 $0 / CPU exact-Q.

#### LV-41 / LV-20 — Other dormant tools and probes

- `braid_schur_eig` Stage-2 drop-in (`SUMMARY_SCHUR_EIG_BRAID.md:11`) has no PR receipt.
- `LPI-324b/325b` follow-ups `KG-331B` / `G6` H200 launch-overhead bound remain to verify (`PI_IDEAS_LEDGER.md` L2151).
- `wave2_prep/lop3_mu4` shadow timing gates fail at 1,024/65,536 (`LOP3_MU4_RTX3080_PR_RECEIPT.md` rows); per-step logits, speed and logging overhead unmeasured.
- `SHUTDOWN_HANG` persistent `rtd3` fix was applied at 11:28 local and not reboot-tested (`transcript.jsonl:85132`).

### 1.5 Unshipped mechanisms and unrun experiments from the Dec 23–25 waves

| ID | Item | Evidence (file:line + verbatim) | Why lost | Kill gate |
|---|---|---|---|---|
| LV-10 | Beyond-Layer-1 discrete tokenization `KG-ML-1..4`; 7–10× matched-FLOPs multiplier unverified | `overnight_wave_dec24/wave1c_ml_theory/SUMMARY_WAVE1C.md:14`: “Honesty: 7-10x multiplier N2 open (not reproduced)”; `DISCRETE_CHUNKING_BEYOND_L1_WHY_PEEL.md:33-35`: “Sec 7 'we will apply the LT model to generate the latents in a hierarchical manner' = left open by the authors.” | Wave 1C report only; no GPU strike or PR targets executed | `KG-ML-1`: >=0.02 BPB at matched FLOPs, misaligned null >=0.01 worse, <=7.5 GiB/45 min |
| LV-11 | Reward-seeking gate-vs-clip separation never shipped; `train-llm-from-scratch` `grpo.py` still SGQ4-vulnerable | `PRETRAIN_REWARD_CONTINUAL_WHY_PEEL.md:101-107`: “Clip is the inversion fix; gate is the structural fix; neither substitutes for the other.” `:220`: “grpo.py IS the Dr.GRPO raw operator A_i = r_i - rbar where our SGQ4 inversion fires; the repo has NO asymmetric-clip option.” `strike3_gpu_rechunk_rl/SUMMARY_STRIKE3.md:14`: “PR targets include Moissanite-Labs/silitok ... Foundation-0/quotient-lp-bounds ... Foundation-0/math0 ...”; no PR receipts found | KG-ML-2 passed 8/8 seeds but no shipping, no upstream patch | Gate cuts hack rate >=5× vs raw; clip-alone must NOT; if clip-alone suffices, separation falsified |
| LV-12 | Wave 1B `KG-WS-1/2/3/4` never finished; `KG-WS-3/4` never written | `wave1b_silicon_wsp/SUMMARY_WAVE1B.md:19`: “honest gap: KG-WS-3/KG-WS-4 were NOT written before the previous worker's timeout” | Overnight timeout | KG-WS-1 must charge packing cost and pass vote/ID equality; KG-WS-2 Lean parity proof |
| LV-14 | Peer ping-pong Top-3 next builds unshipped | `peer_pingpong/FINDINGS.md:12-15`: (1) RTX Stage-1 Track E/L `<=870s, <=2.5 GiB`; (2) math0 Lean study `studies/contracting-workspace-and-protected-memory/`; (3) SiliSense 4-bin shadow quadrature | Ping-pong ended at recommendation; only math0#339 ContractingMemory shipped (covers part) | Track E 0 misses; Track L >=5 pp OOD exit gain at <=1 pp ID drop, >=10% E2E over E0; quadrature >=5 pp @1% FPR |
| LV-15 | Peer's Othello 8×8 (`D_4 + Edax`) next experiment never run | `transcript.jsonl:84040`: “Next: causal O(1) Ewald vs sliding-window LoopedGPT + Othello 8x8 (D_4 + Edax oracle + SVD → C++20/NEON).” Grep `Edax` only in raw peer text/logs, no study | Not prioritized | Reproduce 77.5% vs Oracle(d1) at 1,282 params; kill if fails to beat ConvResNet 51.7% |
| LV-16 | Gemma 4 E4B/E2B, Inkling-2-Mini, Muse Glimmer audited only | `transcript.jsonl:83845`; `WAVE2_SCOUT_AND_TRACKER_RECEIPT.md:7-10`; `transcript.jsonl:84032`: “Mistral 5 Nano ... turned out to be 95B-A7B ... deprioritized” | Only Dory and Nanbeige run | Must fit <=8 GiB at 8K and beat Nanbeige 27.57 tok/s or quality at matched bits |
| LV-17 | CrystalSpinor-1 L6 N2 controls unrun | `crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_L6_SPLIT.md:16-18`: “HOLD N2 promotion until two closing controls pass: (i) 1,800-update / 10% min-LR check showing 3/3 seeds (incl. Seed 303) clear 90%+ T2 grokking; (ii) matched-ffn_spins=264 + clock_exit ablation” | Weft#549 shipped as N1 experimental | Both controls must pass for N2 |
| LV-18 | Nanbeige Dflash2 + LOP3 mu4 timing unmeasured | `WAVE2_PREP_RECEIPT.md:6`: “Per-step logits and GPU parity, speed and logging overhead remain unmeasured.” `NANBEIGE43_CPU_PREP_RECEIPT.md:9-10`: “Official Dflash2 cache contains config only.” | Weights missing, shadow synthetic | Dflash2 must beat 27.57 tok/s; shadow overhead <1% p95 and >=5 pp @1% FPR |
| LV-19 | `aletheia alg-sieve` Tier-4 C11 upgrades not landed | `lpi297_1337_solved_conjectures/ALG_SIEVE_FIELD_TEST_REPORT.md:176-179`; `PI_IDEAS_LEDGER.md:1964`: “Caught `C_7` cubic miss ... `int128` fatal overflow (`alg_sieve.c:368`) -> 4 ranked Tier-4 C11 upgrades (exact gcd/quotient & `B=aA+bI+cJ` solver, dependent-feature calibration, multi-limb preflight, exact indexed families)” | PR #170 opened at v1; no later receipt | Re-run LPI-297 field-test corpus; must recover C_7 and not crash on Dukes rows 10–13; 3-mode byte-identical, 0 warnings |
| LV-29 | Cale bookmark-core follow-up tests unrun | `lpi296_cale_bookmark_core/CALE_BOOKMARK_EXCAVATION.md:61-64`; `RECEIPT_LPI296_CALE.md`: `PARTIAL_CONVERGENCE`, `NEEDS_SAVANT15_RETRO_CHECK: NO` | Deemed not requiring paid sweep | 2×2 factorial / rerouting test must reproduce attention-write coupling; fail if no effect |
| LV-30 | OffPolicy sysneurobench recommendations not upstreamed; siblings no prototype; theory-of-mind repo 404 | `portal_offpolicy_sysneurobench/SUMMARY_OFFPOLICY_PORTAL.md:1-16`; `portal_offpolicy_siblings/FINDINGS.md:3`: “`offpolicyinc/theory-of-mind` repo returns **HTTP 404** (private/unpublished).” | Blueprint only / no upstream PR | Upstream transfer must beat baseline verifier on planted faults with 0 false accepts; sibling prototype must reproduce 27B behavior or drop |
| LV-37 | Prime Intellect / train-llm-from-scratch / NeoCognition produce reports only | `PRETRAIN_REWARD_CONTINUAL_WHY_PEEL.md:220`; `SUMMARY_WAVE1C.md:4-7`: “exact interference identity `Delta L_A = -eta<g_A,g_B> + eta^2/2||g_B||^2`, witnesses `1/128` vs `37/512` (ratio `37/4`); disjoint support = `cos 0` exactly.” | Overnight read-only wave | `adv_clip="asym"` PR + exact test; SWM quotient must beat swapped-history by >=0.02 BPB |
| LV-45 | Wave 1B/1C/1E portal deliverables have no PR receipts except loom#13/#14, weft#518, #19/#20 | `SUMMARY_WAVE1B.md:1-24`, `SUMMARY_WAVE1C.md:9-14` | Reports only | Per-item gates above |

### 1.6 The "done but not logged / done but not shipped" ledger/system gaps (LV-34, LV-35, LV-33, LV-44)

- **Missing ledger IDs:** `LPI-339`, `LPI-339b`, `LPI-340`, `LPI-341`, `LPI-341b`, `LPI-342`, `LPI-343`, `LPI-343b`, `LPI-344`, `LPI-345` (`PI_INBOX.jsonl:343-352`).
- **Absent from all ledgers:** 10 `scratch/sprint_dec24/opus56_*_lean/` dirs (created Dec 24 23:51–Dec 25 04:00), `wave2_prep/`, `kaizen_delta_14/15/16`; `KAIZEN_CHANGELOG.md` stops at `kaizen-delta-12` (L3641).
- **Open follow-ups never closed:** `EXP-Q-LPI307-FOLLOWUPS` (L385), `EXP-Q-LPI313` (L390), `EXP-Q-CRYSTALSPEC-PHASE1` (L405), `EXP-Q-LPI336-DORY2-STAGE1` (L45).
- **Unlogged/untested corrections in kaizen-delta 14–16:** `relu2_compact_kernel` warp-`atomicAdd` tie nondeterminism; `L4+SAM 41/192`; `DORY2_STAGE1B_PREFLIGHT_RECEIPT.md:59` stale loss; `test_context_hygiene.py:985`; `ext_worker_run.py` Hermes ATIF needs `--format stream-json`, Codex needs `--effort`; `verify_apros_gate.py` path wrong in prompt templates; `host_resource_guard.py:69,452` heavy/lean lock and `Xid 119` detection missing; `opus13`/`opus14` workers killed `exit 137` mid-run.
- **System/power:** NVIDIA `rtd3` hang fix was applied at 11:28 local (`zz-nvidia-rtd3-off.conf`, `transcript.jsonl:85132`), pending reboot test.

### 1.7 Corrections to assumptions that surfaced during the sweep (anti-false-positive record)

1. **`CollatzExcursion.lean` and `claims_lock_proto` were NOT lost**: they shipped later in `quotient-lp-bounds#20` and `aletheia#172` (`SUMMARY_PR_SHIP.md:3,7`). The Wave-1E summary's “Nothing was committed, pushed or posted” is superseded.
2. **`Tighter.lean` was shipped (`math0#320`) but not freshly rebuilt** (`SUMMARY_PR_SHIP.md:12`).
- **`OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md:3` says “Nothing was committed or pushed”** but the study later shipped as `Foundation-0/math0#328` (`d0dc6caa`), so the receipt line is stale, not a lost item.
3. **`CrystalSpinor-0` Stage-2** was running at the 11:28Z log line and finished shortly after (`transcript.jsonl:84943`, post-11:45 local), yielding Stage-2 FALSIFIED with `L6 Split-Channel` BOTH TARGETS MET and PRs `weft#549` / `kernels#45`; its N2 controls remain unrun (LV-17).
4. **`LPI-327` was not left with zero output**: PR `Moissanite-Labs/diffusion#10` (`ee16578`) is live with verifiers and the negative-results table; only the actual model upgrade is unshipped.
5. **`LPI-343`/`LPI-345` peer-12-24 retro is running**, not abandoned: `transcript.jsonl:85197` says Stage 2A-Vision caught 38 unextracted items; the sibling `retro_peer1224/PEER1224_MECHANISMS_INVENTORY.json` is the on-disk snapshot.

---

## 2. PART 2 — Portal Under-Extraction Scorecard (all Dec 22–25 portals)

Scoring: `FULLY_EXTRACTED` = portal read and all named claims either verified or explicitly bounded, with no concrete unharvested named nugget left in a report; `PARTIALLY_EXTRACTED` = substantial work exists but a named high-value nugget, verification, or shipping step remains; `SKIMMED_OR_DORMANT` = read/reported but no follow-through or deliverable.

Counts: **39 scored** = **7 FULLY_EXTRACTED**, **25 PARTIALLY_EXTRACTED**, **7 SKIMMED_OR_DORMANT**.

### 2.1 FULLY_EXTRACTED (7)

| Portal | Primary `T^0` | Shipped / outcome | Remaining note |
|---|---|---|---|
| Hexagon `2612.04215v1` | `portal_sweep_dec23/PORTAL_HEXAGON_AND_ZETA.md`; `strike_c1_hexagon_l28/STRIKE_C1_REPORT.md` | `math0#318`; all 4 claims verified; `L(28)=14,189,300,403,201` | Minimality/density not Lean (LV-23) |
| KromeMint `Published-For-Public-Review` | `portal_sweep_dec23_b/PORTAL_KROMEMINT.md`; `SOP27_WHY_PEEL_MLC_AND_KROMEMINT_NEON.md` | `math0#318`, `fractals#72`, definition PR #18 | `KG-KM-4` no separate receipt |
| `2612.05894v1` matrix completion | `overnight_wave_dec24/wave1a_math_agentfound/PORTAL_2612_05894_WHY_PEEL.md` | `math0#320` | `Tighter.lean` not rebuilt (LV-41) |
| NVIDIA Nemotron Dory 2.0 4B | `sprint_dec24/DORY2_PORTAL_EXCAVATION.md`, `DORY2_STAGE1A_REPORT.md`, `DORY2_E2E_CRYSTALSPEC_REPORT.md`, `DORY2_STAGE1B_REPORT.md` | Public HF model + `quant#213/#214/#215`, `kernels#42/#43` | Shipped defects in LV-32 |
| Nanbeige4.3-3B | `sprint_dec24/wave2_prep/NANBEIGE43_PREP_PLAN.md`, `NANBEIGE43_TRITON_RTX3080_RECEIPT.md` | `quant#216`; 6/6 gates PASS | Dflash2 weights absent (LV-18) |
| Crystalline Context (LPI-328b) | `sprint_dec24/crystalline_context_s1/`, `SUMMARY_LPI328B_CLOUD_S1.md` | HARD KILL at `$0.0416`; `$40` saved | None (true T4 wall) |
| `kaizen_delta_*` (14–19) + ephemeral reports | `sprint_dec24/kaizen_delta_14..16/FINDINGS.md`; `scratch/kaizen_delta/` | Audit findings delivered | Not ledgers themselves (LV-35) |

### 2.2 PARTIALLY_EXTRACTED (25) — exact unharvested nuggets

| Portal | Score | Shipped / outcome | Unharvested high-value nuggets |
|---|---|---|---|
| `anthropics/crypto-notes` (223 notes) | PARTIAL | `ramanujan#7`; `aletheia#171` claims-lock | 208/223 notes only catalogued; no note Lean compiled in sweep; `tools/` dual-kernel replay / mutation / Aeneas / ct not ported; 000201 exact Delsarte limit `0.3496`, 000219 clean Lean galactic constants |
| `riemannzeta.fun` `simple-or-double` | PARTIAL | Submission job `68f64105...` QUEUED; `math0#319` | Acceptance pending; `mk1 1 3` 97.6788954230% unproved/unsubmitted; generalized quotient-lp external submission absent |
| Mandelbrot MLC `25559520`/`25559521`/`25559519` | PARTIAL | `quotient-lp-bounds#19`; definition PR #18 | 2 analytic estimates (`25559521` L20.2/20.6/P21.3, `25559519` L10.2/P10.3); `glazer/mlc-audit` diff; `KG-MLC-2` demoted to analogy only |
| `1337isnot1337/solved-conjectures` | PARTIAL | upstream #2804, `math0#315` | 12/14 Erdos targets not found; #616 optimum open in `[3/16, 1/(5+1e-8)]`; Tier-4 C11 upgrades not landed; `alpoge-lean-deobfuscated`/`bsd-further` partly explored |
| `glazer/diophantine-z-q/comparator` | PARTIAL | claims-lock design reference | No kernel replay (37 GiB class); `ComparatorTest.lean` semantic-sanity layer not adopted |
| `plasma-ai/collatz` | PARTIAL | `quotient-lp-bounds#20` (CollatzExcursion) | Predicted `OBSTRUCTION_ISOMORPHISM` only as specialization; 783-page paper unaudited; most ledger tier 0 |
| `Cale_Experimentation` | PARTIAL | report only | 2 SOP-22 follow-up tests unrun; `NEEDS_SAVANT15_RETRO_CHECK: NO` |
| LessWrong Agent Foundations | PARTIAL | report only | 3 Wave-2 tests unrun (`196/34` strict, `1/45`/`0`/`9/128`, `484/1,093`) |
| `weird-silicon/03-lop3-net` | PARTIAL | `ramanujan#8`, `loom#13/#14` | `KG-WS-1/2` not shipped, `KG-WS-3/4` never written; 3-wire -> all `A_{2^n}` unproved; conversion cost eats win (`906.86` vs FP16 `869.55 us`) |
| NeuralSplice 1.0 | PARTIAL | `weft#519` (SOCA) | KG-WS-3/4 routing strike not built; stock CUDA batched verify only 1–4/36 rows |
| `inkling-selfspec` | PARTIAL | report only | `115.55 -> 60.06 s/answer`, 35/300 identical sequences, skip-mode 46->11/50 — no PR |
| `1803.03382v6` beyond-L1 tokenization | PARTIAL | related `weft#518,#522..#527` | 7–10× N2 open; KG-ML-1 unrun; authors' hierarchical latents open |
| Thinking Machines reward-seeking | PARTIAL | `KG-ML-2` PASS 8/8 seeds in report | PR targets unshipped; `train-llm-from-scratch` `grpo.py` still SGQ4-vulnerable |
| OffPolicy sysneurobench + siblings | PARTIAL | `counterfactual-harness#1`; Aletheia blueprint/pass 2 | No upstream PR; no sibling prototypes; theory-of-mind repo 404; 5 metaphor kills recorded |
| `mpai17/ankhdjet` + passive-chip MCP + sensors | PARTIAL | `mpai17/ankhdjet#1`; GPU async V1–V5 reports | ngspice/openroad unrun; 76.78% capacitance proxy; no ternary-native model; V5 overall FAIL on locked gates; LPI-324 still ALIVE |
| Alan Turing × Project Weft (LPI-332/332b) | PARTIAL | reports only | T1 E2E killed later; T2b/T6 survive unshipped; `t1_probe.log` crashed; T3 morphogenesis deferred |
| Weight-slice distillation (LPI-333/333b) | PARTIAL | CPU probe only | `KG-333-P1` unrun; no training pipeline; whole-weight transfer killed but slice harvest is live (LV-01) |
| OpenAI EIM-1 | PARTIAL | `math0#325`, `#326` | Stage-2 silicon pending (TBR-8, VarnSpec, HalfShift-Pointer-KV, Syndrome-Mux); PI says writeup under-covered math; `eim1_pure_math` open items |
| Daughter Poetry Sampler | PARTIAL | forensics report only | `PostBlock-Shift-Ptr`, `LogPower-Pos`, `E_0`-bridge head not implemented in CrystalSpec |
| Peer 12-24 + `more/` (silc.png, 1–4, more/, Zenodo 18109461, arXiv 2610.39302v1) + nrdxp | PARTIAL | pingpong R1–R4; `nrdxp#1` issue | 39/74 COMPLETELY_UNEXTRACTED_OR_DROPPED, 25 PARTIALLY_USED; more/1.jpeg & more/2.png 100% absent from LPI-341; nrdxp PR halted at license gate; `LPI-345` OPEN |
| Fermion Research Neutrino-2 / Collider | PARTIAL | U-1/U-2 folded into Dory | U-3..U-5 & KG-337A..D unexecuted; upstream truncated tool JSON bug logged not upstreamed |
| CrystalSpinor v0..L6 | PARTIAL | `kernels#45`, `weft#549` (N1) | L6 N2 controls unrun; Stage-2/2B falsified on many gates; 10 lean dirs unlogged |
| Diffusion convergence (LPI-327) | PARTIAL | `Moissanite-Labs/diffusion#10` | 3-part upgrade not implemented; sm_86 crossover unidentified; exact L0 cache not added |
| `wave2_prep/` | PARTIAL | Nanbeige harness, LOP3 mu4 prep | LOP3 mu4 physical timing/logits unmeasured; absent from ledgers |
| `nrdxp/grounding-necessity` | PARTIAL | issue #1 only | Upstream PR blocked at license; 2 doc fixes queued; 4 N1 transfer candidates unexecuted |
| `plasma-ai/hilbert-16-quadratic` (within portal sweep) | PARTIAL | static survey only | H(2)=4, 5,839 files, not replayed; no exact bridge |

### 2.3 SKIMMED_OR_DORMANT (7)

| Portal | Evidence | What was left |
|---|---|---|
| `LPI-298` recent solves sweep (145 new) | `lpi298_recent_math_solves/RECENT_MATH_SOLVES_SWEEP.md:138-142`; `RECEIPT_LPI298_SWEEP.md:12` | Only top 5 P0 interposed; Vojta pair and Kalai `3^d` not excavated; 0 web fetches |
| `openai/math` (PR #10, 242.md, docs 382–386) | `portal_sweep_dec23_c/PORTAL_EXCAVATION_DEC23_C.md:62`; `SUMMARY_PORTALS_DEC23_C.md:5` | docs 382–386 never compiled; 462 comparator configs unused; `master_key_trio_lean` uns shipped; no deep mathematical audit |
| `dawncx0825/jsp-000230-erdos-267` | `PORTAL_EXCAVATION_DEC23_C.md` §2.4 | Static only; no kernel replay; review pending |
| Prime Intellect pretraining | `wave1c_ml_theory/PRETRAIN_REWARD_CONTINUAL_WHY_PEEL.md:13-22` | Read-only; no deliverable/PR; no dedicated strike |
| `FareedKhan-dev/train-llm-from-scratch` | same `:208-245` | `grpo.py scale="none"` SGQ4-vulnerable; proposed `adv_clip="asym"` PR never opened |
| NeoCognition continual-learning-is-world-modeling | same `:125-157` | Compressive-quotient identity + `37/4` ratio reported; no deliverable |
| `interp-interface` saved weight groups + TPS pacing (`LPI-303`/`LPI-303C`) | `lpi303_interp_suite/RECEIPT_GROUPS_BE.md:3-21`; `PROTOCOL_V2.md:13,28-29`; `transcript.jsonl:79971` | Fully built and verified, never reopened or consumed since 06:53Z Dec 23; no CLI, no training interface, no connection to weight-slice harvest |

---

## 3. PART 3 — Global cross-pillar bare-operator collisions (Law 5 Stage A→B)

Rule: strip domain labels, state the bare operator/invariant, name the T^0 sources, give the 1 unchanged check that transfers it, and a falsifiable kill gate. 13 collisions were recorded in `LOST_VALUE_INVENTORY.json`; the 5 strongest are summarized below, followed by the remaining 8 in a compact table. **None smuggles vocabulary:** every item is an exact rational or exact finite check, with explicit kills.

### CX-01 — Woodbury–Schur determinant product rule / order-invariance (4 pillars)

- **Bare operator:** `det(A + U C^{-1} V^T) det(C) = det(A) det(C + V^T A^{-1} U)`; sequential telescoping `prod_t (1 + S_t) = det(Sigma_YY0) / det(Sigma_YYT)`; in vector form `g = (beta + v^T C v)/(beta + v^T D v)` with downdate `M <- M - (Mv)(Mv)^T/(beta + v^T M v)`.
- **Sources:**
  - `scratch/sprint_dec24/whypeel_parta_partb/SOP27_WHY_PEEL_PARTA_PARTB.md:22`: `$$\det(A + U C^{-1} V^\top)\det(C) \;=\; \det(A)\det(C + V^\top A^{-1} U).$$` Exact `A1_dim_3_2_5: 139191313951/69265907668`; `A1_dim_5_4_3: 65359133593855/4012900053366`; `batch_Y == batch_O == seq_fwd == seq_rev`.
  - `scratch/sprint_dec24/braid_schur_eig/SUMMARY_SCHUR_EIG_BRAID.md:4-5`: “`SEIG-1` (Woodbury-Schur Commutation & Telescoping Chain Rule): Parallel `O(d^2)` Woodbury downdates on `(Sigma_{XX}, Sigma_{X|Y})` commute bit-identically with joint conditioning + Schur complement ... `prod(1+S_t) = ... = 2648306/8281`.”
  - `scratch/sprint_dec24/diffusion_convergence/DIFFUSION_CONVERGENCE_LPI327_REPORT.md:5,88-96`: “sequential sensor updates, a direct target precision calculation and a batch determinant all give `32761/20736`”; equations `g = (β + vᵀ C v)/(β + vᵀ D v)`, `M ← M − (Mv)(Mv)ᵀ/(β + vᵀ M v)`; stale marginal pivots give `16393/10368`; swapped order gives `169/144 * 32761/24336 = 32761/20736`.
  - `scratch/sprint_dec24/crystalspinor_v0/CRYSTALSPINOR_V0_DESIGN.md:50-53`: chunked compact-WY `L_b = I_C + diag(β_b) strictly_lower(U_b^* U_b)`, `L_b W_b = diag(β_b) U_b^* => W_b = T_WY,b U_b^*`, `M_b = I_2 − U_b W_b` with projective Frobenius normalization `M_b -> M_b/||M_b||_F` at every doubling stage.
- **Unchanged check that transfers:** evaluate the exact rational `32761/20736` on the diffusion D4 fixture and `139191313951/69265907668` on `A1_dim_3_2_5`; any implementation of conditioning (sensor downdate, batch determinant, chunked WY) must return the same rationals independent of order/batching.
- **Kill gate:** any nonsingular instance where sequential/downdate determinant ratio differs from batch exact rational; dropping the ridge floor (`R > 0`, `ChainRule.lean:33` `0 < s`) must make the identity fail; on diagonal covariance the stale overshoot `+25/20736` must vanish.
- **Compute tier:** CPU exact-Q / Lean 4.

### CX-02 — Reynolds/isotypic group averaging + one dual witness yields L1/L2/L∞/2-SAT (4 pillars)

- **Bare operator:** `Z_bar = (1/|G|) sum_g P_g Z P_g^T` with `<Z_bar, M> = <Z, M>` whenever `M` is `G`-invariant; conic Farkas `<Z, M> < 0`; one dual `Z` yields `L_1`, `L_2`, `L_inf` and discrete 2-SAT bounds via Hölder. D4 isotypic decomposition: `64 -> 10` on invariant subspace, all 5 blocks = `528` numbers (vs `4,096`).
- **Sources:**
  - `scratch/sprint_dec24/whypeel_quotient_lp_recurrence/SOP27_WHY_PEEL_QUOTIENT_LP_RECURRENCE.md:29,40,44-46,52`: “`Z_bar = (1/|G|) sum P_g Z P_g^T` (zero-loss compression + strict Jensen tightening)”; “Averaging `#29`'s asymmetric rank-3 fan-triangulated dual `Z_c5` over signed `G_5` ... collapses all 5 edge magnitudes to ONE orbit scalar (`<Z_bar, M> = -55/81` unchanged), strictly lifting `L_1: 11/96 -> 55/468 (= 5 * L_inf)` and `L_2^2: 121/43848 -> 605/219024`!”; “evaluating the exact same `Z_curl` at `r = 1` yields `L_1/2 = 3 == exact 2-SAT k*`”; `NC2b` rational rank-3 PSD witness gives `k_SDP = 1/2 < 1 = k*_int` (`<Z_c5, X> = 23/81 > 0`) so on `m` disjoint `C_5`s all `#29` duals have `>= m/2` integrality gap.
  - `scratch/sprint_dec24/OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md:24`: “`64 → 10` is exact only on the invariant subspace. The 10×10 matrix does not determine `M` (`board_compression_not_faithful`). A lossless description needs all five blocks, 528 numbers instead of 4096.”
  - `scratch/sprint_dec24/whypeel_parta_partb/SOP27_WHY_PEEL_PARTA_PARTB.md:22-24`: same determinant product rule; A1 exact rationals.
- **Unchanged check:** `C_5(5/6)` dual after averaging returns `<Z_bar, M> = -55/81`, `L_1 = 55/468`, `L_2^2 = 605/219024`; `Z_curl` returns `L_1_cross = 2/15`, `L_inf_cross = 1/45`, `2-SAT k* = 3`; D4 returns `528` numbers when lossless.
- **Kill gate:** find a `G`-invariant `M` where `<Z_bar,M> != <Z,M>`, a `Z_bar` outside the cone, or a case where the same `Z_curl` fails `2-SAT k* = 3`.
- **Compute tier:** Lean 4 / CPU exact-Q.

### CX-03 — Additive-key XOR obstruction vs Hermitian/quadratic key lift (5 pillars)

- **Bare operator:** for additive keys `K(u,c) = mu + k_u + k_c`, the 2×2 mixed difference `Delta = K(A,a) - K(A,b) - K(B,a) + K(B,b) = 0` identically, so no linear readout `W^T q` can fit the XOR table `(+1,-1,-1,+1)` (`W^T 0 = 0 != +4`). A Hermitian/quadratic lift gives `Delta != 0`; pairing adjacent RoPE planes with `theta_{2r} = theta_{2r+1} = omega_r` makes `s_r = u_r . v_r` and `a_r = u_r x v_r` invariant at every distance because `e^{i omega t} e^{-i omega s}` cancels in the Hermitian product.
- **Sources:**
  - `scratch/sprint_dec24/portal_offpolicy_siblings/OFFPOLICY_SIBLINGS_CONVERGENCE.md:44-48`: “For ANY additive key representation `K(u, c) = mu + k_u + k_c` ... Hence **NO linear fast-weight matrix `W` (neither DeltaNet nor exact second-order Ridge/Woodbury!) can linearly separate the 2x2 XOR belief table `(+1, -1, -1, +1)` from additive keys alone**, because `W^T 0 = 0 != +4`.” Softmax factorizes multiplicatively (`+13.4` logits).
  - `scratch/sprint_dec24/paired_rope_hermitian_probe/SUMMARY_PAIRED_ROPE_HERMITIAN.md:9-17`: `linear_rope` `46.88% / 26.56% / 14.06% / 12.50%`, `hermitian_group8_64_rope` `100.00% / 100.00% / 100.00% / 100.00%`, max drift `2.22e-16`; `6/6` planted faults; decoys `deranged 0.00%`, `cross_episode 0.78%`, `shuffle 13.38%`; `sha256=475b64722694c486...`.
  - `scratch/sprint_dec24/strike_quad_ridge_xor/SOP27_WHY_PEEL_QUAD_RIDGE.md`: fixed state `100.00%` on 2×2/8×8; live RoPE `48.44% / 16.41%`; NoPE + original decay `100.00% / 100.00%`; cause “RoPE-before-lift phase beating (T2, ~100% attribution) ... intermodulation frequencies `theta_i +/- theta_j`”.
  - `scratch/sprint_dec24/ankhdjet_mcp_prototype/ANKHDJET_PORTAL_AND_MCP_REPORT.md:9,41`: “Any purely additive context bias leaves the four-corner contrast `Delta = S00 + S11 - S01 - S10` at zero, capping accuracy near chance (`56.25%` on 4x4, `42.19%` on 8x8). A bilinear coincidence gate supplies the missing product term (`Delta = -2`), reaching `100%` on both 4x4 and 8x8 XOR.”
- **Unchanged check:** exact rational `Delta = -2.0000` under `SO(2)` rotation `(3/5,4/5)` and RoPE on; `100.00%` XOR at `t=4095` and `t=1e6`, drift `<= 2.22e-16`; linear/rolling baselines `Delta = 0` and `<= 48.44%`.
- **Kill gate:** any additive-key model with `Delta != 0` on a held-out 2×2 XOR kills the invariant; conversely if the Hermitian/quadratic lift fails `100%` live XOR with RoPE ON or drifts `>1e-13`, kill the mechanism; `Quad-Ridge` is killed if fixed-state `100%` collapses live without the paired-frequency fix (observed `14.44%`).
- **Compute tier:** CPU exact-Q → RTX 3080 $0.

### CX-04 — Lossy projection / complement conditional MI and Schur loss (5 pillars)

- **Bare operator:** `I(X;E|Y) - [I(X;Z)-I(X;Y)] = I(X;(Y,E)|Z)` (equivalently the division-free factorization `p(x,y,z) p(y) = p(x,y) p(y,z)`). Linear version: `S^* - S_Q^* = (b-b_Q)^T C (b-b_Q)` with `b = C^{-1} mu`. A compression is lossless for `X` iff `X -> Z -> (Y,E)`, equivalently `C^{-1} mu in range(R^T)`.
- **Sources:**
  - `scratch/sprint_dec24/nrdxp_grounding_necessity/FINDINGS.md:7-8`: “**N0 · exact saturation** `I(X;E|Y)-[I(X;Z)-I(X;Y)]=I(X;(Y,E)|Z)`. Equality iff `X->Z->(Y,E)` also holds.” And falsifier: “Fair `X,S`, `A_1=S`, `O_1=X xor S`, `A_2=S`. ... Omit `A_1` and `I(X;A_2|O_1)=1` bit.”
  - `scratch/sprint_dec24/peer_pingpong/FINDINGS.md:6`: “`SG-Hub v2` ... `S^* - S_Q^* = (b-b_Q)^T C (b-b_Q)` (`b=C^{-1}mu`); Rank-1 `(1001,-1000)` recovers `1002001/2001` population SNR.”
  - `scratch/sprint_dec24/convergence_weaver/FINDINGS.md:4`: `L=[[5,4],[4,5]] => 41/81`, `1681/81 = 20.75x`.
  - `scratch/sprint_dec24/OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md:24`: “`board_compression_not_faithful` ... 528 numbers instead of 4096.”
  - `scratch/sprint_dec24/DORY2_E2E_CRYSTALSPEC_REPORT.md:89-90`: “Zero-train `damp_diag_025` (`72 KiB`) is FALSIFIED at `1K–8K`: It worsens streaming PPL ratio at ALL 4 lengths (`1.0055–1.0080×` vs raw `1.0037–1.0056×`) and worsens AR KL at `1K, 4K, 8K`. **Drop `damp_diag_025`!**”
  - `scratch/sprint_dec24/whypeel_quotient_lp_recurrence/SOP27...md:18`: `continuum#70` Thomson/Dirichlet-to-Neumann vs `SchurEig` — both quadratic-form Schur complements `L_BB - L_BI L_II^{-1} L_IB`.
- **Unchanged check:** exact rational `delta = 41/81` (`1681/81 = 20.75x`); nrdxp exact oracle exhausts `330` denominator-four Boolean triples, `315` closed kernel laws, `729` TV/test combinations, `1,920` deterministic side-channel laws, `35` Boolean Bayes laws (`NRDXP_GROUNDING_NECESSITY_RECEIPT.md:50`); division-free identity checked on every positive-mass fiber.
- **Kill gate:** one positive-mass fiber with two different conditional posteriors (one-bit witness) kills sufficiency. Any compression claiming lossless while `I(X;(Y,E)|Z) != 0` (or `C^{-1}mu not in range(R^T)`) is falsified. Any compression with zero measured KL despite nonzero gap would falsify the gap prediction.

### CX-05 — Finite-horizon quotient / protected memory / bounded-excursion deficit composition (5 pillars)

- **Bare operator:** `s E_H t` iff `forall w in Sigma^H: T_w(s) = T_w(t)`; `|C|_min^aut = |Q / E_H|` with `d_0 = L`, `d_{j+1} = floor(q d_j)`, `H = min{j : d_j = 0}`; repeater feedback `K^{H+1} >= max_{|u|=H} |T_u(Q)|`; idle-cycle de Bruijn cap `|Q| <= N_K(H+1) = (1/(H+1)) sum_j K^{gcd(H+1,j)}`. Collatz/bounded excursion: query cap `L` on `V_Q x {0..L}`; potential exists iff `L <= 1`; 3-edge cycle `-5 -> -7 -> -10 -> -5` has ratio `9/8`.
- **Sources:**
  - `scratch/sprint_dec24/peer_pingpong/FINDINGS.md:3-8`: “T1 ... `|C|_min^aut = |Q / E_H|` ... Exhausted all `729` 3-state and `65,536` 4-state binary tables (5 & 15 partitions; histograms `(57,168,504)` and `(1840,4608,15408,43680)`) ... T2 ... `K^{H+1} >= max_{|u|=H} |T_u(Q)|` ... T3 ... on A8 (`K=2, l=9`) `N_2(9) = 60 < 512` (55-round peeling cut) ... T4 ... `A = 1/(2(1-q))`, `R = floor(A)`, `E = R - 1_{A=R, R odd}`.”
  - `scratch/overnight_wave_dec24/wave1e_math_closure/SUMMARY_WAVE1E.md:2-4`: “Sharp threshold: a potential exists iff `L <= 1`, for every `2^k`. Every `L >= 2` fails on the 3-edge cycle `-5, -7, -10` (ratio `9/8`). ... Repair: `>= R` even steps after each run, iff `3^L < 2^(L+R)`.”
  - `scratch/portal_sweep_dec23_b/SOP27_WHY_PEEL_MLC_AND_KROMEMINT_NEON.md:151`: “`L`-Excursion Dichotomy Theorem: Either every negative-deficit excursion has length `<= L` ... OR an excursion of length `> |V_Q|` closes a quotient cycle, yielding an exact Farkas negative-cycle refutation”. `KG-MLC-1`: 32-state, `|V_Q|=6`, 2-step dip; `L=0` fails, `L=2` certifies.
  - `scratch/sprint_dec24/peer_pingpong/LEAN_SPEC_MEMORY_HORIZON.md` exists (4,639 B, Dec 25 02:38) with no hits in cartography.
- **Unchanged check:** exhaustive table census histograms; Collatz potential iff `L <= 1` and 3-cycle ratio `9/8`; MLC `KG-MLC-1` exact Farkas; `A8` `N_2(9)=60`.
- **Kill gate:** any state pair with same `H`-step outputs but different required next-step behavior that changes task success kills `|Q/E_H|`; any `L=2` potential for any `2^k` kills the Collatz/MLC excursion; product-graph LP failing exact-Q Farkas verification kills the transfer. Requiring the inequality on the filled box forces `H=1` by neighbor connectivity.

### Remaining 8 collisions (full equations and sources in `LOST_VALUE_INVENTORY.json` `collisions[]`)

| ID | Bare operator / invariant | Primary T^0 sources | Unchanged check | Kill gate |
|---|---|---|---|---|
| CX-06 | `det(phi(g)) = sgn(g)`; faithful `S_5 -> SL_4(K)` impossible iff `char K not in {2,5}`; `det(I_4+J_4)=5` forces `sqrt(5)`; reversible 3-wire gates `<= A_{2^n}`; FWHT gap `3/n` | `whypeel_parta_partb/SOP27_WHY_PEEL_PARTA_PARTB.md:48`; `SUMMARY_MATH0_SCHUR_CHIRALITY_LEAN_PR.md:21,28`; `strike3b_chirality_and_eq/SUMMARY_STRIKE3B_CHIRALITY.md:2`; `wave1b_silicon_wsp/SUMMARY_WAVE1B.md:7` | `120/120` homomorphisms over Q, GF(2), GF(3), GF(5); `161,280` 3-wire gates at n=4 even; `gap(t=1)=3/n` for n=3..8 | Any faithful `S_5 -> SL_4(K)` for char ∉ {2,5}; any odd 3-wire gate; any `t>=2^n-1` nonzero gap |
| CX-07 | Rounding sticky floor `A=1/(2(1-q))`, `R=floor(A)`, `E=R-1_{A=R,R odd}`; `q=4/5 -> 5` sticky states; `min_t|logit_1-logit_2|` | `peer_pingpong/FINDINGS.md:6-7`; `DORY2_STAGE1B_REPORT.md:103`; `kaizen_delta_15/FINDINGS.md:18-19`; `crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0.md:20` | exact sticky sets nearest-even `[-2,2]`, truncate `{0}` over 65,664 rates; repeated M=1 k=4 `0` mismatches | Flip when margin >1 ULP; failure of fixed-order reduction to remove 41/192 mismatches; sticky set mismatch |
| CX-08 | Emptiness coding: `mq + f0 > 1 + 1/C` (`q* = (C+1)/(8C) = 13.125%` at f0=0); exact `relu²` zero-skipping at ~90% zeros | `EIM1_PURE_MATH_CODING_SPEC.md:29-31`; `EIM1_OPUS56_DEEP_SYNTHESIS_AND_WHYPEEL.md:55`; `DORY2_E2E_CRYSTALSPEC_REPORT.md:44-51`; `LPI335B_MULTISCALE_BINARY_RASTER.md:5-10` | exact inequality on EIM-1 trace; Dory `90.035%` zeros; sparse down_proj parity `<=1e-3`; WBR-8 `40.31%` | Actual `q` <= exact threshold; any greedy token change or host sync in sparse kernel; WBR-8 failure at p<=threshold |
| CX-09 | Tight cuts of bipartite mask form distributive lattice; quotient DAG strict blocks `m`; 3x3/4x4 censuses | `strike1_trio_quotient_theory/FINDINGS.md:16`; `strike17_hall_completion/SUMMARY_STRIKE17_ROUND1.md:5` | `m={1:34,2:54,3:108}` on 512 3x3; `m={1:6785,2:8156,3:8208,4:10704}` on 65,536 4x4 | One mask whose tight-cut intersection/union is not tight or whose block count differs |
| CX-10 | Positive-drift quotient MDP cycle + Farkas witness; zero gate = edge deletion; asymmetric clip cannot remove positive-drift hack | `PRETRAIN_REWARD_CONTINUAL_WHY_PEEL.md:72-107`; `AGENT_FOUNDATIONS_WHY_PEEL.md:217` | 3^8=6561 grid: `0` clip violations, `254/256` inversions, `6304` pass-preservations; cycle `+1/2` proxy, `-1/2` true | KG-ML-2: gate cuts hack rate >=5x; clip-alone must NOT; else separation falsified |
| CX-11 | Carrier phase conjugation `psi = Psi e^{-i omega_0 t}`; PCS-WY `H=I-(1-r e^{i phi})uu*`; `rho_PCS(z_+) = 2r^2/((1+r^2)+(1-r^2)z_+) < 1` | `peer_lpi341_excavation/FINDINGS.md:5`; `CRYSTALSPINOR_V0_DESIGN.md:39-46`; `SOP27_WHY_PEEL_CRYSTALSPINOR_V0.md:22`; `convergence_weaver/WEAVER_WAVE1_REPORT.md:1-10` | exact rational inner products `s_r=u·v`, `a_r=u×v`; `rho_PCS` identity; cap boundary `c>-(1-r)/(1+r)` | drift >1e-14 in Paired-RoPE XOR; failure of `rho_PCS<1`; at d>=3 PCS/Honeycomb must differ by `(d-2)(1-r)` |
| CX-12 | Farey upper-convergent split-K: `C(s)=w/P+alpha+(r(s)-alpha P)/(P*s)`, `r(s)=(-ws) mod P`; doubling free iff `2ws <= P` | `OPUS56_PURE_COMB_MATH_REPORT.md:13-36`; `LPI331_GRAPH_INFERENCE_NEON.md:16`; `LPI332_TURING_NEON.md:1` | 14,394 cases; 26/30 non-pow2 wins (up to `31/28` at P=142,w=32,s=31 vs 4) | Hardware timing must match predicted wave count and `2ws<=P` free upgrade; else kill |
| CX-13 | Good-Turing OOV tail mass `P_0 = N_1/N` for 16K-vs-152K drafter routing | `LPI332_TURING_NEON.md:1`; `dory2_stage1b_run/FINDINGS.md` (Good-Turing p0 = 0.1943) | Empirical `N_1/N` on held-out vocabulary cutoff | OOV mass mismatch beyond tolerance or no BPB gain from routing |

**Additional near-collision recorded as a false friend (Law-5 kill):** block-masked forward `y = (M∘A)x + U C^{-1} V^T x` is **not** the inverse `(A + U C^{-1} V^T)^{-1}` (`r*_pas = 0.3955 N` passive-inverse crossover vs `0.1449 N` digital; masking changes `A`, invalidating a cached `A^{-1}`, while forward inference needs no inverse) — `ankhdjet_mcp_prototype/SUMMARY_ANKHDJET_P0_FIX.md:6`; `whypeel_parta_partb/SOP27_WHY_PEEL_PARTA_PARTB.md:29`.

---

## 4. PART 4 — Top 10 ranked recovery & breakthrough strikes (by expected breakthrough impact)

Ranking favors genuinely new structures/methods/theorems/technologies over incremental tweaks. Each strike has the exact `T^0` primary files, bare operator, falsifiable Stage-1 kill gate, and compute tier. The same list is `top_10_strikes[]` in `LOST_VALUE_INVENTORY.json`.

| Rank | Strike | Exact `T^0` primary file(s) | Bare operator | Falsifiable Stage-1 kill gate | Compute tier |
|---:|---|---|---|---|---|
| **1** | **S-01 Quantized-proxy functional-slice distillation (LPI-333b)** | `sprint_dec24/LPI333_WEIGHT_TRAIN_NEON.md:5,76-98`; `LPI333_WEIGHT_TRAIN_ASTRA.md:1-21`; `sprint_dec24/lpi333_stage1_probe/probe.py`; `lpi303_interp_suite/RECEIPT_GROUPS_BE.md:5-21` | `S_q(T)` from coordinate-preserving 4-bit proxy; harvest `W_BF16[S_q(T)]`; modular set algebra `S(T1)\S(T2)`; exact output error `L(W_hat)=tr[(W-W_hat)^T Sigma (W-W_hat)]` | `KG-333-P1`: >=20% held-out `T_1` NLL reduction vs matched random/magnitude slices (Holm `p<0.01`, <=1% `T_2` regression); `Q2` harvest >=35% C4 PPL cut at <=1.08x wall (KILL if <15% or >1.15x); require W4-proxy vs FP16 Jaccard >=0.6 and causal specificity >=5x over magnitude | CPU exact-Q + RTX 3080 $0 |
| **2** | **S-02 Memory-horizon / bounded-excursion quotient theorem** | `sprint_dec24/peer_pingpong/FINDINGS.md:3-15`; `peer_pingpong/LEAN_SPEC_MEMORY_HORIZON.md`; `overnight_wave_dec24/wave1e_math_closure/COLLATZ_EXCURSION_ISOMORPHISM_WHY_PEEL.md:8-47`; `portal_sweep_dec23_b/SOP27_WHY_PEEL_MLC_AND_KROMEMINT_NEON.md:151`; `sprint_dec24/whypeel_quotient_lp_recurrence/SOP27_WHY_PEEL_QUOTIENT_LP_RECURRENCE.md:40-52` | `s E_H t <=> forall w in Sigma^H: T_w(s)=T_w(t)`; `|C|_min = |Q/E_H|`; `K^{H+1} >= max_{|u|=H}|T_u(Q)|`; cap `L` potential exists iff `L<=1` (Collatz); MLC loop `1+L` replaces period `n` | Exhaustive 3-/4-state table census = histograms `(57,168,504)` / `(1840,4608,15408,43680)`; MLC `|V_Q|=6` fixture `L=0` fails, `L=2` certifies; 3-cycle `-5,-7,-10` ratio `9/8` must refute every `L>=2`; fail on any state pair with same H-step behavior needing different next step | Lean 4 / CPU exact-Q |
| **3** | **S-03 Ternary-native + async SEIG-5 Hardware-MCP + deterministic sparse relu²** | `sprint_dec24/SUMMARY_LPI325E_GPU_V5.md:5-16`; `gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V5_REAL_QWEN_REPORT.md`; `DORY2_E2E_CRYSTALSPEC_REPORT.md:44-51,66-70`; `DORY2_STAGE1B_REPORT.md:103` | `y=(M o A)x + U C^{-1} V^T x` with `SEIG-5` minimax sensor selection; 20 Hz async telemetry; exact zero-skipping `relu²` compaction | Real ternary/QAT checkpoint: >=30% relative PPL and >=50% KL win vs equal-budget Shuffled Null (`p<0.01`), <=+5% PPL vs full, >=3x latency / >=4x EDP vs dense, >=15% cool speedup with <=+10% PPL; deterministic M=1 k=4 0 mismatches; fixed-order relu² removes 41/192 ties | RTX 3080 $0 + Cloud |
| **4** | **S-04 Paired-RoPE Hermitian / quadratic key lift in a real trained model** | `sprint_dec24/paired_rope_hermitian_probe/SUMMARY_PAIRED_ROPE_HERMITIAN.md:9-24`; `strike_quad_ridge_xor/SOP27_WHY_PEEL_QUAD_RIDGE.md`; `portal_offpolicy_siblings/OFFPOLICY_SIBLINGS_CONVERGENCE.md:44-48`; `crystalspinor_v0/CRYSTALSPINOR_V0_DESIGN.md:57-60` | `(s_r,a_r)=(u_r·v_r, u_r×v_r)` with `theta_{2r}=theta_{2r+1}=omega_r`; `Delta = K(A,a)-K(A,b)-K(B,a)+K(B,b) != 0`; O(2)-invariant and RoPE-invariant | Live XOR with RoPE ON >=99% at 2×2/4×4/8×8, `t=4095` and `1e6`, drift <=1e-14, decoy <=5%; real-model matched comparison must beat linear Ridge on correlated recall with no CPython BPB harm. Kill if live XOR <90% or drift >1e-12 or real-model matched loss | CPU exact-Q → RTX 3080 $0 |
| **5** | **S-05 Daughter-derived CrystalSpec drafter** | `sprint_dec24/DAUGHTER_SITE_FORENSICS.md:15-21,51-80`; `EIM1_PORTAL_EXCAVATION.md:111-113,148`; `EIM1_PURE_MATH_CODING_SPEC.md`; `crystalspinor_v0/CRYSTALSPINOR_V0_DESIGN.md:65-67` | `k_t=[k_{t-1}[:d/2], k_t[d/2:]]`; dedicated post-block pointer `pointer(rms(h_final))`; `b_h(d)=c_h-alpha_h ln(2 if d==0 else d)`; offline-foldable `W_head = W_word + E_0 W_meaning^T`; isometric exit `kappa=1`, kick amplification `1.000000` vs Dory `4.34x` | Matched 1-layer W4 drafters (standard vs HalfShift-Pointer-KV, 65M-token Qwen3-4B distill): kill if tau gain <+0.15 tok/cycle (Holm p<0.01); A4 must dominate A3 on all 6 benchmarks (`ind` NLL <=0.01); A11 rare NLL -56.9% target | CPU exact-Q → RTX 3080 $0 |
| **6** | **S-06 Universal complement-MI / Schur-loss gate for compression** | `nrdxp_grounding_necessity/FINDINGS.md:7-8`; `peer_pingpong/FINDINGS.md:6`; `convergence_weaver/FINDINGS.md:4`; `OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md:24`; `DORY2_E2E_CRYSTALSPEC_REPORT.md:89-90` | `I(X;E|Y)-[I(X;Z)-I(X;Y)]=I(X;(Y,E)|Z)`; `S*-S_Q*=(b-b_Q)^T C (b-b_Q)`; lossless iff `X->Z->(Y,E)` / `C^{-1}mu in range(R^T)` | Exact rational `L=[[5,4],[4,5]] => delta=41/81` (`20.75x`); division-free identity on 330 Boolean triples, 315 closed kernel laws, 729 TV combos, 1,920 side-channel laws, 35 Bayes laws. Kill any compression with nonzero gap yet lossless claim; any zero KL despite nonzero gap | Lean 4 / CPU exact-Q |
| **7** | **S-07 EIM-1 event-time / binary-raster serving and interpretability primitives** | `EIM1_PORTAL_EXCAVATION.md:100-133,148`; `LPI335B_MULTISCALE_BINARY_RASTER.md:5-10,164`; `EIM1_PURE_MATH_CODING_SPEC.md:29-31`; `eim1_pure_math_opus56/PROOFS_AND_BOUNDS.md:11-18` | `B in (F_2^8)^{T x C}` with explicit null `0x00`; Lindley carry `Q_c(t)=max(0,Q_c(t-1)+A_c(t)-1)`; exact crossover `mq+f0>1+1/C`; 8-token XOR AUC `0.9977`; dyadic `OR`-mipmap `1->8->64->512` | Exact `TBR-8 + skip <= 7.4538 b/ev`, beats 100/100 shuffled nulls, `0/334` FIFO drops; OR-mipmap 0 false skips and >=3.90x KV speedup at tau=0.01; WBR-8 >=40% at p=10% with 30/30 nulls. Stage-2: real serving tok/s/J/tok; online OR must skip >=26.6% with <=3% missed mass or kill | CPU exact-Q → RTX 3080 $0 |
| **8** | **S-08 Reynolds + dual-norm certificate engine + exact-obstructions** | `whypeel_quotient_lp_recurrence/SOP27_WHY_PEEL_QUOTIENT_LP_RECURRENCE.md:29-52`; `SUMMARY_MATH_PR_WAVE_2.md:7-8`; `OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md:18-27`; `whypeel_parta_partb/SOP27_WHY_PEEL_PARTA_PARTB.md:43-59` | `Z_bar=(1/|G|) sum P_g Z P_g^T`, `<Z_bar,M>=<Z,M>`; conic Farkas `<Z,M><0`; one dual Z yields L1/L2/L∞/2-SAT; D4 5 isotypic blocks (528); `S_5 -> SL_4(K)` char∉{2,5}; `det(I4+J4)=5` | Exact rationals `C5 L1=55/468`, `L2^2=605/219024`, `Linf bracket (96.6%,96.7%)`, `K_{3,3}\M Linf (98.1%,98.2%)`, `Z_curl 2-SAT k*=3`; D4 528 vs 4096; 120/120 homomorphisms over Q/GF(2)/GF(3)/GF(5). Kill on any averaged-dual mismatch or faithful S5->SL4(K) for char∉{2,5} | Lean 4 / CPU exact-Q |
| **9** | **S-09 Dory 2.0 adaptive-depth self-speculation + Sturmian seam + 8K/last_loop fix on shipped checkpoint** | `DORY2_E2E_CRYSTALSPEC_REPORT.md:3-9,66-70,89-91,106-109`; `DORY2_LYAP_AND_SU2_LLG_REPORT.md:9-18`; `SOP27_WHY_PEEL_DORY2_E2E_WALLS.md`; `EIM1_DUAL_SET_WHYPEEL_AND_CONVERGENCE.md:19-23` | Terminal `68.7°` exit rotation at `k=3->4`, `direct_margin` adaptive exit, exact rollback `k=1/2->4` self-speculation, Sturmian `[3,4,4]` seam `max_G=4`, exact zero-skipping `relu²` | On shipped `2.84 GiB` Dory: `direct_margin` within 1.05x WT2/C4 PPL vs full `k=4` at >=1.3x over `M=1`; 8K top-1 flip <=7% and 2/2 passkeys; repeated M=1 `k=4` 0 mismatches; sparse relu² L4+SAM 0/192 mismatches. Kill on >5% quality drop or no >=1.3x speedup | RTX 3080 $0 / Cloud |
| **10** | **S-10 Unshipped verification & formal-math closure wave** | `overnight_wave_dec24/wave1e_math_closure/SUMMARY_WAVE1E.md:1,6-13`; `wave1_pr_ship/SUMMARY_PR_SHIP.md:7-12`; `strike_c2_cryptonotes_n0/SUMMARY.md:1-31`; `portal_sweep_dec23_b/SUMMARY_MLC_WHY_PEEL_ASTRA.md:22-26` | Transitive elaborated statement digest as a proof-lock invariant; hash transitively used definitions/helpers/instances; per-claim name check; mutation testing kills surviving mutants | Merge aletheia#172 + per-claim name checks; edits to helpers/instances/notation refused by digest lock/con-leche (15 cases); `Tighter.lean` rebuilt in Mathlib env (rc=0, 0 sorry); 2 MLC analytic estimates reproduced or counterexampled. Kill if any transitive edit passes or `con-leche --compare` exits 0 without comparing | Lean 4 / CPU exact-Q / Cloud |

**Also high-value but just below the Top 10 (ranked 11–18 in the evidence):** `braid_schur_eig` Stage-2 drop-in (LV-20), Daughter `LogPower-Pos`/`A11` (folded into S-05), `EIM1 pure math` open problems (LV-28), `Cale_Experimentation` tests (LV-29), `CrystalSpinor-1 L6 N2` controls (LV-17), Gemma 4/Inkling-2-Mini laptop tests (LV-16), `aletheia alg-sieve` Tier-4 upgrades (LV-19), and `nrdxp` upstream doc PR (LV-26).

---

## 5. Transcript-derived unfulfilled ideas and in-flight state at cutoff

From the full scan of all 88 user inputs and 260 assistant prose replies (`/tmp/opencode/notes/sub5_transcript.md` is the full table; key items not already listed above):

- **D1 (L78366):** second `math0` blog batch (`S105`/`P538`/`MatmulRankBounds`/bare-metal C++/diffusion-flow) — UNFULFILLED (LV-09).
- **D2 (L79842):** training-process manipulation dashboard “later” — UNFULFILLED (LV-08).
- **D3 (L80483):** MLC analytic stress-test of the 2 provisional estimates — UNFULFILLED (LV-22).
- **D4 (L80782):** `HOLD/REFRAME` on external `mathlib4` pending Zulip check — UNFULFILLED; only hit for “Zulip” in the transcript.
- **D5 (L80820/L81069/L81507):** `riemannzeta.fun` submission `queued` — no later status (LV-21).
- **D6 (L82408):** `ngspice`/SKY130 corner replay of `ankhdjet#1` — DEFERRED, never installed (LV-31).
- **D10 (L84040):** peer's “Next: causal O(1) Ewald vs sliding-window LoopedGPT + Othello 8x8 (D_4 + Edax oracle + SVD → C++20/NEON)” — UNFULFILLED (LV-15).
- **D13 (L85136):** EIM-1 math patterns/formulae under-represented in `math0` writeup; Peer 12-24/`more/` also under-extracted — LPI-344/LPI-345 OPEN at cutoff (LV-36/LV-39).
- **D14 (L85160):** systemic summary-of-summary compression fix (`LPI-345`/`LPI-346`) — in progress at cutoff; this report is part of it.
- **D15 (L85132):** NVIDIA `rtd3` persistent fix applied by user at 11:28 local; next-reboot verification pending.
- **In flight at 11:45 local cutoff:** `CrystalSpinor-0` Stage-2 (`task-84933`), `LPI-344` EIM-1 retro (Sonnet 5.6), `LPI-345` Peer 12-24 retro (Stage 2A-Text + Stage 2A-Vision), `LPI-346` SOP-26 lossless gate + this sweep (`task-85214`), `kaizen-delta-19` background sweep. `math0` PRs `#327–#340` etc. were open/awaiting review.

---

## 6. Ledger & system integrity findings

| Check | Result | Evidence |
|---|---|---|
| `PI_IDEAS_LEDGER` coverage of PI_INBOX Dec 22–25 | **10 IDs missing**: LPI-339, 339b, 340, 341, 341b, 342, 343, 343b, 344, 345 | `PI_INBOX.jsonl:343-352` vs ledger |
| `UNLOCK_FRONTIER.md` Dec 22–25 | **0 entries** (last L1373–1376, 2026-12-17) | `cartography/UNLOCK_FRONTIER.md` |
| `EXPERIMENTATION_QUEUE` open rows | `EXP-Q-LPI307-FOLLOWUPS` (L385), `EXP-Q-LPI313` (L390), `EXP-Q-CRYSTALSPEC-PHASE1` (L405), `EXP-Q-LPI336-DORY2-STAGE1` (L45) | queue |
| Unlogged scratch dirs | 10 `opus56_*_lean/`, `wave2_prep/`, `kaizen_delta_14/15/16` not in ledgers; KAIZEN_CHANGELOG stops at delta-12 (L3641) | `kaizen_delta_14/FINDINGS.md` header; sub4 notes |
| Status divergence | PI_INBOX `ALIVE`/`OPEN` vs ledger `SHIPPED`/`DONE` on 30+ IDs; LPI-327 appears 3× in PI_INBOX | sub4 notes, PI_IDEAS_LEDGER |
| Transcript coverage | 6,712 entries extracted from 10:22Z; 5,714 in true 16:22Z–17:45Z window; 627 entries had `truncated_fields`; transcript ends L85248 (17:47:32Z) | script on `transcript.jsonl` |
| Source hashes | see `source_hashes` in JSON and `SUBQ_SAVANT15_RECEIPT.md` | computed at write time |

---

## 7. Appendix — exact source file hashes

Hashes of the primary ledgers and of the three deliverables are in `SUBQ_SAVANT15_RECEIPT.md` (and `source_hashes` in `LOST_VALUE_INVENTORY.json`). All paths in this report are relative to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` unless absolute.
