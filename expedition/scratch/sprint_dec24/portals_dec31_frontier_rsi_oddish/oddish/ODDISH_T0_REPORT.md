# ODDISH T0 EXCAVATION REPORT — LPI-462

**Source:** `https://www.oddish.app/share/MUpSLbyby5_iZQpmHi8t-qnbZZ6AgdX4KgERqkm5pGE`
**Status:** `HARVESTED` (HTTP 200, fully signed-out, no CAPTCHA/auth wall/challenge encountered)
**Date:** 2026-12-31 (UTC) · **Operator:** Mistral Vibe (autonomous excavation run)

---

## 1. Harvest method (SOP-18, lossless T0)

| Step | Detail |
|---|---|
| Fetch | Standard `curl` HTTP GET → `200 OK`, 3,207,989 bytes, Vercel/Next.js App Router (`x-matched-path: /share/[token]`, `x-clerk-auth-status: signed-out`) |
| State extraction | No `__NEXT_DATA__`; content lives in 60 `self.__next_f.push([1,...])` RSC flight chunks (2,285,571 chars decoded) |
| De-chunking | The big data row (`5d`) was stream-chunked: 207 inline markers `5d:oXXXX,` (8 unique chunk ids: o2072, o2bd, o3006, o3cd8, o4000, o6a0, oac3, offa) stripped surgically; post-strip validation: **0 malformed timestamps, 0 unparseable records** |
| Records | 2,067 NDJSON records → dedup: **2040 trials + 24 tasks + 1 experiment + 1 summary** (+1 `complete` marker) |
| Losslessness | `oddish_t0.txt` (2,233,958 bytes) contains every record as its **byte-exact raw JSON span** (offsets from `json.raw_decode`), original decimal representations preserved |
| Integrity | `oddish_t0.txt` SHA-256: `1d54fb0b41aa676db9984c1ae230737be1ce5775ba242b4c93307c232f92b0be` |

## 2. What the share contains

**Experiment `frontier-rsi-v1.2`** (id `8307b21d`, created 2026-12-31T05:00:09Z, revision 2026-12-31T20:48:15Z) — an Oddish-platform ("by Abundant") shared **eval-results page** for autonomous coding-agent benchmarking:

- **24 tasks** (`frsi12-*`): attention-kernel variants (causal, masked, single-query, projected-state, fragmented-state), matrix-workload kernels (rectangular, independent), parameter-update, logit-selection, RL post-training of Qwen3-4B (multifile / numpy / scipy / chained / interfaceport), speculative-draft training, separated prefill/decode, adaptive prefill chunking, branch-sharing generation, cache-aware replica routing, bulk inference, long-sequence computation, model-shape efficiency, training-objective design, language-model optimizer. All `priority: low`, all `status: completed`, all `github_meta: null`.
- **25 agent slots → 24 distinct trial models** (23 frontier models + `nop_oracle` no-op control; `meta/muse-wonder-1.0` occupies 2 slots at efforts `max` and `ultra`). Harnesses: claude-code, codex, grok-build, antigravity-cli, mini-swe-agent, muse-code, nop.
- **2040 trials** (24 tasks × ~85 each), executed **2026-11-08 → 2026-12-31**, each with scalar `reward`, 3-way `outcome`, token accounting, timestamps. Trial artifacts live at `s3://tasks/...` (not public).

**Headline summary (as published):** 2040/2040 completed, 0 harness failures · `reward_sum` 89724.34993881504 · `average_score` 44.5061259617138 · outcomes: **0 pass / 1228 partial / 812 fail** · baseline arm 24/24 fail · QA disabled (`show_qa: false`).

**Leaderboards (recomputed exactly from records, mean reward, baseline excluded):**

| Rank | Model | Mean reward | Partial/Fail (n) |
|---|---|---|---|
| 1 | `xai/grok-5` | 83.44 | 79/17 (96) |
| 2 | `openai/gpt-6.3-astra` | 80.42 | 78/18 (96) |
| 3 | `anthropic/claude-opus-5-6` | 63.45 | 63/33 (96) |
| … | … | … | … |
| 23 | `custom/abundant/ernie-5.5-flash` | 21.30 | 38/58 (96) |

Best tasks: `kernel-rectangular-matrix-workload` (88.95), `kernel-single-query-attention` (87.76). Worst: `long-sequence-computation` (**1.19**, 83/84 fail), `pt-interfaceport-easy-rl-qwen3-4b` (6.19). Per-task winners: gpt-6.3-astra 7 tasks, grok-5 6, claude-opus-5-6 4, others 7. **No model achieved a single `pass` in 2040 trials.**

## 3. Outbound links & SOP-9/10 (see `LINK_DAG_ODDISH.md`)

Exhaustive sweep of raw HTML + decoded flight data found **zero content outbound links**: no GitHub repos (all 24 tasks `github_meta: null`), no papers, no HF models/datasets, no external benchmarks. Only vendor footer links (`abundant.ai`, privacy/terms), platform CDN/assets, SVG namespaces, and internal `s3://` artifact URIs. **SOP-9 (branches/PRs) and SOP-10 (author repos): NOT APPLICABLE — `NO_LINKED_REPOS` / `NO_LINKED_AUTHOR`.** Depth 1→2 traversal terminates at depth 1.

## 4. Bare-operator extraction (Law 5) & 7-pillar interposition (SOP-19)

Stage-B bare operators (full text in `bare_operator_summary.txt`): scalar real reward per trial; 3-way outcome classifier; Σ and mean with **two distinct denominators** (2040 vs 2016 — baseline excluded from `average_score` only); per-task/per-model leaderboards; token accounting; no-op control arm; kernel/attention/RL task operators; failure modes (0 passes; long-horizon near-universal fail).

`portal_ingest_interpose.py --title "LPI-462 Oddish Share" --json` → **`4/7 pillars hit`** (output: `interpose_out.json`):

| Pillar | Score | Matched primitives |
|---|---|---|
| verification_swarm | 8 | eval_governance_efficiency (benchmark/cache/harness), autonomous_agent_eval_cost_contamination (ai agents/harbor), reward_hacking_robustness_stability (goodhart/long-horizon/reward hacking) |
| architecture_silicon | 4 | fast_transform (kernel), recurrent_loop_state_transport (speculative), hardware_memory_sparsity (cache), matrix_sort_hardware_crossover (cache-aware) |
| optimization_quantization | 2 | discrete_sign_pruning_mask (masked), zeroth_order_evolution_perturbation (post-training) |
| physical_engineering | 1 | stochastic_diffusion_landscape_control (long-horizon) |
| pure_math_formal / bio_connectome / historical_heritage | 0 | no hit — honest `CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE` |

RAG archive live: 8 hits, all `EXACT_OPERATOR_VERIFIED`; top = **Track S79** (exact operator & roofline laws, dense/sparse CSR vs `siliquant`) — directly relevant to the matrix-workload kernel tasks. Law-5 guard: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

## 5. Exact verification probe (`verify_oddish_probe.py`)

Zero floats (all numbers parsed as `Fraction(Decimal(s))`), zero bare asserts, PYCACHE=0, runtime **0.06 s** (budget 60 s). **3-mode verify: `-I -B` / `-I -O -B` / `-I -B -W error` all exit 0 with byte-identical stdout** (evidence: `verify_oddish_probe_3mode_output.txt`). 11 check groups PASS:

1. Inventory 2040/24/1/1 · 2. Referential integrity (24 tasks, 24 models, unique ids) · 3. **28 summary integer fields match recomputation** · 4. All trials success/completed/attempts=1 · 5. **Crisp bipartition: `fail ⟺ reward == 0` exactly** (812/1228, 0 pass) · 6. **Reward bound [0,150]; exactly 15 trials at cap 150** · 7. `reward_sum` matches exact rational Σ within 1.85e-11 (float64 accumulation noise, diff = −185231/10^16) · 8. **`average_score` = mean over the 2016 non-baseline trials** (|diff| = 967/2.88e18 ≈ 3.4e-16; mean-over-2040 differs by ≈0.52 ≥ 1/2, proving the baseline exclusion is real, not rounding) · 9. All 24 per-task aggregate records match · 10. Layout consistency (25 agent slots, show_qa=false) · 11. Token fields are non-negative ints; identical 79-trial null set across input/cache/output.

**5 flagged anomalies (warnings, non-fatal):**
- `summary.nop_good = 24` while all 24 `nop_oracle` trials are `outcome=fail, reward=0` — `nop_good` counts harness-good executions, not task outcomes (semantic trap for downstream consumers).
- Trial `experiment_id` values are `{66325078: 1944, 85ed8ce1: 96}` — **neither equals the share's own experiment id `8307b21d`**; the share aggregates multiple underlying experiments.
- The `85ed8ce1` subset is exactly the 96 `xai/grok-5` trials, which are also the **only `is_billed=true`** set.
- Exactly 1 trial carries `failure_kind="agent"` (`frsi12-pt-chained-rl-qwen3-4b-...-26`, grok-5).
- `judge_unpriced_count` null on all 2040 trials — judge cost / reward-hacking exposure **unmeasured**.

## 6. Ultra-Astra follow-up targets (concrete)

1. **Cap-hitting trials:** the 15 trials at reward exactly 150 (7× gpt-6.3-astra, 6× claude-opus-5-6, 2× grok-5) — prime reward-hacking audit targets; trajectories exist (`has_trajectory=true`) but are behind `s3://`, and judge pricing is unmeasured.
2. **Lineage audit:** why do 1944+96 trials carry experiment ids `66325078`/`85ed8ce1` while the share record says `8307b21d`; why is only grok-5 billed and separately experimented.
3. **Hardest tasks as capability probes:** `long-sequence-computation` (83/84 fail, best model mean 25.0) and `pt-interfaceport-easy-rl-qwen3-4b` (66/84 fail) — frontier-gap measurement targets.
4. **Cross-pillar transfer (SOP-19 hit):** Track S79 exact roofline/CSR operator laws vs the high-scoring matrix-workload kernel tasks (rectangular 88.95) — candidate exact-operator transfer into `siliquant`/SiliKernels tracks.
5. **Eval-governance finding (verification_swarm):** the denominator split (`reward_sum` over 2040 vs `average_score` over 2016) plus `nop_good=24`-vs-all-fail is exactly the class of aggregate-semantics obstruction CS-28-style gates should fail-closed on.

## 7. Artifacts

| File | Bytes | Role |
|---|---|---|
| `oddish_t0.txt` | 2,233,958 | Verbatim T0 harvest (byte-exact record spans) |
| `oddish_flight_cleaned.txt` | 2,283,779 | De-chunked RSC flight stream (intermediate, lossless) |
| `parsed_{tasks,trials,experiments,summaries}.json` | — | Deduplicated parsed records |
| `LINK_DAG_ODDISH.md` | 3,444 | Link DAG + SOP-9/10 honest N/A |
| `bare_operator_summary.txt` | — | Law-5 Stage-B bare-operator text |
| `interpose_out.json` | 11,566 | SOP-19 7-pillar + RAG output |
| `verify_oddish_probe.py` | 12,742 | Exact int/Fraction probe (3-mode verified) |
| `verify_oddish_probe_3mode_output.txt` | — | 3-mode evidence |
| `ODDISH_T0_REPORT.md` | this file | Report |
| `ODDISH_RECEIPT.md` | ≤12 lines | Receipt with SHA-256 |
