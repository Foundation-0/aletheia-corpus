# Zero-Trust Adversarial Audit — `EXP-WC-SPEC-R05-STAGE4-CISPO-BBP` (Round 05)

Mode: single agent, strictly read-only. All arithmetic re-derived with `python3 -B -` (no bytecode), all JSON parsed from disk, `verify.py`/`test_round5.py` executed CPU-only. No file was created, modified, or deleted; no network/subagent/GPU tools used.

---

## A. VERIFIED CLEAN — independently recomputed (numeric evidence)

**A1. Headline / benchmark scoring (from `modal_raw.json:eval_records`, 120 tasks, seeds 42/1337/2026, T1..T4)**
- `turn1[0].passed`=54 → `pass@1=54/120`; `any(turn1)=69` → `pass@4=69/120`; `turn2.passed`=19 (turn2 is `None` for exactly the 54 pass@1 tasks, dict for the 66 failures); K=2 REPL = `pass1 ∪ turn2` = 73; union = `pass4 ∪ turn2` = 80; `k2_rescued_count`=19.
- 198 solved proof records = 179 turn1 passes + 19 turn2 passes; `mean_unique_turn1_proofs`=2.867. All four `passed_task_ids` sets in `results.json` exactly equal the recomputation (symdiff = 0).
- Wilson 95% CIs recomputed with z=1.959964: `pass1 [36.39,53.92]`, `pass4 [48.56,65.98]`, `k2 [51.89,69.1]`, `union [57.83,74.47]` — byte-identical to `results.json:headline` and `verify.py:wilson_ci95`.
- Tiers 30 each (T1 15/17/18/18, T2 9/12/10/12, T3 15/22/22/27, T4 15/18/23/23), seeds 40 each, 20 subfamilies × 6 — all match `by_tier`/`by_seed`/`by_subfamily`. "14/20 solved, 11/20 at 6/6" confirmed.
- 198 solved proofs: observed axioms `{propext:198, Quot.sound:188}`, 0 forbidden axioms, 0 `grind`, 0 `Classical.choice` in `extracted_proof`. Zero-escape counters 198/198 consistent.
- `eval_records` task_ids are *identical* to a fresh `generate_multiseed_benchmark((42,1337,2026))` (symdiff 0), `benchmark_fingerprint` = `5cf85359603e...` matches, and 0 tier/seed/subfamily mismatches vs the generator. So no eval-task leakage into the split by construction.

**A2. McNemar** — exact two-sided `2*P(Bin(n,0.5)<=min(b,c))` and one-sided-gain `P(X>=b)` recomputed from the sealed `round_03.../results.json` and `round_04.../results.json` `passed_task_ids` (baseline union = pass4|k2_repl = 55 / 60). Every 2×2 table matches:
- vs R03: pass1 28/26/12/54 p2=0.033552 p1=0.016776; pass4 41/28/3 p2=5e-6; k2 46/27/7 p2=0.000821; union 53/27/2 p2=2e-6.
- vs R04: pass1 32/22/6/60 p2=0.003719; pass4 47/22/4 p2=0.000534; k2 46/27/2 p2=2e-6; union 58/22/2 p2=3.6e-5.
- Per-tier union: T2 vs R03 p2=0.003418, T3 vs R04 p2=0.012939, T4 vs R03 p2=0.000977 — all match `results.json` and `REPORT.md:41-42`.
- `REPORT.md:23-24`, `INDEX.md:15` values (0.0336, 0.0037, 5e-6, 0.00082, 2e-6, 3.6e-5, 0.0129) are correct roundings of the stored exact p-values. `rederive_kill_gates`/`compute_paired_comparison` formulas are mathematically correct (verified incl. n=0 degenerate → 1.0).

**A3. Cross-artifact parity** — deep recursive diff of `results.json` vs `modal_raw.json` over all 13 shared top-level keys: **0 value mismatches** (only expected schema-name difference and results-only aggregate keys). `modal_parity_anchor` passed_task_ids, by_tier, headline, eval_audit all match. `results.json:modal_raw_sha256` and `preregistration_sha256` both equal the real SHA-256 of `modal_raw.json` (428,043 B) and `PREREGISTRATION.md` on disk — verifier output confirmed `9c54742cc30f...` / `7c8090309e0f...`.

**A4. Physics / spend / retention** — `140.401-91.925=48.476` GB; `4015.0+1767.32=5782.32` s = 96.37 min; `5782.32/3600*4.54=7.2921` USD; `196.7839*3600=708422.04≈708422.06` J; `708422.06/106787=6.634` J/tok; `106787/708422.06=0.1507` tok/J; NVML 3510/3510 samples, 0 fails. Retention NLL 4.03159→3.70883→3.70235, top1 0.6059→0.6101 (+0.42 pp). `rederive_kill_gates` correctly yields G5=FAIL and G9=FAIL_SPEND.

**A5. CISPO / G6** — entropy fix at `modal_round5_h200.py:2284` `(-torch.where(...).sum(-1)).clamp(min=0.0)` is correct (unary minus precedes sum ⇒ +H). 8/8 history: `min_ent=0.17625`, `mean=0.227`, `max=0.27002`, rescued max `0.03761` (3.76%), mean `0.01653`; `c_max=0.50<0.80`, KL 0.15210, tactic-KL 0.55025; selection `9/30 < 10/30` ⇒ `sft_fallback` consistent with `PREREGISTRATION.md:38`. `cispo_objective.py` CISPOConfig / clip / quantile penalty / `cispo_torch_loss` math sound.

**A6. Riccati / G7** — `2048`, `h0_max=1756`, 0 prompt truncs, halt_reasons 4+43+73=120, `k1_early_halt_sentinels 54` + `measured_non_k1 66` = 120, `contractive_all 101` = 47+54, `47/66=71.2%`, `mean_rho_hat_measured_non_k1=0.42174`, 7 h1/7 h2 truncs, antidoom 546/1/0. All internally consistent.

**A7. Verifier execution / hygiene** — `verify.py --skip-live-r5` PASSES (24/24 controls, kill-gates as recorded, `live_r5_suites.executed=false`); `test_round5.py` 7/7 OK; 0 bare `assert` in both (so `-O` parity holds); `strict_json_loads` edge cases (dup key, NaN, 1e999, 1e-999, -0.0, CRLF) all caught by correct codes; `type(x) is int/bool` enforced. Repo scan: 129 files, 3,234,474 B, max 428,043 B, **0** weight binaries, **0** `.pyc`/`__pycache__`, **0** CRLF, **0** `/home/`,`/Users/`,`ghp_`,`hf_`,`sk-` hits. `submission_ft_lean.yaml` top-level keys = the 20 `TOP_KEYS` of `check_submission_readiness.py:22`.

---

## B. FINDINGS

### P1-1 — `verify.py` never parses `modal_raw.json`; G1/G2/G3 are tautological self-asserted gates (fail-open verifier)
`verify_repo` (`verify.py:633-659`) reads `raw_bytes` but uses it **only** for `hashlib.sha256(raw_bytes)` (`:638`) and a size/hygiene check (`validate_raw_bytes_and_text`, `:593-602`). It calls `strict_json_loads` on **results.json only** (`:636`). There is no `json.loads` of `modal_raw.json` anywhere in the file; consequently:
- All headline/tier/seed/McNemar/kill-gate re-derivation reads `data` = results.json alone (`:357-420`, `:177-314`), validated against a regenerated synthetic population (`:317-324`), **never** against `modal_raw.json`'s 120 `eval_records`, `modal_parity_anchor.passed_task_ids`, `g2_stage4_corpus_audit`, or `split_stats`. I independently confirmed these raw fields are consistent (§A1/A3), but the verifier cannot detect a contradiction: co-fabricated `eval_records` + a recomputed matching SHA would pass (the SHA binding at `:638` is self-referential).
- G1/G2/G3 (`verify.py:194-221`, `:204-211`) are re-derived purely from self-asserted booleans/counters in results.json: `r5_selfchecks_local.all_passed`, `local_lean_parity.parity_100pct`, `leanchecker_passed=198`, `total_proofs_replayed=198`, `g2_stage4_corpus.pairwise_disjoint_verified`, `exact/alpha/ng13_matches=0`. `rederive_kill_gates` has **zero coverage against modal_raw fields**.
- The `local_lean_parity` block (`results.json:684-702`, `leanchecker_used:true`, 198/198 replayed) is **absent from `modal_raw.json`** and is not produced by any code in the bundle: no `leanchecker` binary/invocation, no 198-proof local replay, no `replay`/`local_lean` symbol exists in the Round-05 pipeline or `src/wc_spec/eval/{model_eval,lean_oracle,fresh_lean_gen}.py` (grep confirmed; the only `replay`/`leanchecker` strings are in `REPORT.md:9,86`, `PREREGISTRATION.md:53`, results.json, `test_round5.py` synthetic data, and unrelated earlier-round scripts). `verify_r5_oracle_selfcheck` (`model_eval.py:456`) is the 14-attack R5 suite, not a proof replay. The G3 "100% Modal↔Local parity + leanchecker --fresh RC=0" PASS is therefore unverifiable/self-asserted.
- `test_round5.py:3-7` states "zero dependence on `modal_raw.json`"; the 24/24 R5 controls (`verify.py:508-558`) mutate deep-copies of results.json, not real telemetry.
- `validate_doc_parity` (`verify.py:471-496`) checks only 8 needle strings in REPORT.md, 6 in INDEX.md, 2 in README.md (plus host/secret regex), i.e. no derived metric, p-value, per-tier table, telemetry number or kill gate is parity-checked.

This is a broken/tautological verifier gate and a fail-open defect: the "full mathematical re-derivation" (docstring `verify.py:5`) is an internal-consistency + SHA check, not independent verification of the raw telemetry. Confirmed by actually running `verify.py`: it returns `verifier_integrity_passed:true` with no capability to inspect raw pass/fail records.

### P1-2 — Material preregistration deviations + undisclosed provenance of carried-forward (hardcoded) Phase-A telemetry
`PREREGISTRATION.md` is SHA-locked (`7c8090309e0f...`, verified against disk) and commits:
- `:25` "40 strictly disjoint Stage-4 train tasks = **160** live-Lean-verified rollouts"; `:24` "**120** balanced SFT steps", checkpoints `{15,30,45,60,75,80,90,105,**120**}`; `:35` "120 steps × eff_batch 8"; `:42` generation batches `bs=8 (num_ret=1), 3, 2` to hold VRAM `<90 GB` / `>50 GB`.

Actual run (all undisclosed *as deviations* in an addendum; PREREG has none):
- `cispo_tasks_limit` default is 40 (`modal_round5_h200.py:866,3412`) but the run used **28 tasks / 112 rollouts / 31 verified** (`results.json` `g2_stage4_corpus.cispo_count=28`, `online_rollout_stats.tasks=28,total_rollouts=112,verified_rollouts=31`; slicing at `:932-935`). `REPORT.md:55,66` state "28 tasks from the disjoint 40-task pool" / "112 rollouts" but nowhere flag the 40→28 / 160→112 reduction as a deviation, and `phase_b.time_cutoff_hit=false` gives no cause.
- SFT ran **119** steps (`results.json:1579-1580`, last G10 checkpoint step 119, `REPORT.md:54` "119 Steps") vs locked 120; `INDEX.md:15` likewise "119-step".
- `modal_round5_h200.py:1582` uses greedy `bs=10` for T1/T2 (not locked `bs=8`); this is the direct cause of the `91.925 GB` peak / `48.476 GB` headroom G5 FAIL. `REPORT.md:74` discloses the symptom (`bs=10/3`, G5 FAIL, "reverting to bs=8/2 restores >54 GB") but not that the locked `:42` batch-size protocol was violated.
- `results.json:1588` `phase_a_sft.tokens_trained = 0` while `train_wall_sec = 1726.48` — internally contradictory-looking and unexplained. Root cause: in the `resume_from_saved_sft` branch (`modal_round5_h200.py:1744-1877`) the following Phase-A metrics are **literal hardcoded constants carried forward from Container 1**, not re-measured in Container 2: `sft_tokens_trained=0` (`:1833`), `sft_train_wall=1726.48`, `sft_peak_alloc_gb=76.997` (`:1837-1838`), geometry maxima (`:1840-1847`), `sft_actgra_init` (`:1848-1865`), `sft_history` 3 rows (`:1866-1870`), `val_step80_summary`/`val_step120_summary` (`:1871-1872`), and **7 of the 9 G10_BBP checkpoints** (`:1811-1818`, steps 15/30/45/60/75/90/105 are constants `source:"phase_a_container1_live"`; only steps 80 and 119 are recomputed via `_bbp_from_saved_adapter`). `REPORT.md:65` discloses the two-container recovery only at a high level; results.json flags provenance only on `actgra_init.stage` / `selected_sft_reason` / the BBP `source` field, not per carried-forward metric, and PREREG (locked pre-execution) contains no two-container addendum. `total_tokens_accounted=106787` (`:2971-2982`) therefore silently excludes all Container-1 SFT tokens.

These are undisclosed/under-disclosed prereg deviations affecting interpretation of the G5/G6/G10 accounting and the "9 live checkpoints" / "119-step SFT" narrative.

### P2 findings (minor / hardening)
- **P2-1** `build_round5_splits` (`modal_round5_h200.py:563`) enforces only 3 pairwise intersections (SFT/CISPO/Val); `eval_task_ids` never enters the check, yet `PREREGISTRATION.md:52` and `REPORT.md:55` / `results.json:g2.pairwise_disjoint_verified` claim "**4-way** pairwise task-ID disjointness (SFT, CISPO, Val, Eval) verified". No actual leak exists (§A1 confirms eval IDs are a disjoint `fresh_s*` namespace), but the "4-way verified" claim is not code-backed.
- **P2-2** `verify_stage4_corpus_integrity_and_zero_leak` (`:365-381`) scans only 2 of 6 shards (`stage4_combined_sft.jsonl`, `stage4_train_tasks.jsonl`); the 4 individual SFT shards are only SHA/size-checked (`:335-349`), not content-scanned. The "3,317 rows scanned" claim relies on `stage4_combined_sft.jsonl` being an exact concatenation.
- **P2-3** `REPORT.md:69` "grpo_dead_zone_rescued_frac **climbed cleanly** 0.00%→1.05%→2.43%→3.76%" — actual 8-step series is non-monotonic (step 4 = 0.51% after step 3 = 1.05%; step 7 = 2.63% before 3.76%); cosmetic spin, endpoints/mean are correct.
- **P2-4** `REPORT.md:73` phrases "54 VERIFIED_EARLY_HALT at k=1" while `riccati_hidden.halt_reasons.VERIFIED_EARLY_HALT = 73`; the 54 value is actually `k1_early_halt_sentinels`. Terminology ambiguous (numbers themselves consistent).
- **P2-5** `simulated_submission/submission_ft_lean.yaml:82` is `submission_stage: "simulated-round03-stage3"` with `result.value: 36.67` (Round-03 pass@4); it is not aligned to the Round-05 headline (54/69/73/80). Disclosed in `notes`/`limitations` (`:76-77`) and structurally schema-valid, so non-blocking, but the `G10` "check_submission_readiness.py PASS" is a structural gate on a stale manifest. (That script cannot be executed here: `import yaml` → `ModuleNotFoundError`, no PyYAML; I replicated its checks manually — all clean.)
- **P2-6** `verify.py:41` `HOST_PATH_RE` matches only `/home/…`, `/Users/…`, `[A-Za-z]:\\Users\\` and `:599` applies it only to results.json (plus REPORT/INDEX/README in doc parity) — it does not cover PREREGISTRATION.md, modal_raw.json, or source files, and misses `/root/`, `/workspace/`. Hydra-wide scan found 0 occurrences (§A7), so no leak, but coverage is partial. `validate_doc_parity` coverage thinness is covered under P1-1.

---

## C. Summary of what was exercised
Recomputed from source JSON with real `python3 -B -` output: all headline metrics, Wilson CIs, tier/seed/subfamily partitions, 198-proof axiom audit, exact/one-sided McNemar vs both sealed baselines (overall + per-tier), deep results↔modal_raw parity, NVML/spend/VRAM/retention arithmetic, CISPO 8-step telemetry, Riccati counts, entropy-fix correctness, benchmark regeneration & fingerprint, hygiene scan. Executed `verify.py` (PASS, 24/24) and `test_round5.py` (7/7 OK). No P0-class defect found: no fabricated numbers, no test leakage, no forbidden-axiom/zero-escape breach in solved proofs, no broken math, no secret/host-path leak, zero tampered bytes (SHA bindings correct). The defects are in **verifier integrity** (tautological gates / skipped raw cross-verification) and **preregistration/provenance disclosure**.

```
VERDICT: NEEDS-FIX
COUNTS: P0=0 | P1=2 | P2=6
```

session_id: local-c34da26451eacd8193a6edf02fad9d9211e6f6e4f1c7fd3e0ab59240c382e0a7
