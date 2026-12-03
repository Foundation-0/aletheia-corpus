# Receipt: `spec-r4-t2-recovery` — `Foundation-0/wc-spec` Round 04 (`EXP-HALO-R4-T2-RECOVERY`)

- **Worker:** `spec-r4-t2-recovery`
- **Repository:** `Foundation-0/wc-spec` (`isPrivate=true` verified)
- **Git Commits (`main`, pushed `dfaac9e..436264c`):**
  - Pre-execution preregistration lock: `73effc3` (`PREREGISTRATION.md` `sha256:c9b61f32418a91103182622aa53b3396fd9a7d04463227be0205ab5ea23fb2e6`)
  - Round-04 full bundle + docs: `436264ce676b72ea8992830fa0ff658fca18ec7a` (`results.json` `sha256:b9452e67929488a2cd38b9f238dac5a99a1a6c8d6616b2286882ae9052c8aa26`, `34,024 B < 100 KB`)
- **Issue Signpost:** `Foundation-0/wc-spec#1` (`#issuecomment-7383047371`)
- **Immutability Preserved:** `experiments/round_01_*`, `round_02_*`, `round_03_gemma31b_stage3/`, `wc-spec-scale-cache:/hf`, `/corpus_stage3/`, and `/stage3_runs/round_03_gemma31b/` 100% untouched. Round-04 SFT adapter stored ONLY at `wc-spec-scale-cache:/stage3_runs/round_04_t2_recovery/sft_adapter` (`WEIGHTS=0` in git).

## Forensic Diagnosis of Round-03 `T2` Collapse (`6->1`) & `G6` Halt
1. Round-03 SFT (`700` `T2` items) contained **`0` `QRat` proofs** (despite `/corpus_stage3/base_sft_chat.jsonl` holding `78` compact `QRat` proofs), **`0` `Int.mul_nonneg_of_nonpos_of_nonpos`**, **`0` `Int.natCast_nonneg`**, and **`104/138` (`75.4%`) truncated mid-proof fragment `Context`s**; frontier teachers also solved `0/20` on 6 nonlinear `T2`/`T4` train-only subfamilies.
2. `149` steps @ `lr=5e-5` over-sharpened SFT (`loss=0.0615`, `8,675` Weft clamps), collapsing entropy (`pass@1 == pass@4` on `T2/T3/T4`) and halting static off-policy `OfflineGRPO` at Step 3 (`ent=0.0`).
3. Round-03's 1-line `<analysis>` stub and `v1` cheatsheet omitted 37 verified Pure-`Init` Lean `4.36.0` `Init` polynomial-expansion / `Int.le_total` / `Int.mul_nonneg_of_nonpos_of_nonpos` / `Int.natCast_*` / `generalizing acc` patterns.

## Measured Round-04 Results (`1x NVIDIA H200`, `$3.7444 <= $4.50`, `100.0%` Modal/Local Lean `4.36.0` Parity)
- **Headline (`120` unseen Pure-`Init` theorems, `fp=5cf85359603e9b0c...`, `selected_stage=sft_fallback`, `1` train run `seed=42` / `3` eval seeds):**
  - `1`-turn `pass@1 = 38/120` (`31.7%`, `[24.0, 40.5]`, `-2` vs R03 `40/120`, vs `DeepSeek-V4.1-Flash` `1`-turn `50/120` matched budget)
  - **`pass@4 = 51/120` (`42.5%`, `[34.0, 51.4]`, `+7` vs R03 `44/120`, `+30.0 pp` vs R02b `15/120` — NEW RECORD)**
  - `2`-turn `Riccati K=2 REPL = 48/120` (`40.0%`, `[31.7, 48.9]`, `+10` rescued, `-5` vs R03 `53/120`, `+23.33 pp` vs R02b `20/120`)
  - **Combined `p@4 | K=2 = 60/120` (`50.0%`, `[41.2, 58.8]`, `+5` vs R03 `55/120` — NEW RECORD; unmatched budget vs `DeepSeek-V4.1-Flash` `1`-turn `50/120`)**
  - Sampling diversity restored: `mean_unique_turn1_proofs_per_task = 3.192/4`, `0` Mathlib tactic hallucinations (`480` samples), `uses_le_total = 47`, `uses_mul_nonneg_nonpos = 43`.
- **Per-Tier (`p@1 / p@4 / K=2 / p@4|K=2` out of `30`):**
  - `T1 = 12 / 13 / 17 / 17` (`+1` `K=2` vs R03)
  - `T2 = 3 / 8 / 4 / 9` (`4x` R03 `K=2`, `+8` `p@4` vs R03 & `+3` above R02b zero-shot `5/30`, `9x` `p@4|K=2` vs R03; `t2_int_quad_nonneg 0->1/3/2`, `t2_qrat_add_comm 0->2/5/2`)
  - `T3 = 11 / 16 / 12 / 17` (`-12` `K=2` vs R03 due to `80`-step `T3` undertraining [`144` vs `~390` examples], though `t3_acc_monotone_lb` unlocked `0->1/2/2`)
  - `T4 = 12 / 14 / 15 / 17` (new record: `2x` R03 `p@1`, `+3` `K=2`, `t4_shear_trace_conjugacy 0->6/6` `p@1`, `t4_sym_bilinear_curl_zero 0->0/2/3`)
- **Phase-A SFT & Phase-B Online GRPO Probe:** `80/80` SFT steps (`lr=2.5e-5`, `loss 2.9027 -> 0.1389`, `993.31s`, `5,140` fragment contexts rejected, `78` `QRat` recovered, `val_seeds=[119,120]` disjoint `6/30`, retention `+0.21 pp` / `0.00 pp` drop). Phase-B generated `192` live `T=0.7` rollouts (`40` verified incl. `17` `T2`, `7` active groups, `0` escape breaches) before frugal cutoff cleanly selected `sft_fallback`.
- **Kill Gates (`G1–G10`, `Law 4: N0`):** `G1/G2/G3/G4/G7/G8/G10 = PASS`; `G6 = PASS_SAFE_FALLBACK`; **`G5 = FAIL`** (`geometry_passed=True` & live `L15_q_proj` FP64 bench `nullspace_leak=3.645e-09 < 1e-6`, ONLY VRAM headroom `46.365 GB <= 50.0 GB` failed due to `bs=12/4`); **`G9 = FAIL_PRIMARY_EFFICACY`** (spend `$3.7444 <= $4.50` & retention `+0.21 pp` PASS, missed `T2 K=2 >= 10`, `p@1 >= 46`, `K=2 >= 60`). Riccati `max_length=768` prompt truncation disclosed (`INVALID_TRUNCATION_ARTIFACT_PROMPT_EXCEEDS_768_TOKENS`; patched to `2048` post-run in `infra/modal_round4_t2_recovery.py`).
- **NVML Hardware Energy (`telemetry_complete=True`, `5,879/5,879` samples, `0` fails):** `432.54 W` avg (`706.92 W` max), `356.7119 Wh` (`1,284.16 kJ`), `5.9020 J/tok` / `0.1694 tok/J` (`217,582` tokens accounted). *Disclaimer: Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*

## Verification & Audits
- `experiments/round_04_t2_recovery/verify.py`: `3x -I` bit-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), `4` live CPU R5 suites (`14/14+3/3`, `18/18`, `6/6`, `7/7`), **`84` in-memory R5 negative controls**, **`99/99` (`100.0%`) `aletheia mutate` kill rate (`survived: 0`)**, `aletheia audit-check --scripts` **`r4=1/1`, `0` findings**.
- `round_01`, `round_02`, `round_02_scale_ladder`, `round_03_gemma31b_stage3` `verify.py`: ALL PASS untouched.
- `tests/test_round4_t2_recovery.py`: PASS (`2/2`); `scripts/check_submission_readiness.py`: PASS (`WEIGHTS=0`, `92` files).
- Modal raw artifact archived locally (not in git): `$HOME/Projects/expedition/scratch/round4_t2_recovery_modal_raw.json`.
