# `WC_SPEC_MODAL_DAY2_RECEIPT` — Live Modal `1x H100` Day-2 `R_lex` + Server-Free `OfflineGRPO` + `P4` LoRA + `Riccati K=2` REPL (`Foundation-0/wc-spec`)

- **Worker:** `spec-modal-day2`
- **UTC Timestamp:** `2026-12-03T08:51Z`
- **Target Repo:** `Foundation-0/wc-spec` (`isPrivate == true`, branch `main`)
- **Commit SHA:** `4cdc08808ba1699f0004cc40f94e0b8823eaa76c` (fast-forward from `203c16b1f5c6`)
- **Issue `#3` Comment URL:** `https://github.com/Foundation-0/wc-spec/issues/3#issuecomment-7372817434`
- **Hardware & Budget Guardrails:**
  - **ZERO local GPU usage (`CUDA_VISIBLE_DEVICES=""` locally).**
  - **Modal profile `mlabs`**, persistent `modal.Volume("wc-spec-hf-uv-cache")` mounted at `/wc_cache`, official HALO image `public.ecr.aws/whitecircle/halo:hopper-1.3.0` (`PyTorch 2.11.0+cu130`, `transformers 5.24.1`, `peft 0.22.0`) + cached live Lean `4.36.0` layer (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release).
  - **GPU & Driver:** `NVIDIA H100 80GB HBM3` (`79.19 GB`), NVIDIA driver `620.70.06`, CUDA `13.0`; `nvidia-smi` power (`n=350` samples): mean `273.86 W`, peak `682.91 W`, `54.01 Wh/run` (`194,435.1 J`, `1.3142 J/GRPO-tok`). *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*
  - **Honest Combined Modal Spend (`<= $4.00` cap, `28.4%` used):**
    1. `ap-jS2N8Gvho5JDmyehUsx8zF` (~`1.0s` circular-import abort pre-model-load): `~$0.0011`
    2. `ap-FBDz5FH2Mkp6DGI78eSedy` (`~325.0s` live `640` Lean `4.36.0` `R_lex` rollouts -> persisted `88`-group server-free `OfflineGRPO` pack `b91a561ce4f45df2...` on `/wc_cache`): `~$0.3566`
    3. `ap-tAqNnOpajZY4UO5fq0d1qC` (`709.98s` reusing persisted pack -> `P3` bench, `P4` init, `91`-step `OfflineGRPO + P4`, `120`-task `K=1` & `K=2` REPL + `Riccati` eval): **`$0.7790`**
    - **Combined Total:** **`$1.1367 <= $4.00`** (`1,035.98s` total GPU wall-time @ `$3.95/hr`).
  - **Zero weights committed (`WEIGHTS=0`; Day-2 LoRA saved only at `/wc_cache/checkpoints/gemma4-e4b-day2-offline-grpo-p4-s42`, pack at `/wc_cache/packs/day2_ground0_offline_grpo_s42.jsonl`), zero secrets/host paths/CRLF/pycache.**

## 1. Deliverables Shipped (`10` files, `54.14 KiB` pushed, `results.json = 20,455 B << 100 KB`)

1. `experiments/INDEX.md` & `experiments/round_02_day2_offline_grpo_p4_repl/{PREREGISTRATION.md, REPORT.md, results.json, verify.py}` — full `weft-loom`-rigor experiment folder (`prereg_sha=4c655864...`, `report_sha=ed5eda61...`, `results_sha=cd104278...`, `verify_digest=3e4c0d1fe3b1070d...`).
2. `infra/modal_day2_offline_grpo.py` — single-container frugal Modal `1x H100` (`timeout=1800`) Day-2 runner (`BOS=2` `1,076/1,076` `0` violations, Day-1 SFT reuse, live Lean `4.36.0` `R_lex`, server-free `OfflineGRPO`, `P3`/`P4`/`P5`, `nvidia-smi` power sampling).
3. `src/wc_spec/data/ground0_rlvr_tasks.py` — `0`-leak verified standalone `ground0` RLVR pack builder (`64` tasks = `16/tier`, `0` AST & `0` 13-gram overlap vs `120` held-out tasks, `pack_fp=c3648200...`).
4. `src/wc_spec/eval/score_modal_day2.py` — independent local CPU Lean `4.36.0` double-verifier & Markdown/JSON report generator (synced to `results/day2_modal_offline_grpo_metrics.json` and `results/DAY2_MODAL_OFFLINE_GRPO.md`).

## 2. Live Held-Out `120`-Task Lean `4.36.0` Results (`seeds [42, 1337, 2026]`, `fp=5cf85359...`)

- **Modal-vs-Local CPU Lean `4.36.0` Parity:** **`exact_parity = True`** (`100%` match across all Turn-1 & Turn-2 proofs); **`0` forbidden axioms** (`{'Quot.sound': 5, 'propext': 5}`); **`14/14` R5 attacks (`R_lex == 0.0`) + `3/3` live kernel tripwires caught (`0.0%` false-pass)**.

| Condition | Greedy `pass@1` (`120`) | Sampled `pass@4` (`120`) | `T1` (`30`) | `T2` (`30`) | `T3` (`30`) | `T4` (`30`) | Delta vs Day-1 SFT |
|---|---:|---:|---:|---:|---:|---:|---:|
| Day-1 Zero-Shot Base | `0/120` (`0.0%`) | `0/120` (`0.0%`) | `0/30` | `0/30` | `0/30` | `0/30` | `-1` `p@4` |
| Day-1 Post-SFT (`70` steps, `$0.82`) | `0/120` (`0.0%`) | `1/120` (`0.8%`) | `1/30` (`3.3%`) | `0/30` | `0/30` | `0/30` | baseline |
| **Day-2 `OfflineGRPO + P4` (`K=1`)** | **`0/120` (`0.0%`)** | **`4/120` (`3.3%`)** | **`4/30` (`13.3%`)** | `0/30` | `0/30` | `0/30` | **`+0 p@1` / `+3 p@4` (`4.0x`, `+2.5 pp`)** |
| **Day-2 `OfflineGRPO + P4` + `K=2` REPL** | **`0/120` (`0.0%`)** | **`4/120` (`3.3%`)** | **`4/30` (`13.3%`)** | `0/30` | `0/30` | `0/30` | **`+0 p@1` / `+3 p@4` (`+0` Turn-2 repairs)** |

- **Passed tasks (`4` unseen theorems, `5` verified proofs):** `fresh_s42_T1_00`, `fresh_s42_T1_06`, `fresh_s1337_T1_06`, `fresh_s1337_T1_07` (by seed: `42: 2/40`, `1337: 2/40`, `2026: 0/40`).
- **Behavioral & Error Breakdown (`480` Turn-1 proofs):** `R1=0`, `R2=0`, `R5=0`, `sorry=0`, `Mathlib=0`, `prose=1`, `omega=78`, `simp_only=85`, `induction=147`, mean chars `332.5 -> 272.9`; top compile error = `unknown_identifier_or_lemma` (`200/475` Turn-1, `154/468` Turn-2).

## 3. Live H100 `P3`, `P4`, `P5` Metrics & Honest Obstructions

- **`P3` (`PrefixHoistCache`, `L0..9` frozen):** `opt` rejected, `prompt_prefix_max_diff = 0.0`, `cache_hit_repeat_max_diff = 0.0`, `upper_grad_rel_diff = 2.1e-4`, `GRPOTreeSpec` token cut **`3.73x`** (`3,136 -> 840`); **obstruction:** Python `copy.deepcopy(DynamicCache)` + `batch_repeat_interleave(8)` gave `0.163x` wallclock (`446.5ms -> 2,739.4ms`) on short `P=328` prompts (motivates zero-copy kernel tree attention from `wc-opti`).
- **`P4` (Gauge-Whitened Tangent-Nullspace LoRA):** `25,280,512 / 7,966,381,344` (`0.317%`) trainable, `0` non-LM / frozen `L0..9` / `L15+` `k/v`, `96` ZCA spaces, `64` Weft writers, `max_qr_orth_err = 6.60e-08 < 1e-6`, `step0_b = 0.0`, live BF16 NS leak cut **`57.6x`** (`0.001943 -> 3.37e-05`), `max_eta_post = 1.33e-4 <= 1.25e-3` (`max_s_eta = 6.6e-5`); **obstruction:** live `max_post_step_nullspace_leak = 6.28e-5` and `max_radial_cos = 2.55e-5` hit BF16/high-kappa floor vs `< 1e-6` synthetic `d=48` bar.
- **`P5` (`R_lex` + `OfflineGRPO` + `Riccati K=2`):** `640` live `ground0` rollouts (`512` T1 -> `59` verified across `20/64` tasks; `128` T2 -> `3` verified) -> `88` server-free `ADAPTERS_OFF` groups (`21` mixed verified, `8` deg dropped, `verified_dominance_ok=True`, `sha=b91a561ce4f45df2...`); `91` valid GRPO steps (`14` BF16 non-finite grad steps skipped safely, `147,951` tok @ **`433.6 tok/s`**, loss `0.1190 -> -0.1525`, KL `0.00008 -> 0.06709`, peak VRAM `42.54 GB` alloc / `75.46 GB` res, `BOS=2` `1,076/1,076` `0` violations); live `Riccati` halted `120/120` at `K=2` (`mean_rho=0.0401 < 0.618`, `mean_G3=1.044`, `60%` compute saved vs `K=5`; **obstruction:** `T4` `mean_rho=0.0` due to `max_length=768` truncating `T4` Turn-1/2 suffixes).

## 4. Verification Gates

- **`experiments/round_02_day2_offline_grpo_p4_repl/verify.py`:** `5/5` bit-identical PASS (`3x -I -B`, `-I -O -B`, `-I -B -W error`; digest `3e4c0d1fe3b1070d3f44d4602501b34a43d241ce309926831cbba00ab607f429`).
- **`tests/test_spec_v1.py` & `tests/test_spec_synth_v2.py`:** `5/5` bit-identical PASS each (`072399255ba65f4b...`, `74da72e637662c70...`).
- **`scripts/check_submission_readiness.py`:** `PASS` (`55` files, `775,956 B`, `0` errors).
- **`aletheia audit-check --safety-scan --include-host-hygiene`:** `PASS` (`55` files, `28` `.py`, `5` `.json`, `0` findings, `0` leaks, `0` pycache, `0` CRLF, `0` bare asserts).
