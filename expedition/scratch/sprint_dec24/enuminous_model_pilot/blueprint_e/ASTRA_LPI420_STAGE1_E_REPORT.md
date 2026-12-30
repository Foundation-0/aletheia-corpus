# VERDICT: CHECKPOINT_RESUME_NEEDED

## LPI-420 · Blueprint E · 29 December 2026 UTC

**Stage 0 is complete and reusable. Stage 1 must restart from its first calibration trial.** The locked 3,600 s alarm interrupted a seeded RSI proposal before the calibration freeze. The worker exited with status 1. Its only exception was the scheduled timeout. All four atomic adapter checkpoints passed post-exit verification. There was no OOM, unexpected code fault, host-guard timeout or measured gate failure. No second launch was made.

### Integrity and launch

The [SOP-12 preregistration](../../../../verification/AUDIT_LOG.md#L11725) at lines 11725–11799 predates the first GPU call. All pins and the parsed gates object matched exactly. The current instruction specifies the pilot source digest, resolving the earlier dry-run stdout discrepancy at lines 11801–11803. No additional preregistration was necessary. The pilot recorded live preflight at [line 11805](../../../../verification/AUDIT_LOG.md#L11805) at 07:44:17.452939 UTC.

| Object | SHA-256 |
|---|---|
| `stage1_e.json` | `787e99388c02011c2d480abc1ec418cb0b5babbc607ebb75ca3a13b503e6030d` |
| `pilot_e_stage1.py` | `1eb05257078cae65292b0d87ec6778acbbf54ee7f9e0d7bd7ca54ce54b901e5d` |
| `cat stage1_e.json pilot_e_stage1.py` | `49c7d46b70bbc6d36b5093df98226020dc14300bad6a520f3cba74496b90fe8c` |
| `partitions_e.json.gz` | `13c980f30bff3c71472ec028200f13460820210ff6002f40df9ac35043f4c59e` |
| `zoo_replay_e.py` | `8b2ecab58246854d10e4c5a5cd315c60352e2aab68f2572d680b872a2d78611f` |
| `SHA256SUMS_E` | `8ab29984cdf171106aed846a282c6456ceeb53ff0242deb74522d673135df9d8` |

The NVIDIA GeForce RTX 3080 Laptop GPU had 8,192 MiB total, 2 MiB in use and 0% utilization. Launch MemAvailable was 18,920,364 KiB (18.044 GiB). The 300 MiB and 12 GiB preconditions passed. K-06 required an idle GPU and 10 GiB available memory with a 3,660 s outer timeout. The run used the requested `python3 -I -B` guard, `CUDA_VISIBLE_DEVICES=0`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True` and `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_e_stage1.py --run --timeout 3600`. Both Hugging Face offline flags and `PYTHONDONTWRITEBYTECODE` were 1.

### Runtime and stopping point

| Phase | Wall time (s) | Peak reserved MiB | Peak sampled board MiB | Last durable result |
|---|---:|---:|---:|---|
| K-06 invocation including preflight and teardown | 3,602.214912 | unavailable | 6,273 | Exit 1 at 08:43:58.718725 |
| Stage 0 training | 1,240.246711150976 | 4,308 | 4,529 | Four adapters, 880 optimizer steps |
| Stage 1 calibration | ≈2,336.23 | unavailable | 6,273 | No freeze |
| Stage 2 held-out | — | — | — | Never entered |
| Export and cold reload | — | — | — | Never entered |
| Independent CPU replay | — | — | — | Missing inputs |

The guard started at 07:43:56.503813. The pilot arms `SIGALRM` before preflight. Stage 0 time comes from `adapters_e.json`. Stage 1 time estimates the interval from the final receipt mtime (08:05:00.277800) to guard start plus 3,600 s. It includes the stage transition and omits the small guard-to-alarm startup offset. The worker never emitted its exact Stage 1 timer or peak reserved memory. **Immediate and repeat exit checks both returned `2 MiB, 0 %`**, below 50 MiB. This is a board reading. The final allocator counter was never recorded.

```text
pilot_e_stage1.py:141  gpu.stage1(witness, device)
gpu_e.py:218,208       calibrate_model -> search
search_e.py:186,148,119  full RSI seed sweep -> proposal -> evaluate
gpu_e.py:202           scorer.nll()
modeling_e.py:197,95   forward_hidden -> Qwen2 self_attn.o_proj -> F.linear
pilot_e_stage1.py:156  TimeoutError: Blueprint E reached its run timeout
guard_rc=1 start=1798530236.503813 end=1798533838.718725
```

The [search order](search_e.py#L163) establishes that both 168-proposal deterministic sweeps, fixed uniform merge and the 125-point global grid ran before interruption. At least 461 of 1,721 proposals completed. The traceback places the interrupted call inside RSI, before the paired uniform sweep for that seed. The seed index, coordinate, exact completed count, winner, objective values and trace were in memory only. [Stage 1](gpu_e.py#L212) writes its single checkpoint after search and replay. Zero Stage 1 proposals are reusable.

### Durable evidence and resume

All paths below are relative to `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/`. The CPU-only postcheck used `get_adapters(load=True)`, validated both contract pins and rehashed all four files. Each contains 392 finite BF16 tensors with the expected keys and 18,464,768 parameters across 28 layers and seven projections per layer. Training used rank 16, alpha 32, seed 420, learning rate 0.0002 and eight microbatches per optimizer step.

| File | Steps | Examples | Sequence tokens | SHA-256 |
|---|---:|---:|---:|---|
| `adapters/math.pt` | 160 | 1,280 | 287,641 | `b86b1a0be6c009954c201ceff1c4b06971d96cd5bb8ca2b194793fe3b8049752` |
| `adapters/sci.pt` | 160 | 1,280 | 121,621 | `9e2870f6d02d46b4ae62badd2885c1e76adb5a172852900817fee698853d6368` |
| `adapters/code.pt` | 120 | 960 | 107,572 | `0c02644efce00521ea3bcbf3717e6924b3875bfc12cd07d4fac527df517a6e05` |
| `adapters/joint.pt` | 440 | 3,520 | 516,834 | `036d3980105e5549d9a6062606403152d10ad0735b0555dce74c67d3ff132845` |
| `adapters_e.json` | 880 | 7,040 | 1,033,668 | `8b1ac789f3852107bb25313062e2fcf0f4220b657d0901a39ddc2f4bad673bb8` |
| `live_e_20261229T074356Z.log` | — | — | — | `448ea5fe2e518bc4fcb739f22fa07e93cf46d08946a976506d50a7f6313fada3` |
| `live_e_20261229T074356Z_nvml.csv` | — | — | — | `ac3732dd8108e40f6031f682040632c62bea571736225766a12604bd0df29803` |

### NVML board telemetry

| Observation window | `nvml_avg_power_w` | Wh | `energy_j_per_tok` | `energy_tok_per_j` |
|---|---:|---:|---:|---:|
| Sampled attempt | 73.019342 | 72.756827 | — | — |
| Stage 0 estimate | 65.797838 | 22.668209 | 0.07894755 | 12.666638 |
| Stage 1 partial estimate | 77.077082 | 50.019301 | — | — |
| Teacher and export prefill/decode | — | — | — | — |

Supplemental `nvidia-smi` sampling recorded 3,587 board power readings from 07:44:11.758025 through 08:43:58.815477 UTC, before model loading through teardown. Trapezoidal integration over 3,587.057451 s gives 261,924.576 J. **`energy_wh_run` is 72.756827 Wh for that sampled window only.** The first 15.25 s of guard startup and preflight were unsampled. No extrapolation, idle subtraction, CPU energy or wall-socket measurement is included. Stage estimates interpolate power at the timing boundaries above and exclude surrounding samples.

Stage 0 ratios divide estimated training energy by all sequence tokens including prompts and repetitions, reconstructed on CPU with the locked tokenizer, training rows and schedule. Total search tokens are unknown. Whole-run per-token metrics and Gate 5 inference measurements are unavailable.

### Held-out coverage

**0/17 NLL and KL arms and 0/7 greedy arms completed.** Dashes mean unmeasured. No test result can be inferred from calibration. The remaining Rotation arm depends on the missing raw versus orthogonalized choice. The seventh greedy arm is one of the five full-search seeds, selected by feasible calibration TURTLE with ties going to the lowest seed.

| Locked arm | GSM8K NLL | ARC NLL | MBPP NLL | Macro NLL | General NLL | Forward KL |
|---|---:|---:|---:|---:|---:|---:|
| `teacher_28l` | — | — | — | — | — | — |
| `joint_lora` | — | — | — | — | — | — |
| `uniform_merge` | — | — | — | — | — | — |
| `global_3param` | — | — | — | — | — | — |
| `gain_shuffle_null` | — | — | — | — | — | — |
| `rsi_zoo_det_28l` | — | — | — | — | — | — |
| `ablation_raw` or `ablation_orth` | — | — | — | — | — | — |
| `rsi_zoo_full_28l_0` | — | — | — | — | — | — |
| `rsi_zoo_full_28l_1` | — | — | — | — | — | — |
| `rsi_zoo_full_28l_2` | — | — | — | — | — | — |
| `rsi_zoo_full_28l_3` | — | — | — | — | — | — |
| `rsi_zoo_full_28l_4` | — | — | — | — | — | — |
| `uniform_search_0` | — | — | — | — | — | — |
| `uniform_search_1` | — | — | — | — | — | — |
| `uniform_search_2` | — | — | — | — | — | — |
| `uniform_search_3` | — | — | — | — | — | — |
| `uniform_search_4` | — | — | — | — | — | — |

The three domain NLLs use assistant content only, 150 rows each. General NLL and forward KL cover 48 C4 English validation and 48 WikiText-2 raw test windows of 128 tokens. No raw–orthogonalized difference, five-seed means, dispersion, paired wins or bootstrap bounds exist.

| Greedy arm | GSM8K exact /150 | AI2-ARC exact /150 | MBPP executable /150 | Macro % | Chat /12 |
|---|---:|---:|---:|---:|---:|
| `teacher_28l` | — | — | — | — | — |
| `joint_lora` | — | — | — | — | — |
| `uniform_merge` | — | — | — | — | — |
| `global_3param` | — | — | — | — | — |
| `gain_shuffle_null` | — | — | — | — | — |
| `rsi_zoo_det_28l` | — | — | — | — | — |
| `rsi_best_seed_28l` | — | — | — | — | — |

The [six-prompt rubric](chat_e.py#L88) uses `apply_chat_template`, greedy decoding and a 160-token cap. Each prompt earns 2 for the full check, 1 for a specified near miss and 0 otherwise. No transcripts or representative model outputs were generated.

| Prompt | Full check | Partial check |
|---|---|---|
| Notebook change | $4 with no disallowed competing amount | Standalone 4 and “change” |
| `count_vowels` | Extracted function passes six sandbox cases | Plausible function with the specified lowercase or vowel check |
| Blue sky | Rayleigh | Scattering, wavelength or blue light |
| Librarians | Sam and “not a librarian” | Sam, librarian and punctual |
| Bike lane | Council, bike lane/path, Main Street, 400 and April in one sentence without listed contradictions | Council, bike lane and Main Street |
| Primary colors | Three lines numbered 1–3 with red, blue and yellow | All colors present |

### Preregistered scorecard

The MBPP **reference** prerequisite passed ≥98% in each partition. Official train was 373/374, locked train 372/373, calibration 24/24 and test 149/150. Failures were task 927 on both training sets and 123 on test. These counts concern reference programs only. `mbpp_reference_e.json` SHA-256 is `b187823bda20ec4629990ab76647f3f309fd2d6b758dbc50c929a664417ffb0b`.

| Test | Locked requirements | Outcome |
|---|---|---|
| Calibration | Each domain gain ≥0 and KL ≤0.05 for deterministic and all five RSI endpoints. TURTLE scale 0.02 nats | Unresolved |
| 1 · Teacher | Deterministic and five-seed mean NLL gain and paired lower bound >0 in all three domains, sorted index 49 of 2,000 replicates. Deterministic macro accuracy gain ≥2 pp, every domain ≥−1.5 pp and chat ≥ teacher | Unevaluated |
| 2 · Generalization | Deterministic and five-seed mean KL each ≤0.05 | Unevaluated |
| 3 · Uniform merge | Deterministic macro NLL gain >0 and Post156 pass | Unevaluated |
| 3 · Uniform search | Five-seed mean macro gain >0 and Post156 pass with ≥4/5 strict paired wins | Unevaluated |
| 3 · Global | Better teacher-relative TURTLE or macro NLL, strict macro NLL gain and ≥2/3 positive lower bounds | Unevaluated |
| 3 · Joint | Better teacher-relative TURTLE or macro accuracy and strictly lower KL | Unevaluated |
| 3 · Shuffle | Strictly better guarded calibration objective and positive held-out macro NLL gain | Unevaluated |
| 4 · Replay | Byte-identical canonical decision from offline CPU replay | No decision |
| 5 · Operations | Vanilla Qwen2ForCausalLM, 1,543,714,304 parameters, `trust_remote_code=False`, verified attribution, merge error ≤1e−5, reload error ≤1e−4, prefill and decode ratios ≥0.98 each, valid positive NVML J/token for both models and phases, peak reserved ≤7 GiB, zero exit allocation and zero new workspace weights | Workspace passed. Overall unevaluated |

Post156 uses each domain's CAT penalty, TURTLE ≥0.18, three positive groups of three, zero negatives or vetoes, `supported` and `accepted` lineage with three qualifying lineages and no unresolved splits. No held-out CAT, TURTLE or lineage result exists. `freeze_e.json`, `heldout_progress_e.json`, `evidence_e.json`, both pending and published decisions and `measured_replay_verified_e.json` are absent. The isolated `zoo_replay_e.py --measured` step requires those frozen inputs and a published decision, so it was skipped. Evidence and decision SHA-256s are unavailable.

No `Qwen2.5-1.5B-Instruct-RSI-Zoo/` export exists under the release root. There is no exported safetensors path, file or directory digest, cold-reload logit difference or latency result. The base model's 28-layer check passed during preflight. Export parity and zero added inference cost remain unverified.

### Hygiene, Law-4 scope and next steps

The locked manifest passed 20/20 before and after execution. Blueprint E contained no weights, bytecode or `__pycache__`. The full workspace suffix inventory matched the 2,160 pre-existing paths with SHA-256 `89bf5386a28bd0ba25a95d779f1ff30ad7b8ed428c2373010d593105ce248800`. **WEIGHTS=0** under the locked new-path rule.

This attempt establishes recoverable training on one RTX 3080 Laptop GPU. Stage 0 took 20.67 minutes against the scaffold's 9–13 minute estimate. Stage 1 was still running after about 38.94 minutes against a 20–25 minute target. These overruns establish a scheduling risk. They provide no evidence of model benefit, search convergence, cross-family transfer or a performance ceiling.

1. For the next authorized launch, repeat the same integrity, host and K-06 checks with the unchanged `--run --timeout 3600` command. The pilot will verify and skip all four completed adapters. It must recompute calibration. Completion within a fresh hour remains uncertain.
2. Have an independent cross-family Why-Peel reviewer separate runtime cost from search quality. Once the freeze exists, inspect its patch and scoring times, cache hits, acceptance by pass and paired seed trajectories. Keep the original held-out split sealed until the locked evaluation.
3. After a measured decision and byte-identical replay, compare raw versus orthogonalized gains, joint and shuffled controls, paired RSI versus uniform deltas, and greedy accuracy versus NLL. Preregister any changed search budget or checkpoint design separately.
