# VERDICT: KILLED_STAGE1

## LPI-420 · Blueprint D · Qwen2.5-1.5B-Instruct, 28 → 22 layers

**The five-seed RSI mean failed the L2 control on all three studies.** Its macro loss was 1.7429538235310211 nats against 1.6858288577935938 for L2. Each study also showed worse KL and NLL. This was the only failed endpoint comparison. Deterministic RSI passed all three controls, including a 0.04822325914839017-nat improvement over L2. The [offline replay](checks_gpu/replay.log) reproduced the decision byte for byte.

All four Post156 comparisons passed. The exported model achieved 1.2512× prefill and 1.2271× cached decode speedups with 18.19% fewer parameters. Both cold reloads matched the folded reference exactly. The all-gates rule leaves the checkpoint local and ineligible for Stage 2.

Both endpoints must pass every required comparison. The seeded search must also win at least four of five paired comparisons against each main control. Every operational and integrity check must pass.

| Endpoint | ShortGPT | Uniform | L2 norm | All three |
|---|---|---|---|---|
| rsi_det_22l | PASS | PASS | PASS | PASS |
| rsi_full_22l | PASS | PASS | FAIL | FAIL |

| Gate family | Measured result | Status |
|---|---|---|
| Paired seed wins | 5/5 vs ShortGPT, 5/5 vs uniform | PASS |
| Quality including Post156 | Both endpoints and seed counts | FAIL |
| Operational | 13/13 gates | PASS |

## Preregistration and verification

The [audit entry](../../../../verification/AUDIT_LOG.md#L11723) was appended at 2026-12-29 05:33:41 UTC and verified with a literal search for the concatenation hash before the first GPU query. The only protocol change concerned folding parity. The FP32 linear test has a 1e-5 promotion limit and retained its tighter 1e-6 dry-run check. BF16 rounds at different points in the two compute paths, so their finite discrepancy is recorded without a magnitude threshold. Cold reload still compares the same folded weights at 1e-4.

| Frozen input | SHA-256 |
|---|---|
| `partitions_d.json.gz` | `f91c75299e7d6ecba7b2c38d82df37fb82562f09f7dc524c3965dbe50edb7921` |
| `pilot_d_stage1.py` | `0d50c74d0379c3f3de3e5cf9019b2726088fc4aea6b39f048b61c5300ba4b951` |
| `stage1_d.json` | `cbf2884fdc4b0367341a1f8f3ca10e7e7f9824a07348c26b13915a7dc5de1d88` |
| `zoo_replay_d.py` | `ed6da9f3e13643da789b25269c1b5396683a02322b416e2fd60b91ee55275f54` |
| Raw stage1_d.json + pilot_d_stage1.py, no separator | `62d26dc31720c154de7271980f6374daaaa3f5ff1a8942cadd796eb85080826d` |
| SHA256SUMS_D | `170189dc84dd86a9a9c95fe553e093076a5a791c1a2f3aeed99b7c1318d5d1e3` |
| External CPU receipt manifest | `c5a3615c5e3d8a492a580d2923d259b70960f6b2d5b75ab6a439db2f482d4e20` |
| Teacher safetensors | `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee` |

Teacher revision `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`, RSI `a306a7b14051dbb2e2cb6b2c0077c185e070bad8`, Post156 `12907c58c851b70be7a4d9c62547b9feacfb6bfe`. The CPU suites ran offline with CUDA hidden. The R4 driver ran from an identical external copy with links to the original scripts so its outputs stayed outside Expedition. The original JSON files under `checks/` document the earlier scaffold. [Current CPU hashes](checks/SHA256SUMS_CPU_D) resolve under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l`. The temporary CPU directory was cleared for the fresh launch and the same receipt bytes restored there after the runner created its output root.

| CPU check | Result |
|---|---|
| AST function coverage | pilot_d_stage1.py × 58, zoo_replay_d.py × 16 |
| Unresolved names / signature errors / bare asserts / stdout IPC hazards | 0 / 0 / 0 / 0 |
| Corrupt base before Torch | Rejected in both public modes |
| FP32 linear max absolute error | 3.5762786865234375e-07 |
| Tiny BF16 runtime vs folded / cold reload | 0.001953125 / 0.0 |
| KL/NLL vs FP64, maximum absolute error | 3.4223410604484333e-07 |
| Synthetic measured replay | 1260 calls, altered export REJECTED |
| Prior / new logical locks and 64-byte overlap | 13 / 4 and 0 overlaps |

| R4 suite | Byte identity | SHA-256 | Seconds in normal / optimized / warnings-as-errors | RSS KiB in same order |
|---|---|---|---|---|
| dry | 3/3 | `b9190882701b9b864feb1e916d78ec8ff97904d578dc00f47d044c0a321e2db7` | 2.318538 / 2.323006 / 2.316713 | 183444 / 183496 / 183616 |
| zoo | 3/3 | `120ac92a3bb14c7bc3b9d6a4597f46605cb26e36455bf98a40563e89370309ab` | 0.497914 / 0.500057 / 0.479705 | 42396 / 42604 / 42288 |

## Execution and external telemetry

The guarded run used a 10 GiB available host memory minimum, one idle GPU, expandable allocator segments, offline mode and isolated Python without bytecode. The [one-second trace](checks_gpu/nvml_trace.csv) includes setup and CPU work. Its first sample preceded launch by 0.990 s and its last sample preceded return by 0.873 s. Energy integrates adjacent power readings by the trapezoid rule across the observed interval. It includes idle board power. Later diagnostic checks are outside this trace.

| Measurement | Value |
|---|---|
| GPU | NVIDIA GeForce RTX 3080 Laptop GPU |
| Guarded launch and return, UTC | 2026-12-29T05:33:54.616559751Z to 2026-12-29T05:49:21.772491475Z |
| Shell wall time | 15m27.155s |
| Runner through evidence / completion | 921.7131750969857 / 925.9429740009946 s (limit < 2100) |
| Calibration timing, median / sum | 0.5553168409824139 / 705.7140004454996 s |
| Peak PyTorch reserved | 5429526528 bytes (5.056640625 GiB, limit 6.5 GiB) |
| Search peak reserved | 5429526528 bytes |
| First and last local sample | 2026-12-28 23:33:53.627000 to 2026-12-28 23:49:20.899000 |
| Samples / span / longest interval | 928 / 927.272 s / 1.009 s |
| Board power, min / time-weighted mean / max | 13.22 / 75.405942383 / 80.11 W |
| Integrated board energy | 69921.819005 J (19.422727501 Wh) |
| Peak device memory | 5389 MiB |
| GPU utilization, sample mean / peak | 92.497845% / 100% |
| Temperature, min / peak | 54 / 81 °C |
| GPU before launch / after final checks | 2 / 2 MiB, zero compute processes at teardown |
| Workspace | WEIGHTS=0 new files. 2960 matching regular files and links, inventory SHA-256 `392ecc5ab49af62c97e4c6cf6c6ebaf8347dd9382d3a4925416187d0a6aea674` |
| Manifest | 24 entries passed before and after execution. All 10 CPU receipt hashes passed. |

Trace SHA-256 `3bbb3e8397aaeda345b22cbffa103885dc1efe4d4610565cfec38c86c56b5a45`. The [teardown log](checks_gpu/teardown.log) shows no running processes. The inventory covers the 14 runner suffixes case-insensitively and hashes relative paths, inode numbers, sizes, modification times and change times. The runner independently checked for added weight paths.

## Search and calibration

The 32 WikiText-2 validation windows contain 4,096 input tokens and 4,064 shifted targets. `L_cal = 0.5 × KL(teacher ‖ student) + 0.5 × NLL` in nats. The runner froze 1,253 proposals and seven starts (1,260 scores) before held-out evaluation. Uniform and seeded RSI use the same starting mask per seed and 48 mask plus 48 gain proposals each. Deterministic RSI starts at ShortGPT, tries 64 swaps and then 88 gain changes.

All indices are zero-based in the original backbone. Layers 0 and 27 are fixed. The three acceptance columns show accepted/tried proposals. RSI mask rows are intermediate snapshots of the same searches, so their counts are shared with the full rows. Greedy counts running-best updates within each depth and commits six drops. ShortGPT and L2 each have one heuristic start and no proposals.

| Arm | Dropped layers | L_cal | KL | NLL | Mask | Gain | Greedy |
|---|---|---|---|---|---|---|---|
| teacher_28l | — | 1.2596269094008434 | 0.0 | 2.5192538188016873 | — | — | — |
| shortgpt_22l | 12, 14, 15, 16, 17, 26 | 2.0961155552153157 | 0.8618732314287996 | 3.3303578790018324 | — | — | — |
| l2_norm_22l | 12, 13, 14, 15, 16, 17 | 1.6889978677762498 | 0.4252488984300271 | 2.952746837122473 | — | — | — |
| greedy_22l | 11, 12, 13, 14, 15, 16 | 1.6751855509435243 | 0.4164659062281673 | 2.9339051956588817 | — | — | 56/141 |
| rsi_mask_det_22l | 11, 12, 13, 14, 15, 16 | 1.6751855509435243 | 0.4164659062281673 | 2.9339051956588817 | 6/64 | — | — |
| rsi_det_22l | 11, 12, 13, 14, 15, 16 | 1.6333744769198069 | 0.38140290113910336 | 2.8853460527005104 | 6/64 | 23/88 | — |
| rsi_mask_22l_0 | 8, 13, 14, 15, 16, 18 | 1.856966197281461 | 0.6030634276207556 | 3.1108689669421663 | 9/48 | — | — |
| rsi_full_22l_0 | 8, 13, 14, 15, 16, 18 | 1.8429587458119712 | 0.5915230967992914 | 3.0943943948246515 | 9/48 | 6/48 | — |
| uniform_22l_0 | 6, 7, 10, 11, 16, 20 | 2.3240964755125333 | 1.0871849511214624 | 3.5610079999036044 | 5/48 | 1/48 | — |
| rsi_mask_22l_1 | 9, 12, 13, 14, 15, 16 | 1.6959278462665313 | 0.44181262721256664 | 2.9500430653204956 | 14/48 | — | — |
| rsi_full_22l_1 | 9, 12, 13, 14, 15, 16 | 1.6753558796452654 | 0.42618116297119674 | 2.924530596319335 | 14/48 | 11/48 | — |
| uniform_22l_1 | 6, 10, 12, 13, 17, 18 | 2.105475785847635 | 0.856919385527812 | 3.3540321861674576 | 3/48 | 0/48 | — |
| rsi_mask_22l_2 | 9, 12, 13, 15, 16, 17 | 1.7952211667372384 | 0.543194257880094 | 3.047248075594383 | 10/48 | — | — |
| rsi_full_22l_2 | 9, 12, 13, 15, 16, 17 | 1.7651108854862352 | 0.5167741925351643 | 3.0134475784373063 | 10/48 | 9/48 | — |
| uniform_22l_2 | 7, 8, 9, 14, 15, 17 | 2.1146490533189737 | 0.8600555280566236 | 3.369242578581325 | 2/48 | 0/48 | — |
| rsi_mask_22l_3 | 10, 11, 13, 14, 15, 16 | 1.7405843641753456 | 0.48776541557318964 | 2.9934033127775015 | 9/48 | — | — |
| rsi_full_22l_3 | 10, 11, 13, 14, 15, 16 | 1.704899307135058 | 0.4563069394997506 | 2.9534916747703663 | 9/48 | 13/48 | — |
| uniform_22l_3 | 8, 12, 13, 17, 19, 20 | 2.2732117249915973 | 1.0174801066716286 | 3.5289433433115662 | 4/48 | 0/48 | — |
| rsi_mask_22l_4 | 12, 13, 14, 15, 16, 17 | 1.6889978677762498 | 0.4252488984300271 | 2.952746837122473 | 15/48 | — | — |
| rsi_full_22l_4 | 12, 13, 14, 15, 16, 17 | 1.669387490981621 | 0.40932720781587195 | 2.929447774147369 | 15/48 | 8/48 | — |
| uniform_22l_4 | 4, 10, 15, 16, 19, 24 | 2.410618769601376 | 1.1854299511233968 | 3.6358075880793552 | 7/48 | 0/48 | — |

For calibration the search ledger stores only the scalar objective. A separate guarded pass used the frozen model states and original calibration tensors after decision replay. All 20 final-arm objectives matched the frozen floats exactly. Teacher and component scores come from this pass. These diagnostics did not feed back into search or promotion.

| Five-seed mean | L_cal | KL | NLL | Mask total | Gain total | Layer × drop count |
|---|---|---|---|---|---|---|
| uniform_22l | 2.245610361854423 | 1.0014139845001846 | 3.4898067392086616 | 21/240 | 1/240 | 4×1, 6×2, 7×2, 8×2, 9×1, 10×3, 11×1, 12×2, 13×2, 14×1, 15×2, 16×2, 17×3, 18×1, 19×2, 20×2, 24×1 |
| rsi_mask_22l | 1.7555394884473652 | 0.5002169253433266 | 3.010862051551404 | 57/240 | — | 8×1, 9×2, 10×1, 11×1, 12×3, 13×5, 14×4, 15×5, 16×5, 17×2, 18×1 |
| rsi_full_22l | 1.73154246181203 | 0.480022519924255 | 2.9830624036998055 | 57/240 | 47/240 | 8×1, 9×2, 10×1, 11×1, 12×3, 13×5, 14×4, 15×5, 16×5, 17×2, 18×1 |

### Folded gains for rsi_det_22l

23 of 44 gains differ from 1.0. The mean is 1.0204545454545455, with population standard deviation 0.06934611955632893. Alpha multiplies self_attn.o_proj weights and beta multiplies mlp.down_proj weights. Both projections are bias-free. The exported graph has no runtime gain operations.

| Grid value | Alpha count | Beta count | Total |
|---|---|---|---|
| 0.8 | 0 | 0 | 0 |
| 0.9 | 1 | 6 | 7 |
| 1.0 | 8 | 13 | 21 |
| 1.1 | 13 | 3 | 16 |
| 1.2 | 0 | 0 | 0 |

| Export index | Original layer | Alpha | Beta |
|---|---|---|---|
| 0 | 0 | 1.1 | 1.0 |
| 1 | 1 | 1.1 | 1.0 |
| 2 | 2 | 1.0 | 1.0 |
| 3 | 3 | 1.0 | 1.0 |
| 4 | 4 | 1.1 | 1.0 |
| 5 | 5 | 1.0 | 1.0 |
| 6 | 6 | 1.0 | 1.1 |
| 7 | 7 | 1.1 | 1.1 |
| 8 | 8 | 1.1 | 1.1 |
| 9 | 9 | 1.1 | 0.9 |
| 10 | 10 | 1.1 | 0.9 |
| 11 | 17 | 1.1 | 0.9 |
| 12 | 18 | 1.0 | 0.9 |
| 13 | 19 | 1.1 | 1.0 |
| 14 | 20 | 1.1 | 0.9 |
| 15 | 21 | 1.0 | 1.0 |
| 16 | 22 | 1.1 | 1.0 |
| 17 | 23 | 1.0 | 1.0 |
| 18 | 24 | 0.9 | 0.9 |
| 19 | 25 | 1.1 | 1.0 |
| 20 | 26 | 1.1 | 1.0 |
| 21 | 27 | 1.0 | 1.0 |

## Held-out performance

Each fresh study has 96 rows of 128 input tokens, with 127 scored next-token positions per row. The combined total is **36,864 input tokens and 36,576 scored targets**. KL and shifted NLL use the full vocabulary. L_eval weights them equally. Lower is better. The three seeded families average corresponding rows across five seeds before study aggregation. Macro gives each study equal weight. Values use the saved floating-point precision.

| Study | Arm | L_eval | KL | NLL |
|---|---|---|---|---|
| GSM8K | teacher_28l | 0.734789367661635 | 0.0 | 1.46957873532327 |
| GSM8K | shortgpt_22l | 1.746044994197278 | 1.2633214516849833 | 2.228768536709572 |
| GSM8K | l2_norm_22l | 1.3524101058495772 | 0.8481164776466624 | 1.8567037340524932 |
| GSM8K | greedy_22l | 1.3443366669216277 | 0.8466514966267723 | 1.842021837216483 |
| GSM8K | uniform_22l | 1.862712913522863 | 1.3852256787267487 | 2.340200148318974 |
| GSM8K | rsi_mask_22l | 1.4484215614425253 | 0.955762010481105 | 1.941081112403945 |
| GSM8K | rsi_full_22l | 1.4065799906808445 | 0.9094536605347127 | 1.9037063208269769 |
| GSM8K | rsi_mask_det_22l | 1.3443366669216277 | 0.8466514966267723 | 1.842021837216483 |
| GSM8K | rsi_det_22l | 1.2772790557901876 | 0.7777247724922551 | 1.776833339088119 |
| C4 en | teacher_28l | 1.4849488284801102 | 0.0 | 2.9698976569602205 |
| C4 en | shortgpt_22l | 2.1696151429603 | 0.7352711525243634 | 3.6039591333962377 |
| C4 en | l2_norm_22l | 1.8228835215420762 | 0.3625719632815418 | 3.2831950798026135 |
| C4 en | greedy_22l | 1.8132725402360361 | 0.35448663246584006 | 3.272058448006232 |
| C4 en | uniform_22l | 2.2467362529661954 | 0.8051820229529856 | 3.688290482979404 |
| C4 en | rsi_mask_22l | 1.8855409602690383 | 0.42915214120080697 | 3.3419297793372684 |
| C4 en | rsi_full_22l | 1.8790655611856277 | 0.422073539166548 | 3.3360575832047084 |
| C4 en | rsi_mask_det_22l | 1.8132725402360361 | 0.35448663246584006 | 3.272058448006232 |
| C4 en | rsi_det_22l | 1.8039506416820037 | 0.3440852027624781 | 3.2638160806015293 |
| WikiText-2 test | teacher_28l | 1.4078285928512557 | 0.0 | 2.8156571857025114 |
| WikiText-2 test | shortgpt_22l | 2.2498969982786563 | 0.878049357391523 | 3.621744639165788 |
| WikiText-2 test | l2_norm_22l | 1.8821929459891278 | 0.47454201463255136 | 3.289843877345705 |
| WikiText-2 test | greedy_22l | 1.8665493684467986 | 0.4637243012401482 | 3.26937443565345 |
| WikiText-2 test | uniform_22l | 2.4596071451100587 | 1.073255513005112 | 3.845958777215005 |
| WikiText-2 test | rsi_mask_22l | 1.9644121523657654 | 0.5675689995157938 | 3.3612553052157383 |
| WikiText-2 test | rsi_full_22l | 1.9432159187265912 | 0.5474407316134341 | 3.3389911058397517 |
| WikiText-2 test | rsi_mask_det_22l | 1.8665493684467986 | 0.4637243012401482 | 3.26937443565345 |
| WikiText-2 test | rsi_det_22l | 1.8315870984634204 | 0.432433744658086 | 3.230740452268756 |
| Macro | teacher_28l | 1.2091889296643337 | 0.0 | 2.4183778593286673 |
| Macro | shortgpt_22l | 2.055185711812078 | 0.9588806538669565 | 3.151490769757199 |
| Macro | l2_norm_22l | 1.6858288577935938 | 0.5617434851869185 | 2.8099142304002704 |
| Macro | greedy_22l | 1.6747195252014875 | 0.5549541434442535 | 2.7944849069587216 |
| Macro | uniform_22l | 2.1896854371997057 | 1.087887738228282 | 3.2914831361711276 |
| Macro | rsi_mask_22l | 1.7661248913591097 | 0.6508277170659019 | 2.881422065652317 |
| Macro | rsi_full_22l | 1.7429538235310211 | 0.6263226437715649 | 2.859585003290479 |
| Macro | rsi_mask_det_22l | 1.6747195252014875 | 0.5549541434442535 | 2.7944849069587216 |
| Macro | rsi_det_22l | 1.6376055986452038 | 0.5180812399709398 | 2.757129957319468 |

## Paired comparisons

Positive differences favor RSI. Each delta is the control minus the endpoint, paired by row. Each lower bound is the zero-based sorted draw [49] from 2,000 paired row bootstrap means for ΔL_eval. PCG64 seeds are 42001 for GSM8K, 42003 for C4 and 42002 for WikiText-2. The protocol defines no macro bootstrap. Row-first subtraction can differ slightly from subtraction of reported study means.

For both endpoints, all three metrics must improve strictly in every study and at macro level against ShortGPT, uniform and L2. Macro ΔL_eval must reach 0.05 vs ShortGPT and 0.02 vs uniform, with positive study bounds and passing Post156 for both. L2 bounds are descriptive. Greedy and mask comparisons are diagnostics only.

### rsi_det_22l

| Control | Study | ΔL_eval | ΔKL | ΔNLL | Lower [49] |
|---|---|---|---|---|---|
| shortgpt_22l | GSM8K | 0.46876593840709124 | 0.4855966791927276 | 0.4519351976214547 | 0.4446650416748677 |
| shortgpt_22l | C4 en | 0.36566450127829614 | 0.39118594976188553 | 0.3401430527947067 | 0.3474081162536142 |
| shortgpt_22l | WikiText-2 test | 0.418309899815235 | 0.4456156127334372 | 0.39100418689703237 | 0.3989145929793856 |
| shortgpt_22l | Macro | 0.4175801131668741 | 0.4407994138960168 | 0.39436081243773125 | — |
| uniform_22l | GSM8K | 0.5854338577326751 | 0.6075009062344943 | 0.5633668092308562 | 0.563290073820115 |
| uniform_22l | C4 en | 0.4427856112841917 | 0.4610968201905079 | 0.4244744023778757 | 0.417237731220452 |
| uniform_22l | WikiText-2 test | 0.6280200466466384 | 0.6408217683470262 | 0.6152183249462507 | 0.6083076740075182 |
| uniform_22l | Macro | 0.5520798385545017 | 0.5698064982573428 | 0.5343531788516609 | — |
| l2_norm_22l | GSM8K | 0.07513105005939029 | 0.07039170515440679 | 0.0798703949643738 | 0.0592511459226181 |
| l2_norm_22l | C4 en | 0.01893287986007301 | 0.01848676051906378 | 0.019378999201082204 | 0.008296602216163093 |
| l2_norm_22l | WikiText-2 test | 0.050605847525707216 | 0.042108269974465595 | 0.05910342507694879 | 0.040635808452679674 |
| l2_norm_22l | Macro | 0.04822325914839017 | 0.04366224521597872 | 0.052784273080801594 | — |
| greedy_22l | GSM8K | 0.0670576111314402 | 0.06892672413451717 | 0.0651884981283632 | 0.06157684442998221 |
| greedy_22l | C4 en | 0.009321898554031932 | 0.010401429703362166 | 0.00824236740470168 | 0.006441157890844343 |
| greedy_22l | WikiText-2 test | 0.03496226998337832 | 0.03129055658206229 | 0.03863398338469438 | 0.030447512647165543 |
| greedy_22l | Macro | 0.03711392655628348 | 0.03687290347331387 | 0.037354949639253086 | — |
| rsi_mask_det_22l | GSM8K | 0.0670576111314402 | 0.06892672413451717 | 0.0651884981283632 | 0.06157684442998221 |
| rsi_mask_det_22l | C4 en | 0.009321898554031932 | 0.010401429703362166 | 0.00824236740470168 | 0.006441157890844343 |
| rsi_mask_det_22l | WikiText-2 test | 0.03496226998337832 | 0.03129055658206229 | 0.03863398338469438 | 0.030447512647165543 |
| rsi_mask_det_22l | Macro | 0.03711392655628348 | 0.03687290347331387 | 0.037354949639253086 | — |

### rsi_full_22l

| Control | Study | ΔL_eval | ΔKL | ΔNLL | Lower [49] |
|---|---|---|---|---|---|
| shortgpt_22l | GSM8K | 0.3394650035164341 | 0.35386779115027006 | 0.32506221588259776 | 0.3190805207077183 |
| shortgpt_22l | C4 en | 0.2905495817746716 | 0.31319761335781554 | 0.2679015501915272 | 0.27357075419929633 |
| shortgpt_22l | WikiText-2 test | 0.3066810795520635 | 0.3306086257780892 | 0.282753533326038 | 0.2890144322459385 |
| shortgpt_22l | Macro | 0.3122318882810564 | 0.3325580100953916 | 0.291905766466721 | — |
| uniform_22l | GSM8K | 0.45613292284201795 | 0.4757720181920367 | 0.4364938274919994 | 0.43928819940583236 |
| uniform_22l | C4 en | 0.36767069178056677 | 0.3831084837864378 | 0.35223289977469624 | 0.345737188396187 |
| uniform_22l | WikiText-2 test | 0.516391226383467 | 0.5258147813916779 | 0.5069676713752561 | 0.49906844881329854 |
| uniform_22l | Macro | 0.4467316136686839 | 0.46156509445671745 | 0.4318981328806506 | — |
| l2_norm_22l | GSM8K | -0.05416988483126689 | -0.06133718288805076 | -0.047002586774483025 | -0.06523873888906252 |
| l2_norm_22l | C4 en | -0.056182039643551764 | -0.0595015758850061 | -0.052862503402097326 | -0.06395515858373434 |
| l2_norm_22l | WikiText-2 test | -0.061022972737464126 | -0.07289871698088264 | -0.04914722849404566 | -0.06778256564373179 |
| l2_norm_22l | Macro | -0.05712496573742759 | -0.0645791585846465 | -0.04967077289020867 | — |
| greedy_22l | GSM8K | -0.06224332375921693 | -0.06280216390794034 | -0.06168448361049358 | -0.07450153568071147 |
| greedy_22l | C4 en | -0.06579302094959281 | -0.06758690670070773 | -0.06399913519847786 | -0.07305600798449101 |
| greedy_22l | WikiText-2 test | -0.07666655027979298 | -0.08371643037328592 | -0.06961667018630006 | -0.0845991359503513 |
| greedy_22l | Macro | -0.06823429832953425 | -0.07136850032731133 | -0.06510009633175717 | — |
| rsi_mask_det_22l | GSM8K | -0.06224332375921693 | -0.06280216390794034 | -0.06168448361049358 | -0.07450153568071147 |
| rsi_mask_det_22l | C4 en | -0.06579302094959281 | -0.06758690670070773 | -0.06399913519847786 | -0.07305600798449101 |
| rsi_mask_det_22l | WikiText-2 test | -0.07666655027979298 | -0.08371643037328592 | -0.06961667018630006 | -0.0845991359503513 |
| rsi_mask_det_22l | Macro | -0.06823429832953425 | -0.07136850032731133 | -0.06510009633175717 | — |
| rsi_mask_22l | GSM8K | 0.041841570761680526 | 0.04630834994639219 | 0.037374791576968915 | 0.03912800083920803 |
| rsi_mask_22l | C4 en | 0.0064753990834091986 | 0.00707860203425911 | 0.005872196132559303 | 0.004500561944220151 |
| rsi_mask_22l | WikiText-2 test | 0.021196233639173747 | 0.020128267902359467 | 0.022264199375987916 | 0.01898811629023751 |
| rsi_mask_22l | Macro | 0.023171067828087824 | 0.02450507329433692 | 0.021837062361838713 | — |

### Paired full RSI seed wins

Each seeded RSI result is paired with the same uniform seed and with the fixed ShortGPT baseline. A win requires strictly positive macro ΔL_eval. The four-of-five rule applies separately to each control. Joint wins are descriptive. The deterministic endpoint has one fitted model.

| Seed | vs ShortGPT | vs paired uniform | Won both |
|---|---|---|---|
| 0 | 0.22216298021556596 | 0.36428143883704905 | yes |
| 1 | 0.34971195680115547 | 0.4572973758638478 | yes |
| 2 | 0.24900630970264542 | 0.23947280414755423 | yes |
| 3 | 0.35223772948939 | 0.5759507564890017 | yes |
| 4 | 0.3880404651965247 | 0.5966556930059672 | yes |
| Wins | 5/5 | 5/5 | 5/5 |

The following macro loss differences are diagnostics. Only the two controls above carry a paired-win threshold. Comparing the fixed export with each uniform seed varies the baseline alone.

| Seed | Full vs L2 | Full vs greedy | Full vs det mask | Full vs own mask | Det vs uniform |
|---|---|---|---|---|---|
| 0 | -0.14719387380291793 | -0.15830320639502463 | -0.15830320639502463 | 0.017944396654395976 | 0.5596985717883571 |
| 1 | -0.019644897217328403 | -0.03075422980943508 | -0.03075422980943508 | 0.019396201423006132 | 0.5251655322295664 |
| 2 | -0.12035054431583847 | -0.13145987690794514 | -0.13145987690794514 | 0.03168462179103727 | 0.4080466076117829 |
| 3 | -0.017119124529093917 | -0.028228457121200593 | -0.028228457121200593 | 0.028146508093958914 | 0.6412931401664858 |
| 4 | 0.01868361117804079 | 0.00757427858593411 | 0.00757427858593411 | 0.01868361117804079 | 0.6261953409763167 |
| Wins | 1/5 | 1/5 | 1/5 | 5/5 | 5/5 |

## Post156 Zoo measured replay

The isolated CPU replay with CUDA hidden reconstructed the full search trajectory and reproduced decision.json byte for byte. CAT reports the removal penalty and label. TURTLE uses the mean of tanh(ΔL_eval / 0.02) times one minus the capped population standard deviation of those three transformed gains. Every comparison requires a score ≥ 0.18, 3/3 positive groups, zero vetoes, supported status, three qualifying independent lineages, accepted lineage status and no unresolved split.

| Endpoint | Control | Study | CAT penalty | CAT label |
|---|---|---|---|---|
| rsi_det_22l | shortgpt_22l | GSM8K | 0.46876593840709124 | removalHurt |
| rsi_det_22l | shortgpt_22l | C4 en | 0.365664501278296 | removalHurt |
| rsi_det_22l | shortgpt_22l | WikiText-2 test | 0.4183098998152348 | removalHurt |
| rsi_det_22l | uniform_22l | GSM8K | 0.5854338577326752 | removalHurt |
| rsi_det_22l | uniform_22l | C4 en | 0.44278561128419147 | removalHurt |
| rsi_det_22l | uniform_22l | WikiText-2 test | 0.6280200466466381 | removalHurt |
| rsi_full_22l | shortgpt_22l | GSM8K | 0.33946500351643394 | removalHurt |
| rsi_full_22l | shortgpt_22l | C4 en | 0.2905495817746713 | removalHurt |
| rsi_full_22l | shortgpt_22l | WikiText-2 test | 0.30668107955206336 | removalHurt |
| rsi_full_22l | uniform_22l | GSM8K | 0.4561329228420179 | removalHurt |
| rsi_full_22l | uniform_22l | C4 en | 0.36767069178056677 | removalHurt |
| rsi_full_22l | uniform_22l | WikiText-2 test | 0.5163912263834667 | removalHurt |

| Endpoint | Control | TURTLE | Positive | Vetoes | Label | Qualifying/effective | Lineage | Splits | Gate |
|---|---|---|---|---|---|---|---|---|---|
| rsi_det_22l | shortgpt_22l | 0.9999999999999998 | 3/3 | 0 | supported | 3/3 | accepted | 0 | PASS |
| rsi_det_22l | uniform_22l | 1.0 | 3/3 | 0 | supported | 3/3 | accepted | 0 | PASS |
| rsi_full_22l | shortgpt_22l | 0.9999999999995993 | 3/3 | 0 | supported | 3/3 | accepted | 0 | PASS |
| rsi_full_22l | uniform_22l | 0.9999999999999998 | 3/3 | 0 | supported | 3/3 | accepted | 0 | PASS |

## Inference and export integrity

Prefill used batch 4 × 128 tokens with eight warmups and 30 timed trials. Cached decode used batch one, a 128-token prompt and 128 one-token steps, with two warmups and five trials. Rates divide tokens by median elapsed time. J/token uses the corresponding NVML trial energy over all timed tokens. The KV cache is measured at 256 positions. Size changes are relative to the teacher.

| Metric | teacher_28l | model_rsi_det_22l | Speedup or reduction |
|---|---|---|---|
| Prefill tokens/s | 8672.106843990328 | 10850.369527171455 | 1.2511803328035145× |
| Cached decode tokens/s | 78.93146348797292 | 96.85491736125492 | 1.227076163056486× |
| Parameters | 1543714304 | 1262927360 | 280786944 saved (18.1890485352%) |
| Safetensors bytes | 3087467144 | 2525885000 | 561582144 saved (18.1890889136%) |
| KV bytes | 7340032 | 5767168 | 1572864 saved (21.4285714286%) |
| Benchmark reserved bytes | 3143630848 | 2585788416 | 557842432 saved (17.7451634423%) |
| Benchmark allocated bytes | 3135996928 | 2571278336 | 564718592 saved (18.0076258034%) |
| Prefill J/token | 0.009561197916688495 | 0.007734114583339154 | 0.0018270833333493405 saved (19.1093558492%) |
| Decode J/token | 1.1340749999988475 | 0.8903546875008033 | 0.24372031249804427 saved (21.4906697086%) |

| Arm | Prefill energy source | Decode energy source |
|---|---|---|
| teacher_28l | NVML total energy counter | NVML total energy counter |
| model_rsi_det_22l | NVML total energy counter | NVML total energy counter |

Each speedup must reach 1.15× and parameter reduction must reach 15%. The benchmark used the freshly reloaded vanilla HF export. The FP32 check is a synthetic linear parity test. The separate BF16 runtime diagnostic compares scaling outputs with folding weights on the first calibration prompt.

| Comparison | Maximum absolute difference | Requirement |
|---|---|---|
| FP32 linear folding | 3.5762786865234375e-07 | ≤ 1e-5 |
| BF16 runtime vs folded | 0.796875 | Recorded diagnostic |
| Active folded vs runner cold reload | 0.0 | ≤ 1e-4 |
| Active folded vs independent cold reload | 0.0 | ≤ 1e-4 |

| Operational test | Status |
|---|---|
| cold_reload | PASS |
| decode_speedup | PASS |
| elapsed | PASS |
| finite | PASS |
| folding_fp32 | PASS |
| hardware | PASS |
| kv_cache | PASS |
| overlap | PASS |
| parameter_reduction | PASS |
| prefill_speedup | PASS |
| reserved_vram | PASS |
| vanilla | PASS |
| workspace_weights | PASS |

A second fresh process used `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=False)` offline with BF16, SDPA and no cache for the parity test. It loaded `Qwen2ForCausalLM` with 22 layers. All 19,447,808 FP32 logit values matched bitwise.

**Greedy prompt**  Explain in two sentences why the sky looks blue during the day.

> The sky looks blue during the day because of the scattering of light. The blue light is scattered by

The [greedy continuation](checks_gpu/cold.log) contains 20 new tokens and 16 distinct token IDs. It answers the prompt coherently without a repetition loop. The 20-token limit cuts off the second sentence. This single generation is a loading and decoding sanity check.

A separate [CPU tensor comparison](checks_gpu/weights.log) remapped surviving layers and applied the frozen gains to the BF16 base weights. All 266 tensors matched bitwise across 1,262,927,360 elements. This includes 23 rescaled tensors and 243 unchanged tensors. The 0.796875 discrepancy above measures the difference between two BF16 computation paths. Calibration, held-out scoring and the export all used folded weights.

## SOP-25 / SOP-27 observations

Positive values measure loss saved. This table subtracts the displayed arm means, so the last digits may differ from the paired row calculations. The mask term is ShortGPT minus deterministic mask-only loss. The gain term compares that same mask before and after folding. The seeded term holds each seed’s selected mask fixed. The last column compares greedy with the deterministic export.

| Split | Mask | Gains | Combined | Seeded gains | vs greedy |
|---|---|---|---|---|---|
| Calibration | 0.4209300042717914 | 0.04181107402371742 | 0.4627410782955088 | 0.023997026635335095 | 0.04181107402371742 |
| GSM8K | 0.4017083272756503 | 0.06705761113144004 | 0.46876593840709035 | 0.041841570761680824 | 0.06705761113144004 |
| C4 en | 0.35634260272426377 | 0.009321898554032426 | 0.3656645012782962 | 0.006475399083410549 | 0.009321898554032426 |
| WikiText-2 test | 0.38334762983185766 | 0.03496226998337826 | 0.4183098998152359 | 0.021196233639174222 | 0.03496226998337826 |
| Macro | 0.3804661866105905 | 0.03711392655628365 | 0.41758011316687416 | 0.023171067828088532 | 0.03711392655628365 |

- **Mask selection accounted for 91.11% of the deterministic improvement over ShortGPT.** ShortGPT dropped a four-layer run at 14–17 plus 12 and 26. Six accepted swaps led to the contiguous block 11–16. Greedy independently chose that same block. Both mask-only models produced identical row scores throughout all three studies.
- **Folded gains explain the entire deterministic advantage over greedy.** They reduced macro loss by 0.037114 nats. The largest benefit was on GSM8K (0.067058), the smallest on C4 (0.009322). The export still trails the intact teacher by about 0.4284 nats on the combined loss.
- **The seeded search did not consistently find a competitive mask.** Gains improved the macro score for each seed. The mean improvement of 0.023171 nats left a 0.057125-nat deficit to L2. Only seed 4 beat L2 and greedy. It selected the same mask as L2 before fitting gains. The preregistered endpoint averages all five seeds.
- **Disposition.** Retain the local checkpoint as experimental evidence. The failed L2 requirement blocks Stage 2, the cross-family blinded host-GPU audit and public Hugging Face release under this protocol. No release or follow-on evaluation was initiated.

## Export manifest

The standalone model directory is `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/model_rsi_det_22l`. The release root holds the measured evidence, independent diagnostics and SHA256SUMS_EXPORT separately.

| Export file | Bytes | SHA-256 |
|---|---|---|
| `LICENSE` | 11343 | `832dd9e00a68dd83b3c3fb9f5588dad7dcf337a0db50f7d9483f310cd292e92e` |
| `NOTICES.md` | 1793 | `d8e08b69f314b39d1682a945ee57126a0d199285e44f26576f8e7f4a3fb9ec15` |
| `RSI_LICENSE.txt` | 1081 | `6277c0cd28e917f81bcddf8b6c5097ea0a52f3c91da01892c3701cd1ef001766` |
| `config.json` | 1241 | `b3bcde666a18cf8fcebc492058803201a8fcfee1fc0f9dafdb492abc684dd36d` |
| `generation_config.json` | 242 | `25e4ad44b46845d5281e3adcc48fe857b61c9aa3efb9f3b3c38aa44c846ce2bc` |
| `merges.txt` | 1671839 | `599bab54075088774b1733fde865d5bd747cbcc7a547c5bc12610e874e26f5e3` |
| `model.safetensors` | 2525885000 | `5327a45dc49903ec2cbfda474b11d0e01bd858fab7ab564fbe5a7f2262e84c66` |
| `tokenizer.json` | 7031645 | `c0382117ea329cdf097041132f6d735924b697924d6f6fc3945713e96ce87539` |
| `tokenizer_config.json` | 7305 | `5b5d4f65d0acd3b2d56a35b56d374a36cbc1c8fa5cf3b3febbbfabf22f359583` |
| `vocab.json` | 2776833 | `ca10d7e9fb3ed18575dd1e277a2579c16d108e32f27439684afa0e10b1440910` |

| External record | Bytes | SHA-256 |
|---|---|---|
| `SHA256SUMS_EXPORT` | 987 | `0bd143a2b415e715101b6d3220b667e984472046ea64e217619cce816c5cca0c` |
| `calibration_components.json` | 2418 | `b83cc570687bafa496be426aad6b1e30a3c205d8adb81b7a5662cdc0a3006b69` |
| `cold_reference.f32` | 77791232 | `8360d4fdb6d8f690d6a9d8818f32b2fb1e71dd4990fed5fd467a05940fe889ee` |
| `cold_reload.json` | 1937 | `20be7d9b659ee6e6b92f6c8431d8d0e6defc6e8e5921ae39ca365442e9689b3f` |
| `cold_request.json` | 3658 | `dd1542d4320f74d6327a65efedfde06332cdee4590516ed4e7a8e3695229651f` |
| `completion.json` | 121 | `279657f0dd3bf49fed5922cbbf9568df7acb6bb08748c9444c4efc8341d4aee0` |
| `decision.json` | 23850 | `184ac1580a3b13d624e16b1135a4244c9b372df5c12164f854855957947f6cab` |
| `evidence.json` | 238366 | `b5b4b7b27ab9e6dc8cf425c1f29a3e2e02c30ed17e5468bfde3332ae9d64c893` |
| `freeze.json` | 292212 | `9671eaae42daa3372a0f32e05e48258405ed11986496cad7dd2dc6b9e9003fde` |
| `independent_cold.json` | 1525 | `c65514c0280add24784da3b2ace01fcbec475da8e10ea14582c2d29d22a562cc` |
| `offline_replay.json` | 23850 | `184ac1580a3b13d624e16b1135a4244c9b372df5c12164f854855957947f6cab` |
