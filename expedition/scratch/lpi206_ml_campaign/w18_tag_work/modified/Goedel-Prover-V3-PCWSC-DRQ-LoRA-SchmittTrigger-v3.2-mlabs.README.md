---
license: apache-2.0
language:
- en
library_name: custom-cuda
pipeline_tag: text-generation
base_model:
- ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs
- ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs
- PrincetonPLI/Goedel-Prover-V3
datasets:
- project-numina/NuminaMath-LEAN
tags:
- lean4
- theorem-proving
- formal-verification
- quantization
- lattice-quantization
- moissanite-labs
- pc-wsc
- drq
- lora
- schmitt-trigger
- research-iteration
---

# Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs

> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.

## In plain words

Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs is a theorem prover for Lean 4: given a theorem statement, it writes the proof, and Lean checks whether the proof is correct. It is a compressed build of PrincetonPLI/Goedel-Prover-V3 (26.90B text parameters), packed to 2.5299 bits per weight, with a small trained adapter on top to recover proof-writing quality. It is for formal verification research and for generating Lean proofs, not for general chat or informal mathematics. It runs on CUDA with the bundled custom library, and the 7.9215 GiB container is designed to fit an 8 GiB GPU, though the head-to-head receipts were measured on one A100-SXM4-80GB. The honest trade-off: on the 80-theorem Pure-Init suite it proves 19/80 theorems at Pass@1 and 37/80 at Pass@4, up from 8/80 and 20/80 for the parent, but it still fails most theorems, and on a short 128-token smoke probe it passes 2/6 versus 3/6 for the parent because it spends tokens on an English scratchpad first. It inherits the upstream Apache 2.0 licence.

| Quick read | Result |
| :--- | :--- |
| What it does | Writes Lean 4 proofs for given theorem statements |
| Base model | PrincetonPLI/Goedel-Prover-V3 (26.90B packed text parameters) |
| Weight size | 2.5299 bits per weight (mixed lattice formats) |
| Container size | 7.9215 GiB, plus a 97.07 MiB LoRA adapter |
| Hardware | A100-SXM4-80GB for the published runs; 8 GiB GPU supported by the runtime |
| Proof success, Pass@1 | 19/80 (23.75%) vs 8/80 for the parent |
| Proof success, Pass@4 | 37/80 (46.25%) vs 20/80 for the parent |
| Verified attempts | 73/320 (22.81%) vs 30/320 for the parent |
| Tactic loops | 4 vs 15 for the parent |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Masked-loss adapter training:** the small recovery adapter is trained only on the proof tokens, not on the prompt, imports, namespaces or theorem statement. Before, it learned to predict boilerplate and started repeating definitions back, so this change alone raised Pass@1 from 8/80 to 19/80.
- **PC-WSC + DRQ lattice packing:** weights are stored in dense geometric lattices (D4, E8 and an 8-bit block format) chosen per tensor, after rescaling by input statistics and refining the rounding. It is like packing spheres tightly instead of storing each number at full width.
- **LoRA recovery sidecar:** a rank-16 low-rank correction (50,855,936 parameters across 192 adapters) is added to the frozen compressed weights, a cheap way to repair accuracy without repacking the 7.9 GiB base.
- **Schmitt proof-loop stabiliser:** a two-threshold monitor watches for repeated tactic loops and cuts them off, reducing loops from 5 to 4 with no disruption on verified proofs.

A `7.92 GiB` (`2.5299 bpw`) text-only lattice-quantised build of `PrincetonPLI/Goedel-Prover-V3` (`26.90B` packed text parameters, `333` vision tensors stripped) combining **PC-WSC + DRQ** (`D4_SHIFT256_H64` + `E8_H64` + `MXFP8_G32`), an **assistant-proof-token-masked `K=1` BF16 LoRA recovery sidecar** (`97.07 MiB`, rank `16`, `192` adapters), and the calibrated exact-integer **Schmitt Proof-Loop Stabiliser** inherited from `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs`.

Direct release lineage:
- **Upstream teacher:** `PrincetonPLI/Goedel-Prover-V3` (`a3c768ef80fa584bee63777bc68eecaf6c0858ca`, Apache-2.0; base `Qwen/Qwen3.8-27B`)
- **Ancestor release V3:** `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` (`ef8dafdd2f8dc7b6ce12b1b98b99c26da94f708c`)
- **Direct parent V3.1:** `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` (`020dcc236658bccea66688d305d66fcbd333c849`)
- **Causal ablation anchor:** `Moissanite-Labs/quant#179` (`4d55afda`), which tested unmasked `K=1` LoRA over the same `PC-WSC+DRQ` base archive, failed closed `NO_GO`, and isolated why.

---

## Why V3.2 exists: the masked-loss causal fix

When we moved from `V3`'s uncalibrated `D4` packing to `PC-WSC (a = 0.15) + DRQ` (`quant#179`), zero-shot Numina top-64 KL divergence dropped by **`5.04×`** (`0.387614 -> 0.076899`), and an unmasked `K=1` LoRA sidecar pushed perplexity strictly below the BF16 teacher on both Numina and Pure-`Init` held-out splits. Yet under live `lean 4.36.0` + `leanchecker --fresh` (`[]` axioms) on the `80`-theorem Pure-`Init` evaluation suite, that unmasked checkpoint regressed from `V3.1`'s `8/80` `Pass@1` and `20/80` `Pass@4` down to `3/80` and `15/80`.

The error decomposition pinned down the mechanism. Training unmasked KL+CE over concatenated Lean files gave gradient weight to every `import Init`, `namespace`, `private`, `def`, and theorem header inside each training window. The LoRA sidecar got much better at predicting Lean boilerplate, and therefore started re-emitting local context definitions (`\ndef` / `\nprivate` occurrences rose from `191/320` in `V3` to `253/320` in the unmasked build) and tampering with or duplicating theorem declarations (`ERR_BANNED_SECONDARY_DECL` `11 -> 22`, `ERR_STATEMENT_TAMPERED` `154 -> 186`), even as actual Lean typecheck failures fell from `93` to `68`.

`Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` changes **that single isolated causal variable** over the exact bit-identical `7.9215 GiB` `PC-WSC+DRQ` base archive (`*.slqw`, SHA-256 `9780980f6acde724c7980aca23c158948084169069fae23caab4abb5475b4a73`): during `K=1` LoRA recovery, `loss_mask = 0` on every prompt, system/user wrapper, Lean context, and theorem-statement prefix token, and `loss_mask = 1` strictly on assistant proof tokens (`masked_token_fraction = 0.495209` across `128` calibration windows, `0` prompt-token leaks verified by CPU unit check prior to GPU launch, `100%` non-empty proof spans).

That single change flips the entire `leanchecker --fresh` outcome:
- **`Pass@1`:** `8/80 (10.00%)` -> **`19/80 (23.75%)`** (`+11`, `2.375×`, exact two-sided McNemar **$p = 0.00738525$**; `+13` gained / `-2` lost)
- **`Pass@4`:** `20/80 (25.00%)` -> **`37/80 (46.25%)`** (`+17`, `1.85×`, exact two-sided McNemar **$p = 7.629 \times 10^{-5}$**; `+18` gained / `-1` lost)
- **`Verif/320`:** `30/320 (9.38%)` -> **`73/320 (22.81%)`** (`+43`, `2.43×`)
- **Prefix re-echo collapse:** `\ndef` / `\nprivate` outputs fell `253 -> 94` (less than half of `V3`'s `191`), `namespace` echoes fell `252 -> 71`, `import Init` echoes fell `59 -> 14`, `ERR_BANNED_SECONDARY_DECL` fell `22 -> 3`, and `ERR_STATEMENT_TAMPERED` fell `186 -> 145`.
- **Tactic loops:** `21` (`V3`) / `15` (`V3.1`) -> `5` (`V3.2` LoRA alone) -> **`4`** (`V3.2` LoRA + Schmitt: `-20.0%` incremental, `-73.3%` vs `V3.1`, `-81.0%` vs `V3`, with `0/73` false-positive disruptions on verified proofs and `592` looping tokens saved across `6` intervened candidates).

---

## Head-to-head results on `test_eval_80` (`lean 4.36.0` + `leanchecker --fresh []`)

All five arms below were evaluated on the exact same disjoint `80`-theorem Pure-`Init` benchmark (`k = 4` attempts per theorem = `320` attempts per arm; `k = 0` greedy, `k = 1..3` at `temperature = 0.6`, `top_p = 0.95`, coupled seed `20261213`, `max_new_tokens = 384`, `0` axiom violations across every verified proof).

| Arm | `Pass@1` | `Pass@4` | `Verif/320` | `Loops` | `Trunc` | `ERR_BANNED_SECONDARY_DECL` | `ERR_STATEMENT_TAMPERED` | `ERR_LEAN_TYPECHECK` | `ERR_LEAN_SYNTAX` | `ERR_BANNED_SORRY` | `\ndef` / `\nprivate` | `namespace` | `import Init` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` baseline | `8/80` (`10.00%`) | `20/80` (`25.00%`) | `30/320` (`9.38%`) | `21` | `189` | `11` | `154` | `93` | `28` | `4` | `191` (`59.7%`) | `202` | `55` |
| `Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` (`V3` + Schmitt) | `8/80` (`10.00%`) | `20/80` (`25.00%`) | `30/320` (`9.38%`) | `15` | `185` | `11` | `154` | `97` | `24` | `4` | `191` (`59.7%`) | `202` | `55` |
| Unmasked `PC-WSC+DRQ` LoRA (`#179`, `NO_GO`) | `3/80` (`3.75%`) | `15/80` (`18.75%`) | `23/320` (`7.19%`) | `14` | `216` | `22` | `186` | `68` | `19` | `2` | `253` (`79.1%`) | `252` | `59` |
| Unmasked `PC-WSC+DRQ` LoRA + Schmitt (`#179`) | `3/80` (`3.75%`) | `15/80` (`18.75%`) | `23/320` (`7.19%`) | `8` | `210` | `23` | `186` | `73` | `13` | `2` | `254` (`79.4%`) | `—` | `—` |
| `Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` Masked LoRA | **`19/80` (`23.75%`)** | **`37/80` (`46.25%`)** | **`73/320` (`22.81%`)** | `5` | `204` | **`3`** | **`145`** | `77` | `16` | `5` | **`94` (`29.4%`)** | **`71`** | **`14`** |
| **`Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` Masked LoRA + Schmitt (shipped)** | **`19/80` (`23.75%`)** | **`37/80` (`46.25%`)** | **`73/320` (`22.81%`)** | **`4`** | `202` | **`3`** | **`145`** | `79` | **`14`** | `5` | **`94` (`29.4%`)** | **`71`** | **`14`** |

*(The two masked arms also had `1` candidate rejected for an unclosed Lean block comment, accounting for all `320` attempts: `73 + 3 + 145 + 79 + 14 + 5 + 1 = 320`.)*

### Per-module Pure-`Init` breakdown (`16` theorems per module)

| Pure-`Init` module | `V3` / `V3.1` (`Pass@1 / Pass@4`) | Unmasked `#179` (`Pass@1 / Pass@4`) | **`Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` (`Pass@1 / Pass@4`)** |
|---|---:|---:|---:|
| `OrthGateWhiteCert.lean` | `1 / 3` | `1 / 3` | **`4 / 6`** |
| `SWAYaRNQKNormCert.lean` | `0 / 8` | `0 / 4` | **`3 / 15`** |
| `VehicleOperators.lean` | `3 / 3` | `1 / 2` | **`3 / 3`** |
| `WSCompilerCert.lean` | `1 / 1` | `0 / 1` | **`2 / 3`** |
| `IncentreCWCBridge.lean` | `3 / 5` | `1 / 5` | **`7 / 10`** |
| **Total (`80` theorems)** | **`8 / 20`** | **`3 / 15`** | **`19 / 37`** |

Every one of the three failure exemplars diagnosed in `quant#179` (`nat_le_add_right_af`, `zIntIsZero_spec`, and `rep_of_pair_eq`) recovered cleanly at greedy `Pass@1` under masked loss. On `crossSumSq_example` (`621d8559ab99b99d`), `V3.2` solved the theorem at `Pass@4` while the Schmitt stabiliser broke two `384`-token tactic loops (`s=0`: `384 -> 84` tokens; `s=3`: `384 -> 93` tokens).

---

## Surrogate fidelity: full-sequence vs. assistant-masked NLL & Top-64 KLD

All surrogate metrics were measured on strictly disjoint splits (`0` UUID overlaps on `NuminaMath-LEAN`, `0` `record_id` overlaps on Pure-`Init`).

| Model state | Numina Full NLL / KLD (`16,384` tok) | Numina Masked NLL / KLD (`8,137` tok, `49.66%`) | Pure-`Init` Full NLL / KLD (`122,880` tok) | Pure-`Init` Masked NLL / KLD (`10,140` tok, `20.63%`) |
|---|---:|---:|---:|---:|
| `Goedel-Prover-V3` BF16 teacher | `1.035945` / `0.000000` | `0.763507` / `0.000000` | `0.934498` / `0.000000` | `0.365640` / `0.000000` |
| `PC-WSC+DRQ` zero-shot (`.slqw`) | `1.065899` / `0.076899` (`5.04×` cut vs `V3`) | `0.800154` / `0.049924` | `0.949718` / `0.070310` | `0.373532` / `0.058095` |
| **`Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` (+ Masked `K=1` LoRA)** | **`1.029626`** (`-0.0063`) / **`0.068970`** (`2.25×` cut vs `V3`) | **`0.753871`** (`-0.0096`) / **`0.044693`** | `0.934950` (`+0.0005`) / `0.063202` | **`0.352445`** (`-0.0132`) / **`0.038389`** (`-33.92%` vs ZS) |

Notice the diagnostic contrast against the unmasked build: on Pure-`Init`, the unmasked LoRA achieved lower full-sequence NLL (`0.920573`) by memorising prompt headers, whereas the masked LoRA leaves full-sequence Pure-`Init` NLL essentially at teacher parity (`0.934950` vs `0.934498`) while pushing assistant-proof-token NLL strictly below BF16 (`0.352445` vs `0.365640`) and cutting proof-token KLD by `33.92%` (`0.058095 -> 0.038389`).

---

## Container integrity, cold reload & uncontrolled `10 Hz` A100 NVML telemetry

- **Archive (`*.slqw`):** `8,505,647,360 B` (`7.9215 GiB`; GPU payload `6.7002 GiB`, CPU mmap `1.2211 GiB`), `2.5299 bpw`, `851` text tensors, `333` ViT tensors stripped, `max_lattice_rt_err = 0.0`, `verify_ok = true`, SHA-256 `9780980f6acde724c7980aca23c158948084169069fae23caab4abb5475b4a73`.
- **Masked LoRA sidecar (`lora_k1_recovery.safetensors`):** `101,788,256 B` (`97.07 MiB`), `192` adapters, rank `16`, `50,855,936` parameters, `93` optimiser steps (`187` micro-steps, `607.37 s`), SHA-256 `25f45194381028172e533663125a0dfa239f607dde94beda1ec1dcd839703b93`.
- **Cold subprocess reload:** `verified = true`, `delta_max_abs = 0.0` across `32` probe tokens (`logits_sha256 = 130309cec07a75f26c5a90da412258b560aae5d99cca393004f86949f4df698d`, reload wall time `57.46 s`).
- **Peak A100-SXM4-80GB VRAM during batched `eval_80` (`bs = 40`):** `64.922 GiB` (`14.328 GiB` headroom).

The table below reports raw `10 Hz` board-level NVML telemetry logged during the A100-SXM4-80GB `test_eval_80` runs (`energy_power_status = UNCONTROLLED_CLOUD_BOARD_ONLY_NOT_CLAIMED`).

| Arm | Wall (`s`) | Tokens | Throughput (`tok/s`) | `nvml_avg_power_w` (`W`) | `energy_j_per_tok` (`J/tok`) | `energy_tok_per_j` (`tok/J`) | `energy_wh_run` (`Wh`) | Samples (`Hz`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` baseline | `805.62` | `91,080` | `113.06` | `328.59` | `2.9064` | `0.344066` | `73.53` | `8,039` (`9.98`) |
| `Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` (`V3` + Schmitt) | `802.90` | `90,583` | `112.82` | `319.38` | `2.8308` | `0.353254` | `71.23` | `8,014` (`9.98`) |
| `Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` Masked LoRA | `793.07` | `102,157` | `128.81` | `327.49` | `2.5424` | `0.393337` | `72.14` | `7,917` (`9.98`) |
| `Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` Masked LoRA + Schmitt | `794.98` | `101,565` | `127.76` | `326.00` | `2.5517` | `0.391899` | `71.99` | `7,937` (`9.98`) |

*Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*

---

## Known scope limits & honest caveats

- **Short `128`-token smoke probe (`p1..p6`):** On the `6`-theorem greedy smoke probe capped at `max_new_tokens = 128`, `Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` passes `2/6` (`p3_list_reverse_length`, `p5_bool_demorgan`, gaining `p5_bool_demorgan` over `V3`/`V3.1` and bit-identical with and without Schmitt) compared to `3/6` on `V3`, `V3.1`, and `PC-WSC+DRQ` zero-shot. Inspection of the raw completions in `a100_head_to_head_telemetry.json` shows why: on `p2_mul_add_distrib` and `p4_nat_ineq_omega`, the masked LoRA starts with a short English scratchpad (`"I need to prove ..."`) before opening the ```` ```lean4 ```` fence and hits the `128`-token budget just as it begins writing the theorem body, triggering truncation rather than a Lean typecheck error. Under a practical proof budget (`384` tokens on `test_eval_80`), that same behaviour translates into `+11` `Pass@1` (`19/80`) and `+17` `Pass@4` (`37/80`).
- **8 GiB consumer GPU bench:** The packed container (`7.9215 GiB`, GPU payload `6.7002 GiB`, CPU mmap `1.2211 GiB`) uses the exact same `.slqw v4` codec layout as `Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` and `Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` (`*_verify.py` supports `generate` and `bench-3pass` with the runtime library), while all four head-to-head evaluation receipts shipped here were measured on a single `NVIDIA A100-SXM4-80GB` cloud instance.

---

## Download & offline verification

```bash
hf download ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs --local-dir ./Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs
cd ./Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs

# 1. Verify SHA-256 digests for every shipped file
sha256sum -c SHA256SUMS

# 2. Pure-stdlib offline container + manifest + SHA256SUMS verification (zero PyTorch required)
python3 -I -B *_verify.py verify .

# 3. Pure-CPU fail-closed self-test suite (Lean anti-bypass, Schmitt stabiliser, manifest bounds)
python3 -I -B *_verify.py selftest

# 4. Replay live Lean 4.36.0 verification across all shipped A100 receipt outputs
python3 -I -B *_verify.py audit-lean .
```

To run greedy Lean 4 generation locally on an `8 GiB` CUDA GPU with the runtime library and the Schmitt Proof-Loop Stabiliser enabled by default:

```bash
python3 -B *_verify.py generate . \
  --theorem "theorem add_zero_right (n : Nat) : n + 0 = n := by" \
  --max-new-tokens 384
```

---

## License & provenance

All files in this repository are distributed under the **Apache License 2.0** (`LICENSE`), preserving full upstream attribution to `PrincetonPLI/Goedel-Prover-V3`, `Qwen/Qwen3.8-27B`, and `project-numina/NuminaMath-LEAN` (see `NOTICE_UPSTREAM_LICENSE.txt`). No CC BY-SA 4.0 datasets were used in calibration, LoRA training, or evaluation.
