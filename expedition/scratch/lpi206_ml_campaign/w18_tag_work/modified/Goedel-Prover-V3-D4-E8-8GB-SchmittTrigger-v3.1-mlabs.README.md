---
library_name: custom-cuda
license: apache-2.0
license_link: https://github.com/princeton-pli/Goedel-Prover-V3/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs
  - PrincetonPLI/Goedel-Prover-V3
language:
  - en
tags:
  - moissanite-labs
  - goedel
  - goedel-prover
  - lean4
  - theorem-proving
  - lattice-quantization
  - d4-lattice
  - e8-lattice
  - schmitt-trigger
  - custom-cuda
  - 8gb-vram
  - research-iteration
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs">Parent Release (V3)</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Flagship Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">Moissanite Quant</a> |
  <a href="https://github.com/princeton-pli/Goedel-Prover-V3/blob/main/LICENSE">Apache-2.0 License</a>
  <br>
  <b>Oracle</b>: <code>lean 4.36.0 + leanchecker --fresh ([] axioms)</code> |
  <b>License</b>: <a href="https://github.com/princeton-pli/Goedel-Prover-V3/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs

> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.

## In plain words

Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs is a Lean 4 theorem prover: a language model that writes proof steps for mathematical statements written in Lean 4, and it runs on a laptop GPU with 8 GiB of memory. It is an upgrade of Goedel-Prover-V3-D4-E8-8GB-v3-mlabs, which descends from Princeton's Goedel-Prover-V3, and it keeps that release's compressed weights exactly as they were, byte for byte, with no re-quantisation. What is new is a small filter in the generation loop, the Schmitt Proof-Loop Stabilizer, that notices when the model is stuck repeating the same tactic (for example `rw [...]` or `simp [...]`) and nudges it off the loop. It is for people who want to run Lean 4 proof search locally on modest hardware; it is not a general chat model and it only proves statements that are already formalised in Lean. Running it needs a CUDA GPU and the bundled C11/CUDA runtime library, and the 8 GiB figures on this card come from an RTX 3080 Laptop. The honest trade-off: it cuts compiler-rejected tactic loops by 28.57% (21 to 15 out of 320 attempts) but leaves Pass@1 (8/80) and Pass@4 (20/80) unchanged, so it saves wasted tokens without turning any failing proof into a passing one on the 80 held-out theorems.

| Quick read | Result |
| :--- | :--- |
| What it is | Lean 4 theorem prover, built for 8 GiB GPUs |
| Weight size | 7.9215 GiB archive plus 97.07 MiB recovery sidecar |
| Compression | 2.5299 bits per weight (lattice packing) |
| Hardware | CUDA GPU; 7.2335 GiB peak VRAM on an RTX 3080 Laptop |
| Speed | 5.11 to 5.45 tok/s on RTX 3080 Laptop; 112.82 tok/s on A100 |
| Proof quality | Pass@1 8/80 (one try), Pass@4 20/80 (four tries), same as V3 |
| Tactic loops | 28.57% fewer (21 to 15 of 320 attempts) |
| False interventions | 0 of 30 passing proofs touched |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Schmitt Proof-Loop Stabilizer.** A small integer-state filter in the generation loop that watches the end of the output for an exact repeating pattern, the way you would notice a record stuck in a groove, and acts only when the repetition is exact and long.
- **Exact periodic suffix detection.** It looks for repeats with period 3 to 64 tokens that match exactly over at least 12 tokens, so ordinary Lean proofs, which reuse `rw`, `simp` and binder names on purpose, are left alone.
- **Two-threshold hysteresis.** A counter rises by 2 while a loop holds and falls by 1 otherwise, switching on at 8 and off only below 4, like a thermostat with a dead band, so it does not flicker.
- **Bounded intervention.** While on, it penalises at most 4 exact continuation tokens by 10.0, never blocks the end-of-sequence token, and clears completely once the loop breaks.
- **Zero-requantisation upgrade.** The weight archive and sidecar are byte-for-byte identical to V3, so memory use and kernel behaviour carry over unchanged.

Code and technical detail: [Moissanite Quant](https://github.com/Moissanite-Labs/quant) for the quantisation stack, [Parent Release (V3)](https://huggingface.co/ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs) for the base model card.

When a low-bit theorem prover stalls inside a Lean 4 tactic block, it rarely crashes cleanly; it locks into a short periodic cycle (`rw [...]`, `simp [...]`, or repeated comment lines) and burns the rest of the token budget until truncation. **Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs** is a direct, zero-requantisation upgrade onto [`ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs`](https://huggingface.co/ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs) (`rev ef8dafdd2f8dc7b6ce12b1b98b99c26da94f708c`). It keeps the exact byte-for-byte verified `7.9215 GiB` `.slqw v4` archive (`*.slqw`, `851` text tensors, `2.5299 bpw`, `0.0` Voronoi round-trip error) and `97.07 MiB` rank-16 BF16 recovery sidecar (`lora_k1_recovery.safetensors`) untouched, and pairs them with a calibrated, exact-integer **Schmitt Proof-Loop Stabilizer** integrated directly into the generation runtime (`*_verify.py`).

Evaluated head-to-head against live `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` on `80` held-out Pure-`Init` Lean 4 theorems (`k = 4`, `320` candidates per arm, coupled per-sequence RNG, `100%` graded offline via `lean 4.36.0` + `leanchecker --fresh` with strict `[]` axioms), **Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs** cuts compiler-rejected tactic loops by **`28.57%`** (`21 -> 15` across `320` attempts) with **`0` loss on `Pass@1` (`8/80`)**, **`0` loss on `Pass@4` (`20/80`)**, **`0` loss on verified attempts (`30/320`)**, **`0/30` false-positive interventions on passing proofs**, **`0` axiom violations**, and zero VRAM or latency overhead.

---

## **Head-to-Head Upgrade: `Goedel-Prover-V3-D4-E8-8GB-v3-mlabs -> Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs`**

Both arms loaded the identical `.slqw v4` weight container (`a993366057614ce8...`) and `lora_k1_recovery.safetensors` sidecar (`e70887e499b18054...`) on the same `NVIDIA A100-SXM4-80GB` host, using coupled per-sequence CPU random generators (`k = 0` greedy `T = 0.0`; `k = 1..3` sampled `T = 0.6, top_p = 0.95`; `max_new_tokens = 384`) so every sequence shares the exact same noise stream until the Schmitt latch engages. All `640` candidates (`249` unique pairs after cross-arm deduplication) plus `p1..p6` were verified offline by `lean 4.36.0` + `leanchecker --fresh` (`axiom_mode = pure_init`, `[]` axioms, `allow_shaped_partial = false`).

| Metric (`test_eval_80`, `k = 4`, `leanchecker --fresh`) | `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` (Live Baseline) | **`ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` (This Release)** | Delta (`V3 -> V3.1`) |
| :--- | :---: | :---: | :---: |
| **Pure-`Init` `Pass@1` (`k = 0` greedy)** | `8 / 80` (`10.00%`) | **`8 / 80` (`10.00%`)** | `0` (preserved) |
| **Pure-`Init` `Pass@4` (`k = 4` coupled RNG)** | `20 / 80` (`25.00%`) | **`20 / 80` (`25.00%`)** | `0` (preserved, `Pass@4 > Pass@1`) |
| **Total Verified Attempts (`[]` axioms)** | `30 / 320` (`9.38%`) | **`30 / 320` (`9.38%`)** | `0` (`0/30` FP disruptions) |
| **Compiler-Rejected Tactic Loops** | `21 / 320` (`6.56%`) | **`15 / 320` (`4.69%`)** | **`-6` (`-28.57%` relative)** |
| **Truncated Compiler-Rejected Attempts** | `189 / 320` (`59.06%`) | **`185 / 320` (`57.81%`)** | **`-4` (`-1.25 pp`)** |
| **Total Generated Tokens (`320` candidates)** | `91,080` (`284.62` mean) | **`90,583` (`283.07` mean)** | **`-497` wasted loop tokens** |
| **Canonical `p1..p6` Pure-`Init` Compilation** | `3 / 6` (`p2`, `p3`, `p4`) | **`3 / 6` (`p2`, `p3`, `p4`)** | Bit-identical (`0` FP latches) |
| **Accepted Axiom Violations** | `0` | **`0`** | `0` (`[]` pure `Init` only) |
| **A100 Decode Wall / Throughput** | `805.62 s` (`113.06 tok/s`) | **`802.90 s` (`112.82 tok/s`)** | `-2.72 s` (zero overhead) |
| **Archive / Sidecar Footprint** | `7.9215 GiB` + `97.07 MiB` | **`7.9215 GiB` + `97.07 MiB`** | `0 B` (drop-in `8 GiB` VRAM) |

Per-module Pure-`Init` `Pass@1 / Pass@4` parity across all five locked test modules (`16` theorems each) is bit-exact between `V3` and `V3.1`: `OrthGateWhiteCert` (`1 / 3`), `SWAYaRNQKNormCert` (`0 / 8`), `VehicleOperators` (`3 / 3`), `WSCompilerCert` (`1 / 1`), and `IncentreCWCBridge` (`3 / 5`).

---

## **How the Schmitt Proof-Loop Stabilizer Works**

Standard repetition penalties damp every repeated token globally, which actively harms Lean 4 proofs where identifiers, binder names, and tactics like `rw` or `simp` legitimately recur across subgoals. The **Schmitt Proof-Loop Stabilizer** operates only on exact periodic suffix cycles through a two-threshold integer hysteresis automaton:

1. **Exact Periodic Suffix Detection:** After each emitted token, the detector checks periods $p \in [3, 64]$ requiring an exact match over $\max(p, 12)$ consecutive tokens (`require_full_period = true`, `min_match = 12`). Legitimate short repetitions inside normal tactic proofs do not satisfy this window.
2. **Exact-Integer Hysteresis Pressure:** A bounded integer state $v \in [0, 32]$ increments by `step_up = 2` on each step where an active period holds, and decays by `step_down = 1` otherwise. The stabilizer latches when $v \ge \theta_{\mathrm{high}} = 8$ and unlatches only after $v < \theta_{\mathrm{low}} = 4$.
3. **Zero-False-Positive Identity & Bounded Intervention:** While unlatched, logits are returned completely untouched. Only while latched does the stabilizer subtract a bounded penalty (`10.0`) from at most `max_banned = 4` exact cycle-continuation token IDs ($t_{n-p}$), while keeping EOS / stop tokens permanently protected. Once the cycle breaks and pressure decays below $\theta_{\mathrm{low}}$, the banned window clears completely.

Across the full `320`-candidate `test_eval_80` run, the stabilizer triggered on only `8` trajectories (`17` latch events, `82` token-step interventions). Seven of those eight trajectories were genuine compiler-rejected tactic loops, and six of the seven (`85.7%`) had their loop cleanly broken—for instance, `nat_ac_wz` dropped from `384`-token truncated loops down to `170` and `173` tokens, and `zEvalPoly_addPoly` dropped from `384` to `322` tokens. None of the `30` passing proofs ever triggered a latch.

---

## **Ancestry, Scope & Honest Limitations**

* **Bit-Exact Ancestry (`Zero Re-Quantisation`):** `*.slqw` (`SHA-256: a993366057614ce8b18f8d6e96e9f73180bbed08ee0503041b0d927b66d73830`) and `lora_k1_recovery.safetensors` (`SHA-256: e70887e499b18054b92047ee6cbd2d275602e61b3a70f0a24adbf13c8e709a83`) are byte-for-byte identical to `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs`. On A100 parity checks, `V3 + K=1 LoRA` reproduces held-out Apache-2.0 `NuminaMath-LEAN` NLL `1.0598` (`PPL 2.8859`, matching published `1.0595`) and Pure-`Init` NLL `1.0432` (`PPL 2.8383`).
* **Inherited `8 GiB` Laptop VRAM Compatibility:** Because neither the `.slqw v4` archive nor the `K=1` LoRA sidecar changed and the Schmitt stabilizer uses `< 1 KiB` of CPU integer state, local `8 GiB` RTX 3080 Laptop memory and kernel characteristics carry over unchanged (`2.78 s` cold load, `7.2335 GiB` peak allocated VRAM, `1.7420 GiB` peak host RAM, `5.11–5.45 tok/s` via the runtime library, recorded verbatim in `rtx3080_8gb_3pass_nvml.json`).
* **What This Release Does Not Claim:** Breaking a tactic loop stops token waste and repeated-syntax failure, but on these `80` held-out Pure-`Init` theorems it did not convert any previously failing trajectory into a newly compiling proof (`Pass@1` and `Pass@4` stayed flat at `8/80` and `20/80`). Weight-space preconditioning (`PC-WSC+DRQ` ahead of `D4`/`E8` packing) is tracked separately in `Moissanite-Labs/quant` as the next archive-level upgrade once full `test_eval_80` Lean proving and cold-reload receipts are sealed.

---

## **Energy & Power Telemetry (Uncontrolled Board-Only)**

Logged live at `~10 Hz` via `pynvml` during both A100 head-to-head `test_eval_80` arms (`320` candidates each, recorded verbatim in `a100_head_to_head_telemetry.json`; inherited RTX 3080 `100 Hz` telemetry remains in `rtx3080_8gb_3pass_nvml.json`):

| Hardware Target | Workload / Arm | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak / Mean Temp (`°C`) | NVML Samples & Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `NVIDIA A100-SXM4-80GB` | `Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` Baseline (`91,080` gen tok, `805.62 s`) | `328.59 W` | `2.9064 J/tok` | `0.3441 tok/J` | `73.5324 Wh` | `71.0 / 61.4 °C` | `8,039` @ `9.98 Hz`, `0` errs, `mask=0x4`, `UNCONTROLLED_CLOUD_BOARD_ONLY_NOT_CLAIMED` |
| `NVIDIA A100-SXM4-80GB` | **`Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` Schmitt (`90,583` gen tok, `802.90 s`)** | **`319.38 W`** | **`2.8308 J/tok`** | **`0.3533 tok/J`** | **`71.2290 Wh`** | `64.0 / 52.8 °C` | `8,014` @ `9.98 Hz`, `0` errs, `mask=0x4`, `UNCONTROLLED_CLOUD_BOARD_ONLY_NOT_CLAIMED` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

---

## **Getting Started & Offline Verification**

Download the full repository and verify every checksum, offline `.slqw v4` integrity, all `55` fail-closed CPU self-tests (including the Schmitt stabilizer suite), and live Lean `4.36.0` replay before running GPU inference:

```bash
hf download ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs --local-dir ./Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs
cd ./Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs
sha256sum -c SHA256SUMS
python3 -I -B *_verify.py verify .
python3 -I -B *_verify.py selftest
python3 -I -B *_verify.py audit-lean .
```

<details>
<summary>Live 8 GiB VRAM Generation (Schmitt Stabilizer Active by Default)</summary>

```bash
# Single Pure-Init Lean 4 theorem proof (<= 7.25 GiB VRAM, Schmitt stabilizer ON by default)
PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
python3 -B *_verify.py generate . \
  --theorem "theorem add_zero_right (n : Nat) : n + 0 = n := by" \
  --max-new-tokens 128

# Reproduce exact Goedel-Prover-V3-D4-E8-8GB-v3-mlabs baseline decode by disabling the Schmitt trigger
PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
python3 -B *_verify.py generate . \
  --disable-schmitt \
  --theorem "theorem add_zero_right (n : Nat) : n + 0 = n := by" \
  --max-new-tokens 128
```

</details>

---

## **Included Files & Receipts**

| File | Description |
| :--- | :--- |
| `*.slqw` | Verified `7.9215 GiB` `.slqw v4` archive (`851` text tensors, `333` ViT tensors stripped, `0.0` Voronoi round-trip error; byte-identical to `Goedel-Prover-V3-D4-E8-8GB-v3-mlabs`) |
| `lora_k1_recovery.safetensors` | `97.07 MiB` rank-16 BF16 KL-distillation recovery sidecar trained on disjoint Apache-2.0 `NuminaMath-LEAN` proofs |
| `*_verify.py` | Pure-stdlib `.slqw v4` / `SHA256SUMS` verifier, exact-integer `SchmittProofLoopStabilizer`, `55`-check fail-closed CPU self-test, live Lean 4 receipt replay auditor, and `8 GiB` CUDA runtime |
| `lean_eval_80_report.json` | Complete sealed `lean 4.36.0` + `leanchecker --fresh` (`[]` axioms) head-to-head report across `80` Pure-`Init` theorems (`320` attempts/arm) and `p1..p6` |
| `a100_head_to_head_telemetry.json` | Verbatim A100 head-to-head parity metrics, `10 Hz` NVML logs, Schmitt latch counts, and `p1..p6` generations for both arms |
| `STAGE1_VERDICT.json` | Top-level sealed V3.1 release verdict linking archive checksums, `lean_eval_80_report.json`, and `a100_head_to_head_telemetry.json` |
| `cloud_build_telemetry.json`, `rtx3080_8gb_3pass_nvml.json` | Inherited `Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` build and live `8 GiB` RTX 3080 3-pass Cold/Warm/Soaked verification receipts |
| `config.json`, `generation_config.json`, tokenizer assets | Language-only `Qwen3_5ForConditionalGeneration` config (including calibrated `schmitt_loop_stabilizer` parameters) and exact upstream tokenizer files |
| `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `SHA256SUMS` | Inherited Apache-2.0 license, upstream + V3 ancestry notice, and complete SHA-256 manifest |
