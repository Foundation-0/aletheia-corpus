---
library_name: transformers
license: apache-2.0
license_link: https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - thinkingmachines/Inkling-2-Mini
language:
  - en
tags:
  - moissanite-labs
  - aletheia
  - lattice-quantization
  - a16-lattice
  - extended-hamming
  - block-hadamard
  - recurrent-loop
  - moe
  - zero-backprop-es
  - safetensors
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Quantized LLMs Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">GitHub</a> |
  <a href="https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs

## In plain words

Moissanite Inkling-2-Mini Form A is a compressed version of Inkling-2-Mini, a large text model that mixes many small specialist sub-networks, packed so that it runs on an 8 GiB consumer GPU. It loads with the usual `transformers` `from_pretrained` (with `trust_remote_code=True`) and keeps most weights rounded to a compact lattice while leaving the looped core in BF16 for refinement. It is for people who want to run a `26.39B` model on a laptop with `31 GiB` of system RAM, not for image input, since the vision tower is omitted. It runs on one NVIDIA RTX 3080 Laptop GPU, using `6.1063 GiB` peak allocated memory. The honest trade-off: the release is marked `KILL_FALSIFIED` with only `1/4` gate suites passed, because reserved memory hit `6.9629 GiB` against a `6.5 GiB` cap, the serving cache cut chatter by `48.88%` instead of `60%`, and the `K=3` GSM8K NLL rose by `+0.008869` nats even though Countdown improved from `1.262549` to `1.237713`.

| Quick read | Result |
| :--- | :--- |
| Size | `25,481,267,712` quantized weights, `14,218,151,341 B` payload |
| Built from | `thinkingmachines/Inkling-2-Mini` (`26.39B` total, `5.35B` active at `K=3`) |
| Hardware | One 8 GiB GPU, RTX 3080 Laptop, plus `31 GiB` system RAM |
| Memory | `6.1063 GiB` peak allocated, `6.9629 GiB` reserved |
| Speed | `3.608 tok/s` at `K=3`, `11.668025 J/tok` (pre-hardening build) |
| Countdown NLL | `1.237713` against `1.262549` before refinement |
| Gate outcome | `KILL_FALSIFIED`, `1/4` gate suites passed |
| Cache | `86.07%` serving hit rate |
| License | Apache 2.0, inherited from Inkling-2-Mini |

### What is new here, in simple terms

- **Looped core**: the model has `24` physical layers, but layers `6..17` run three times, so it acts like `48` layers while storing fewer. It is like re-reading a chapter instead of buying more chapters.
- **Mixture of experts**: each layer holds `128` experts and only the top `8` run for a given token, so most weights stay asleep, like calling one specialist instead of the whole firm.
- **Lattice quantization with error correction**: weights are rounded onto a fixed lattice and stored with an Extended Hamming code, so the packing is compact and can be checked exactly.
- **HYST_2 expert cache**: the most-used experts are kept in a byte-capped pool, weighted by how often each is needed, like keeping the spices you use on the counter.
- **Zero-backprop refinement**: only the `168` small loop tensors are tuned by an evolution strategy, with no gradients and no expert weights touched.
- **Prefix hoisting**: the first `6` layers are computed once and reused, which is safe because they never change.

Code and technical detail: [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant) for the quantization and container toolkit.

**Moissanite Inkling-2-Mini Form A** is a Hugging Face `transformers` model that loads with `from_pretrained` (`trust_remote_code=True`) **`A_16 Block-H4` Extended Hamming `[16, 11, 4]`** lattice quantization and full-orbit `[6..17]` controller refinement of [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) (`26.39B` total / `26.07B` text / `5.35B` active @ `K=3`, `24` physical layers with a `3`-pass looped core `L6..17` = `48` logical layers, `128` routed experts/layer top-`8`). Targeted at an `8 GiB` consumer GPU host specification (`RTX 3080 Laptop`, `80 W` class, `31 GiB` system RAM), it packs `25,481,267,712` (`25.48B`) weights onto a `10.0202 GiB` nominal compute wire (`10.8829 GiB` nominal text wire; `14,218,151,341 B` / `13.2417 GiB` serialized `25`-shard tensor payload with sparse CSR overflow tables), executes live inference in **`6.1063 GiB`** peak allocated VRAM (`6.9629 GiB` reserved), and refines strictly the **`168` unquantized `BF16` loop tensors** (`0` of `24.46B` routed experts modified, `0 B` backpropagation).

> [!IMPORTANT]
> **Pre-Registered Verification Disposition (`KILL_FALSIFIED`, `1/4` Gate Suites Passed):** While full wire reuse, `0` `[16, 11, 4]` SECDED errors, `86.07%` serving cache hit rate, `6.1063 GiB` allocated VRAM, `3.608 tok/s` (`11.668025 J/tok`), and `K=3` Countdown NLL (`1.262549 -> 1.237713`) improved cleanly, three pre-registered acceptance suites did not clear every strict threshold (`reserved 6.9629 GiB >= 6.5`, serving chatter cut `48.88% < 60%`, `K=4` post-`K=3` contraction `rho4 = 0.676245 >= 0.618` / `cos34 = 0.267666 < 0.75`, and `K=3` GSM8K NLL `+0.008869` nats). All exact gate results and small-sample counts (`n=4` / `n=2` `Pass@1`) are reported transparently below.

This release introduces five **key architectural and empirical results**:

* **Zero-Drift `(G1..G3)` Gauges & Stratified `A_16 Block-H4` Wire (`0` SECDED Errors)** – Streaming `24`-layer quantization (`3.0 bpw` target on `L0..19` experts, `4.5 bpw` target on `L20..23` exit experts, `132` attention linears, and `lm_head`) paired with exact `(G1..G3)` RMSNorm and intra-KV-head signed permutation gauges (`1.073e-6` `FP32` drift), keeping all **`168` loop-core `BF16` tensors** unquantized and verifying **`0` `[16, 11, 4]` syndrome errors** across `1,592,579,232` blocks (`0` OOB groups).
* **Global `HYST_2` `3x`-Loop-Weighted Expert Cache (`86.07%` Hit, `6.1063 GiB` Alloc)** – Byte-capped (`4,000 MiB`) global `HYST_2` pool with `MIN_ONTIME=4` dwell, `3x` pass-multiplicity weighting on `L6..17`, `0` Kirchhoff byte imbalance, **`86.07%`** serving VRAM hit rate, **`94.75%`** pre-serving (`48.88%` serving) swap chatter reduction vs. LRU, and pinned async H2D cold-expert prefetch.
* **Fused `B=1` `A_16` Triton GEMV (`3.608 tok/s`, `11.67 J/tok` Pre-Hardening)** – Fused Triton `B=1` `A_16 Block-H4` GEMV (no `BF16` weight materialization on `B=1` decode or `lm_head`) lifted `K=3` decode on the **pre-hardening verification build (not post-audit shipped code; no post-hardening rerun archived)** from `2.71` to **`3.608 tok/s`** (`+33.1%`) and cut energy per token from `24.69` to **`11.668025 J/tok`** (`-52.7%`, `42.103 W` avg, `63 °C` peak). Post-audit hardening adds exact CSR overflow delta subtraction (`2 * (ov - k_old) * sc * xv`) and version-keyed cached CSR checks without per-call GPU-CPU `.item()` syncs across decode or prefill.
* **Full-Orbit `[6..17]` Zero-Backprop `15`-Step ES (`0` of `24.46B` Experts Touched)** – Prefix-hoisted `LOO-ROLL` + orthogonal rank-1 `EGGROLL` + Plastic-$\phi_d$ QMC + `FT_PIWL` over strictly the `168` `BF16` loop tensors reduces `K=3` Countdown NLL (`1.262549 -> 1.237713`, `n=6`) with `Pass@1` `1/4 -> 2/4` (`25% -> 50%`) and GSM8K `Pass@1` `0/2 -> 1/2` (`0% -> 50%`, alongside `+0.008869` NLL shift, `n=6`), and improves `K=4` GSM8K (`1.281626 -> 1.252984`) and WikiText-2 (`2.888532 -> 2.881669`).
* **Exact `L0..5` Prefix Hoisting (`1.3451x` Speedup, `0.0` Drift)** – Caching frozen pre-loop states `(H_pre, B_pre)` skips `12.5%` logical and `25.0%` physical expert compute during rollouts with zero numerical divergence (`0.0` max logit diff).

## **Models Overview**

Every 16-element weight block is rotated by an order-4 Walsh–Hadamard transform (`Block-H4`) and quantized onto the $A_{16} = 2\mathbb{Z}^{16} + C_{[16, 11, 4]}$ lattice (`g = 128`). Each `128`-weight group stores `11` systematic Extended Hamming information bits per block (`qham11`, reconstructing parity coordinates `{0, 1, 2, 4, 8}`), packed `3`-bit or `4`-bit quotients (`qquot`), sparse CSR overflow entries (`qov_rowptr`, `qov_col`, `qov_val`), and IEEE-754 `FP16` scales (`scales_fp16_bits`).

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) (`26.39B` total / `5.35B` active @ `K=3`, `24` physical layers, `L6..17` loop, `128` experts top-`8`, `hidden=2304`, `24Q/8KV`, `eos=200006`) |
| **Config Model Type** | a custom `model_type` (`trust_remote_code=True` required; fails closed otherwise) |
| **Quantization Format** | `A16-HF-v1` (`A_16 Block-H4`, `g=128`; `3.0 bpw` target `L0..19` experts, `4.5 bpw` target `L20..23` exit experts + `132` attention linears + `lm_head`) |
| **Error-Correcting Code** | Extended Hamming `[16, 11, 4]` `SECDED` (`0` syndrome errors across `1,592,579,232` blocks, `0` OOB groups, `25,481,267,712` quantized weights; `to_hyst2_cuda` checks an `8`-row sample per quantized linear and expert `0` of every quantized MoE projection, while per-token decode uses `verify_syndrome=False`) |
| **Zero-Drift Gauge Group** | `(G1)` `input_layernorm <-> attn`, `(G2)` `v <-> o` intra-KV-head signed permutation, `(G3)` `post_attention_layernorm <-> MoE` (`1.073e-6` `FP32` max abs drift) |
| **Unquantized Tuned Subspace** | `168` `BF16` loop-core tensors in `L6..17` (`116,785,152` params = `144` message gates + `12` `o_proj` + `12` routers; `0` of `24,461,180,928` experts modified) |
| **Nominal Wire vs. Staged Footprint** | `10.0202 GiB` (`10,759,099,296 B`) compute wire / `10.8829 GiB` (`11,685,422,496 B`) text wire (vs. `10.0573 GiB` uniform `3.0 bpw` base); `14,218,151,341 B` (`13.2417 GiB`) serialized `25`-shard tensor payload (`14,218,368,189 B` file total) incl. `68,329,679` sparse CSR overflow entries (`3.84–3.85` / `5.10–5.22` effective bpw) |
| **Live VRAM Envelope (`8 GiB` RTX 3080)** | **`6.1063 GiB`** peak allocated (`6.9629 GiB` peak reserved; `4,191,360,896 B` across `1,056` `HYST_2` hot slots, `86.07%` serving hit rate) |

## **Benchmark Results & Pareto Evaluations**

All held-out evaluations were measured on disjoint WikiText-2 (`n=4` segments, `max_length=192`), Countdown (`n=6` NLL items; `n=4` `Pass@1` @ `K=3`, `n=1` @ `K=4`), and GSM8K (`n=6` NLL items; `n=2` `Pass@1` @ `K=3`) splits using raw tokenization (upstream `bos_token_id: null`, `eos=200006`) and explicit greedy decoding (`do_sample=False`) on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB)` with `0 B` backpropagation activations and `0` modifications to any of the `24.46B` routed expert parameters:

| Arm / Passes | `WT2_test` NLL (`n=4`) | `Countdown_hold` NLL (`n=6`, `Pass@1`) | `GSM8K_hold` NLL (`n=6`, `Pass@1`) | Contraction / Orbit Notes |
| :--- | :---: | :---: | :---: | :--- |
| Pre-Refinement Form A (`K=3`) | `2.438784` | `1.262549` (`1/4` = `25%`) | `1.077090` (`0/2` = `0%`) | Unrefined `A_16 Block-H4` + `G1..G3` baseline |
| **Form A Refined (`K=3`)** | **`2.442325`** | **`1.237713`** (**`2/4` = `50%`**) | **`1.085959`** (**`1/2` = `50%`**) | `-0.024836` CD NLL gain; `+0.008869` GSM NLL regression; `+0.003541` WT2 drift |
| Pre-Refinement Form A (`K=4`) | `2.888532` | `1.490845` (`0/1` = `0%`) | `1.281626` (`—`) | Period-2 overshoot (`post-K3 rho4=0.685166`, `cos34=0.237408`) |
| **Form A Refined (`K=4`)** | **`2.881669`** | **`1.497220`** (`0/1` = `0%`) | **`1.252984`** (`—`) | `-0.028642` GSM NLL, `-0.006863` WT2 NLL; `rho4=0.676245`, `cos34=0.267666` |
| Pre-Refinement Form A (`K=5`) | `2.675971` | `1.437873` (`—`) | `1.167280` (`—`) | Unrefined 5-pass baseline (`post-K3 rho5=0.263756`) |
| **Form A Refined (`K=5`)** | **`2.685086`** | **`1.461088`** (`—`) | **`1.195721`** (`—`) | `post-K3 rho5=0.297384`, `cos45=0.975617` |

*(An earlier base-bundle evaluation prior to `4,000 MiB` `HYST_2` capping and `15`-step ES measured `K=3` WT2 `2.438167`, CD `1.256394` [`Pass@1 = 0.25`], GSM `1.085803` [`Pass@1 = 0.50`]; `K=4` WT2 `2.886044`, CD `1.490299` [`0.0`], GSM `1.283221` [`0.25`]; `K=5` WT2 `2.812664`, CD `1.350763` [`0.0`], GSM `1.163222` [`0.50`].)*

### **Pre-Registered Acceptance Thresholds & Gate Outcomes (`KILL_FALSIFIED`)**

| Verification Gate Suite | Pre-Registered Thresholds | Measured Outcome | Status |
| :--- | :--- | :--- | :---: |
| **Base Reuse, `168` `BF16` & SECDED** | `convert_wall_s == 0.0`, `0` SECDED, `0` OOB, `168` `BF16` loop tensors, `0` bulk experts, `eta_voronoi == 0`, `h1_wire <= 10.1 GiB`, `exit45_wire <= 10.1 GiB`, `L20..23` exit protected, `non168_diff == 0.0` | `0.0s`, `0` SECDED, `0` OOB, `168` `BF16`, `0` experts, `eta_voronoi = 0`, `h1_wire = 10.0573 GiB`, `exit45 = 10.0202 GiB`, `L20..23` protected (`true`), `non168_diff = 0.0` | **`PASS`** |
| **Global `HYST_2` VRAM, Chatter & Speedup** | `alloc <= 6.2 GiB`, `reserved < 6.5 GiB`, `hit >= 85%`, `serving chatter cut >= 60%`, `Kirchhoff == 0`, `reload_max_abs_diff == 0.0`, `K=3 > 2.71 tok/s`, `< 24.692972 J/tok` | `alloc = 6.1063 GiB`, `hit = 86.07%`, `Kirchhoff = 0`, `reload_max_abs_diff = 0.0`, `3.608 tok/s` & `11.668025 J/tok` (pre-hardening build); **missed** `reserved = 6.9629 >= 6.5 GiB` and `serving chatter cut = 48.88% < 60%` (`94.75%` pre-serving) | **`FALSIFIED`** |
| **Full-Orbit `[6..17]` `K=3/4/5` Contraction** | `exact_leak <= 1e-6`, `soft_leak > 0.01`, `post-K3 rho4 < 0.618`, `rho5 < 0.618`, `step_ratio < 1.5`, `cos34 >= 0.75`, strict `K=4` NLL gains vs. `1.490299` CD / `1.283221` GSM / `2.886044` WT2 | `exact_leak = 3.663e-15`, `soft_leak = 1.188786`, `rho5 = 0.297384`, `step_ratio = 1.283992`, `K=4 GSM 1.252984` & `WT2 2.881669` improved; **missed** `rho4 = 0.676245 >= 0.618`, `cos34 = 0.267666 < 0.75`, `K=4 CD 1.497220 >= 1.490299` | **`FALSIFIED`** |
| **Hoisted Zero-Backprop `15`-Step ES** | `hoist_diff <= 1e-5`, `speedup >= 1.10x`, `logical_skip >= 0.125`, `updates >= 12`, `0 B` backprop, `0` experts modified, `K=3 CD gain > 0`, `K=3 GSM gain >= 0`, `WT2 drift <= 0.02`, `wall <= 720s`, `post_torch_alloc == 0.0`, `weights_stored == 0`, `upload_authorized == false` | `hoist_diff = 0.0`, `1.3451x`, `logical_skip = 0.125`, `15` updates, `0 B` backprop, `0` experts modified, `CD +0.024836`, `WT2 +0.003541`, `710.516s`, `0` stored repo weights, `upload_authorized = false`; **missed** `K=3 GSM gain = -0.008869` (`+0.008869` NLL drift), `4.72 MiB` (`4.723145 MiB`) pre-exit residual `torch.cuda` allocation | **`FALSIFIED`** |

### **Energy Efficiency & Power Profile**

Measured live on the **pre-hardening build (not post-audit shipped code; no post-hardening rerun archived)** using an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB)` as sole GPU occupant with `100 Hz` (`10 ms`) NVML INA3221 rail trapezoidal integration (`nvmlDeviceGetPowerUsage`, greedy `B=1`, `32` new tokens after warmup):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Peak Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `RTX 3080 Laptop` | Initial Form A `B=1, K=3` (`2.71 tok/s`, PyTorch unpack) | `66.920` | `69.170` | `24.692972` | `0.0405` | `0.219493` | `72` |
| `RTX 3080 Laptop` | Initial Form A `B=1, K=4` (`2.323 tok/s`, PyTorch unpack) | `68.106` | `70.196` | `29.320389` | `0.0341` | `0.260626` | `72` |
| **`RTX 3080 Laptop`** | **Pre-Hardening Form A `B=1, K=3` (`3.608 tok/s`, not post-audit code)** | **`42.103`** | `52.674` | **`11.668025`** | **`0.0857`** | `0.103716` | `63` |
| **`RTX 3080 Laptop`** | **Pre-Hardening Form A `B=1, K=4` (`2.781 tok/s`, not post-audit code)** | **`39.312`** | `52.527` | **`14.138215`** | **`0.0707`** | `0.125673` | `63` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Standard NVML telemetry schema fields logged in `*_verification_receipt.json`: `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`.)*

## **Getting Started**

Install the required dependencies:

`pip install -U torch transformers safetensors accelerate triton`

Load and run text inference via standard `transformers` (`trust_remote_code=True`):

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL_ID = "ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs"
device = "cuda:0" if torch.cuda.is_available() else "cpu"

tokenizer = AutoTokenizer.from_pretrained(MODEL_ID)
model = AutoModelForCausalLM.from_pretrained(
    MODEL_ID,
    trust_remote_code=True,
    dtype=torch.bfloat16,
)
model.to_hyst2_cuda(device)
model.eval()
model.set_loop_num_passes(3)

inputs = tokenizer(
    "Using numbers [3, 7, 10, 25] reach 110. Expression:",
    return_tensors="pt",
    add_special_tokens=True,
).to(device)
with torch.inference_mode():
    # Pass do_sample=False explicitly for deterministic greedy decoding
    # (generation_config.json preserves upstream do_sample=True, temperature=1.0).
    outputs = model.generate(**inputs, max_new_tokens=32, do_sample=False)
print(tokenizer.decode(outputs[0], skip_special_tokens=True))
print("HYST_2 stats:", model.get_hyst2_stats())

model.release_cuda_caches()
```

<details>
<summary>Standalone Integrity Verification & Manifest Check</summary>

```bash
hf download ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs --local-dir ./Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs
cd ./Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs

# 1. Verify SHA-256 digests across the 37 payload, config, tokenizer, & code files (of 39 total shipped files)
sha256sum -c SHA256SUMS

# 2. Verify *_verification_receipt.json canonical payload digest, manifest coverage (38 tracked files + receipt = 39), & 0 unexpected files
python3 -B - <<'PY'
import hashlib, json, pathlib

root = pathlib.Path(".")
receipt = json.loads(next(root.glob("*_verification_receipt.json")).read_text(encoding="utf-8"))
expected_payload = receipt.pop("payload_sha256")
canon = json.dumps(receipt, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
assert hashlib.sha256(canon).hexdigest() == expected_payload, "receipt payload_sha256 mismatch"
disk_files = {p.name for p in root.iterdir() if p.is_file()}
expected_files = set(receipt["file_sha256"]) | {next(root.glob("*_verification_receipt.json")).name}
assert disk_files == expected_files, f"unexpected/missing files: {disk_files ^ expected_files}"
for rel, exp in receipt["file_sha256"].items():
    actual = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    assert actual == exp, f"digest mismatch for {rel}"
print(f"RECEIPT_OK files={len(receipt['file_sha256'])} secded={receipt['total_syndrome_errors']}")
PY
```

</details>

<details>
<summary>Lattice Geometry, Zero-Drift Gauges & Full-Orbit ES Details</summary>

* **Zero-Drift `Inkling2Loop` Gauge Group `(G1..G3)`:**
  * `(G1)` Equilibrates `attn_norm.weight` against all `6` attention consumers on sliding layers and `{q, k, v}_input_norm.weight` independently against their split consumers (including dynamic `sconv.weight_proj`) on full-attention layers `{5, 11, 17, 23}` (`1.073e-6` `FP32` drift; `0.018034` `BF16` RMSNorm rounding difference).
  * `(G2)` Applies an intra-KV-head signed permutation $(\pi_g, \sigma_g)$ coherently across `wv_dv` rows, `v_sconv` channels, `gate_attn` rows, and `wo_ud` columns, commuting identically with `v_sconv`, unweighted `RMSNorm`, `repeat_kv`, and `sigmoid(gate_attn)`.
  * `(G3)` Equilibrates `mlp_norm.weight` against `mlp.gate.weight` and all `128` experts' `gate_up_proj` input columns in `16`-expert streaming chunks.
* **Exact-Nullspace Fixed-Point Solve & Full-Orbit `[6..17]` Optimization:**
  * Stage-0 Householder QR nullspace projection on `L17` achieves `3.663e-15` relative keep-leak onto calibration passes `1..3` (vs. `1.188786` for soft-penalty regularization), proving that single-layer `L17` adaptation cannot cure a period-2 orbit spanning all `12` loop layers `L6..17`.
  * Joint `K=3 + K=4` prefix-hoisted (`L0..5`, `1.3451x` speedup, `0.0` diff) `LOO-ROLL` + orthogonal rank-1 `EGGROLL` + Plastic-$\phi_d$ QMC + `FT_PIWL` ran `15` zero-backprop updates (`seed=18321`, `710.516 s` GPU wall, `8` OOD-clamp reverts) touching strictly the `168` `BF16` loop-core tensors (`0` of `24.46B` experts touched).
* **Triton & `HYST_2` Runtime:**
  * `HYST_2` uses a `4,000 MiB` (`4,194,304,000 B`) packed slab budget with `3x` weighting on `[6..17]`, `MIN_ONTIME=4`, and `theta_hi=1.50`. Pre-serving warmup logged `94.75%` chatter reduction (`35,875` vs. `682,923` LRU swaps; `59.49%` cold-start hit rate); serving logged `86.07%` hit rate (`100,047` hits / `16,193` misses), `48.88%` chatter reduction (`10,028` vs. `19,615` LRU swaps), and `0` Kirchhoff imbalance.
  * **Serving Kernels & Telemetry Provenance:** `a16_h4_fused_gemv_b1` computes `B=1` linear layers and `lm_head` directly from packed `A_16` buffers with delta-subtracted CSR overflow updates (`2 * (ov - k_old) * sc * xv`) without materializing `BF16` weight matrices; the `3.608 tok/s` / `11.668025 J/tok` (`K=3`) and `2.781 tok/s` / `14.138215 J/tok` (`K=4`) telemetry was measured on the pre-hardening verification build prior to post-audit overflow delta subtraction, version-keyed CSR caching, and `_load_from_state_dict` invalidation (no post-hardening throughput/energy rerun is archived). *(Note: an unarchived pre-release `unpack_a16` microbenchmark bring-up note cited `62.7x` / `0.0879 ms` vs. `5.508 ms` PyTorch, `0.0` max diff, but no standalone microbenchmark script or raw timing artifact is persisted in the verification archive, so kernel claims rely solely on the pre-hardening end-to-end serving numbers above.)*

</details>

## **Custom Infrastructure Stack & Source Repositories**

Every open-source component used to design, quantize, verify, and execute this release is publicly available below:

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` quantization & `A16-HF-v1` container | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` CUDA/PTX & Intel `AVX-512` VBMI/VNNI inference kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Formally verified pure-`Init` `Lean 4.36.0` compiler targeting zero-spill `sm_86` & `AVX-512` kernels | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology & `.sys` hardware fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation & Rollback** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds & zero-drift rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Period-2 `K=3/4/5` Loop Oscillation & Small-Sample `Pass@1` Caveat** – While the `15`-step full-orbit `[6..17]` zero-backprop ES run improved `K=3` Countdown (`1/4 -> 2/4` `Pass@1`, `-0.024836` NLL on `n=6`), `K=3` GSM8K greedy accuracy (`0/2 -> 1/2` `Pass@1`), and `K=4` GSM8K/WT2 NLL (`-0.028642` / `-0.006863`), the underlying `K=3/4/5` period-2 nearly orthogonal oscillation across `L6..17` was only partially damped: post-`K=3` `rho4` stayed at `0.676245` (`>= 0.618`), `cos(h3, h4)` remained `0.267666` (`< 0.75`), `K=4` Countdown drifted slightly (`1.490845 -> 1.497220`), `K=3` GSM8K NLL rose `+0.008869` nats (`1.077090 -> 1.085959`), and `K=5` NLL degraded slightly across all three splits (`WT2 +0.009115`, `CD +0.023215`, `GSM +0.028441`). Because `Pass@1` subsets are small (`n=4` Countdown, `n=2` GSM8K), greedy pass-rate changes represent single-item shifts and should not be extrapolated as large-sample benchmarks.
* **VRAM Reservation, Runtime SECDED & Pre-Hardening Telemetry Scope** – Live peak allocated VRAM sits within `8 GiB` at **`6.1063 GiB`** (`<= 6.2 GiB` target), but PyTorch allocator peak reserved memory reached **`6.9629 GiB`** (`> 6.5 GiB` nominal cap), and `HYST_2` chatter reduction over LRU measured `94.75%` during pre-serving evaluation vs. `48.88%` during `B=1` serving (`86.07%` hit rate). `to_hyst2_cuda()` checks an `8`-row `[16, 11, 4]` SECDED sample on every quantized linear and expert `0` of every quantized MoE projection (`1,448` rows across all `181` quantized modules), while per-token decode passes disable per-step syndrome checks (`verify_syndrome=False`) for throughput; full tensor syndrome verification remains available via `dequantize(..., verify_syndrome=True)` and `unpack_expert0_syndrome()`. CSR overflow metadata (`qov_rowptr`, `qov_col`, `qov_val`) and row-slice CSR pointers are version-keyed (`_version` + `_load_from_state_dict` invalidation) and cached in the A16 linear layer (`validate_csr_once()` / `_row_csr_cache`) and `_PackedExpertStorage` (`_slice_cache`) so neither fused `B=1` decode nor prefill `_unpack_rows()` incurs per-call GPU-CPU `.item()` syncs. All live throughput/energy numbers (`3.608 tok/s`, `11.668025 J/tok`, `2.781 tok/s`, `14.138215 J/tok`) come from the **pre-hardening build (not post-audit shipped code; no post-hardening throughput/energy rerun is archived)**.
* **Tokenizer & Decoding Scope** – Upstream `tokenizer_config.json` defines `bos_token_id: null` (no BOS token is prepended by `add_special_tokens=True`), and `generation_config.json` retains upstream sampling defaults (`do_sample=true, temperature=1.0`); pass `do_sample=False` explicitly for deterministic greedy generation.
* **Text-Only `transformers` Load Scope** – Multimodal vision tower weights from `thinkingmachines/Inkling-2-Mini` and `processor_config.json` are omitted from this text-only release (the custom `include_vision` flag is false), while `vision_config` is retained inside `config.json` strictly so upstream `Inkling2LoopConfig.validate_architecture()` (`vision_config.text_hidden_size == text_config.hidden_size`) succeeds cleanly; `config.json` sets a custom `model_type` so loaders fail closed unless `trust_remote_code=True`, and `forward()` / `get_image_features()` raise an explicit `ValueError` if image inputs are passed.
* **Hardware & Telemetry Provenance** – The `31 GiB` host RAM and `80 W` GPU class describe the host workstation specification; all throughput and NVML energy readings carry `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (`NVIDIA GeForce RTX 3080 Laptop GPU`, `100 Hz` INA3221 rail integration).
* **License Inheritance** – Inherited **Apache License 2.0** from [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) (`Copyright 2026 Thinking Machines Lab, Inc.`; derivative quantization, runtime loader, and loop-orbit refinement `Copyright 2026 Moissanite Labs / Foundation-0`; full text in [`LICENSE`](LICENSE), attribution notice in [`NOTICE_UPSTREAM_LICENSE.txt`](NOTICE_UPSTREAM_LICENSE.txt)).

## **Citation**

```bibtex
@misc{moissanitelabs2026inkling2forma,
  title={Moissanite Inkling-2-Mini Form A: Lattice-Quantized Inference with Hugging Face transformers and Full-Orbit Loop Contraction},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs}}
}
```
