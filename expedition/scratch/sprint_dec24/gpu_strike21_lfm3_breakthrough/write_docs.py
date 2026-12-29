import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from tables import *
promote=(R/"parity.json").exists() and get("parity")["quality_and_runtime_pass"]
src=(D/"README.md").read_text()
if "## Findings" in src:src=src[:src.index("## Findings")]+src[src.index("## Reproduce the checks"):]
summary=Path("conclusion.txt").read_text().strip()
order=Path("order.txt").read_text().strip()
levels=Path("levels.txt").read_text().strip()
intro=f"""## Findings

{summary}

The selection rows gave the lowest KL to {S["ranks"]["kl"]}. The lowest combined score went to {S["ranks"]["loss"]}. The table uses the same split order for PPL as for KL. Wins count windows with lower KL out of 56. The last column counts exact teacher matches out of eight prompts per task.

{metrics()}

{order}

{levels}

The shared table replaces the 16 constants in the loader and adds no checkpoint bytes. The individual tables use 4,896 bytes in a separate file. Neither change adds inference operations. The [full measurements](results/audit.json) include every reflection and the [selection record](results/selection.json) includes both scores.
"""
if (R/"parity.json").exists():
    p=get("parity")
    info=get("storage")
    intro+=f"""
## Runtime

The [cold reload](results/reload.json) matched all 176 logit blocks over 22,528 targets. The [three pairs](results/parity.json) measured {info["selected"]} at {100*p["retention"]:.4f}% of A's throughput by median ratio. Each run used 64 prefill tokens, 16 warmup steps, another prefill and 128 timed steps. The memory column gives the largest reading.

{bench()}

These RTX 3080 Laptop GPU readings include other board loads. Temperature and power limits varied. The energy status is `UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
"""
(D/"README.md").write_text(src.replace("## Reproduce the checks",intro+"\n## Reproduce the checks"))
if not promote:sys.exit(0)
name=info["selected"]
r=A[name]
g=T["gates"][info["arm"]]
card=f"""---
library_name: transformers
license: other
license_name: lfm-open-license-1.0
license_link: https://huggingface.co/LiquidAI/LFM3-1.7B/blob/f72dfe953f534820b0cbbbff63b003fd2d43ced5/LICENSE
pipeline_tag: text-generation
base_model:
  - LiquidAI/LFM3-1.7B
tags:
  - quantization
  - safetensors
  - text-generation
---

# LFM3-1.7B SphereMap LUT4 Deconv v3

This local candidate compresses LiquidAI/LFM3-1.7B to four-bit indices in 153 linear projections. The included loader runs the packed model on CUDA. The tied token embeddings and final normalisation use BF16.

{Path("card_summary.txt").read_text().strip()}

## Load the checkpoint

Keep the whole directory together. The loader reconstructs the column signs and lookup table. Use Python 3.12 with PyTorch 2.15.0+cu132, Transformers 5.24.0, Triton 3.9.0, tokenizers 0.23.3 and safetensors 0.8.0. Run the following commands inside the directory.

```bash
sha256sum -c SHA256SUMS
python3 -I -B test_cpu.py
python3 -I -B verify_gpu.py
```

For a forward pass, run this example from the same directory.

```python
import torch
from transformers import AutoConfig
from lut4 import load_packed

config = AutoConfig.from_pretrained(".", local_files_only=True)
model = load_packed(config, "model.safetensors").cuda()
with torch.inference_mode():
    ids = torch.tensor([[config.bos_token_id]], device="cuda")
    print(model(input_ids=ids, use_cache=False).logits.shape)
```

## Format and calibration

Each set of 64 columns uses a signed Hadamard transform. Each pair of four-bit indices takes one byte. One FP16 scale per group sets the size of the 16 lookup values. Fitting kept the packed indices fixed. The checkpoint contains {info["bytes"]:,} bytes, the same size as the original packed model A.

The source revision is `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. The checkpoint SHA-256 is `{info["winner_sha256"]}`. See [verification.json](verification.json) for the source hash, modified tensors and prefix checks.

Of 64 windows of 256 targets, 48 supplied the fit, eight tuned the settings and eight selected the candidate before evaluation. No eight-token sequence or 64-character span from calibration appeared in the test windows or prompts.

## Held-out measurements

Forward KL measures the difference from the original BF16 next-token distribution in nats per target. Reference perplexity (PPL) measures how well the model predicts the actual text. Lower is better. M2 fits scales twice. The earlier v1 fits scales once and adjusts the final normalisation. The last column compares the reduction from A with the reduction achieved by M2.

{key_table(name)}

{name} won {r["wins_A"]}/56 windows over A, {r["wins_v1"]}/56 over v1 and {r["wins_M2"]}/56 over M2 on KL. Reversing the scale changes around A with the original norm won {g["null_short"]}/24 short and {g["null_long"]}/32 longer windows. The cold load matched all 176 logit blocks across 22,528 targets.

Wiki 16K uses 32 windows of 512 targets. Each other set uses eight windows of 256. The candidate matched all 16 greedy teacher tokens on {r["math"]["exact16"]}/8 GSM8K and {r["arc"]["exact16"]}/8 ARC-Challenge prompts. This small comparison leaves answer accuracy and long context performance untested.

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**

`UNCONTROLLED_LAPTOP_NOT_CLAIMED`

On one RTX 3080 Laptop GPU, the median paired decode rate was {100*p["retention"]:.4f}% of A. Each trial warmed up for 16 tokens, repeated a 64-token prefill and timed 128 cached greedy steps. NVML measured board power. The table gives medians across three pairs and peak memory. See [measurements.json](measurements.json) for each trial.

{bench()}

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Implementation and licence

[lut4.py](lut4.py) contains the packed loader, the Triton decode kernel and the expansion path. [test_cpu.py](test_cpu.py) checks the tensor layout and hashes. [verify_gpu.py](verify_gpu.py) checks four causal prefixes on the measured GPU configuration.

The original [LFM Open License v1.0](LICENSE) accompanies this conversion. See [NOTICE](NOTICE) and [the upstream licence copy](NOTICE_UPSTREAM_LICENSE.txt).
"""
(HF/"README.md").write_text(card)
