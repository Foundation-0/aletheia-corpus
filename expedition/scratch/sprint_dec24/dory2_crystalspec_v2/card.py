"""Generate the card only after checking the staged measurement receipts."""
import json
import hashlib
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
V = Path.home()/'hf-releases/Dory-2.0-4B-CrystalSpec-v2'


def require(value, reason):
    if not value:
        raise RuntimeError(reason)


def read(name):
    return json.loads((V/name).read_text())


def main():
    ab = json.loads((HERE/'V2_SELECTED_EXPORT.json').read_text())
    require(ab.get('winner') and ab['status']=='AWAITING_VERIFICATION','no selected build')
    manifest = read('quant_manifest.json')
    training = read('TRAINING_METRICS.json')
    power = read('NVML_TELEMETRY.json')
    require(training['pass'] and training['end_allocated_bytes']==0 and
            ab['winner']==manifest['arm'] and ab['end_allocated_bytes']==0,'release gates')
    require(power['energy_power_status']=='UNCONTROLLED_LAPTOP_NOT_CLAIMED'
            and power['target_hz']==100 and 99 <= power['measured_hz'] <= 101
            and power['samples'], 'missing 100 Hz NVML measurements')
    for filename,k in [('model.safetensors','model_sha256'),('mtp4_sidecar_w8.safetensors','sidecar_sha256')]:
        with (V/filename).open('rb') as f:
            require(hashlib.file_digest(f,'sha256').hexdigest()==manifest[k],filename)
    require(training['model_sha256']==manifest['model_sha256'],'benchmark from different model')
    arms = ab['arms']
    proto = arms['ANCESTOR_STAGE1B']
    bf = arms['BASE_BF16']
    v = training['quality'] | {
        'gen12': training['gen12'],
        'long': training['long'],
        'greedy_tps': power['phases']['greedy_k4']['tokens_per_second'],
    }
    nbytes = manifest['payload_bytes']
    require(nbytes==3266815232 and proto['payload_bytes']==3049760000,'unexpected payload')
    deltas = training['comparisons']
    specs = [
        ('WikiText-2 perplexity ↓', 'wt2', lambda r: r['ppl']['k4']['wt2'], '.5f'),
        ('C4 perplexity ↓', 'c4', lambda r: r['ppl']['k4']['c4'], '.5f'),
        ('Maths perplexity ↓', 'math', lambda r: r['ppl']['k4']['math'], '.5f'),
        ('WikiText-2 1,024 perplexity ↓', 'wt2_1024', lambda r: r['ppl']['k4']['wt2_1024'], '.5f'),
        ('Three-corpus geometric mean ↓', 'k4_geomean', lambda r: r['k4_geomean'], '.5f'),
        *[(f'{label} NLL ↓', domain+'_nll',
           lambda r, d=domain: r['eval12'][d]['nll'], '.5f')
          for domain, label in (('pooled','Pooled'), ('prose','Prose'), ('stem','STEM'))],
        ('Pooled KL vs BF16 ↓', 'pooled_kl', lambda r: r['eval12']['pooled']['kl'], '.5f'),
        ('Pooled top-1 vs BF16 ↑', 'top1', lambda r: r['eval12']['pooled']['top1'], '.2%'),
        ('Greedy tokens/s ↑', 'greedy_tps', lambda r: r['greedy_tps'], '.3f'),
    ]
    results = []
    def table_row(label, values, key):
        comparisons = [deltas[ref][key].capitalize() for ref in ('BASE_BF16', 'ANCESTOR_STAGE1B')]
        results.append('| ' + ' | '.join([label, *values, *comparisons]) + ' |')

    results.append(f"| Main tensor payload ↓ | {bf['payload_bytes']:,} B | "
                   f"{proto['payload_bytes']:,} B | {nbytes:,} B | Win | Loss |")
    for label, key, get, spec in specs:
        table_row(label, [format(get(row), spec) for row in (bf, proto, v)], key)
    table_row('Generation answers ↑', [f"{r['gen12']['correct']}/12" for r in (bf, proto, v)], 'gen12')
    table_row('8K passkey, per-loop / shared',
              [' / '.join('hit' if r['long'][mode]['hit'] else 'miss'
                          for mode in ('per_loop','last_loop')) for r in (bf, proto, v)], 'passkey')
    dec = training['decode']
    phases = power['phases']
    long = training['long']
    def lam(mode):
        return training['lyapunov'][mode]['per_k']['k8']['lambda_L_cum']
    lines = []
    for key,label in [('greedy_k4','Four loops'),('self_spec','One-loop draft with four-loop verification'),
                      ('direct_margin','Two-loop margin test')]:
        s = phases[key]
        lines.append(f"| {label} | {s['tokens_per_second']:.2f} | {s['nvml_avg_power_w']:.2f} | {s['energy_j_per_tok']:.3f} | {s['energy_tok_per_j']:.3f} | {s['energy_wh_run']:.5f} |")
    text = f"""---
license: other
license_name: openmdw-1.1
license_link: https://openmdw.ai/license/1-1/
base_model:
  - nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16
base_model_relation: quantized
library_name: transformers
pipeline_tag: text-generation
language:
  - en
tags:
  - dory2
  - crystalspec
  - quantized
  - custom_code
  - mixed-precision
  - safetensors
---

# Dory 2.0-4B CrystalSpec v2

CrystalSpec v2 is a mixed 4-bit and 8-bit version of NVIDIA's Dory 2.0-4B for research on looped language models. Dory reuses 24 of its 52 layers four times. An error inside that block changes what the next loop receives, so this build keeps every attention output projection at eight bits.

<p align="center"><a href="https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16">Base model</a> · <a href="https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype">Prototype</a> · <a href="./TRAINING_METRICS.json">Measurements</a></p>

## Model overview

The build replaces {manifest['adapter_count']} tensors in the BF16 model with the prototype adaptation before quantisation. The main file holds {manifest['w4']} four-bit modules and {manifest['w8']} eight-bit modules, including the embedding and language model head. Each group of 128 weights shares a half-precision scale. Activations use BF16.

| Property | Value |
|---|---|
| Base revision | `{ab['snapshot']}` |
| Main tensor payload | {nbytes:,} B ({nbytes/2**30:.3f} GiB) |
| Main file including header | {manifest['file_bytes']:,} B |
| W8 projection pins | 16 feed-forward output projections, all 29 attention output projections, and the value projection in layer 39 |
| Optional sidecar | Four future-token prediction heads. The two decoding helpers below work without it. |

Calibration used 5,120 tokens across prose, technical text, WikiText-2, C4 and maths. No 128-token window was shared with the scored blocks. The maths calibration text contains repeats. The quantiser adds {manifest['damping']:.2f} times the mean input second moment to each channel's second moment before selecting clipping scales.

Eight-bit weights and the four-bit decay gate keep the full range. Four-bit feed-forward output projections search down to 90% of the maximum absolute weight within each group. Other four-bit projections search down to 84%. The build folds a channel scale into the normalisation and adjacent weights with parameter {manifest['fold']:.2f}, and rescales squared ReLU channels with parameter {manifest['relu']:.2f}.

Squared ReLU makes the feed-forward rescaling possible. Multiplying the input to that activation by a positive scale multiplies the output by its square, so the next projection can divide it back out. The normalisation fold also rescales the affected conditioning paths in the shared layers. The identities hold before rounding.

## Benchmark results

The perplexities use four loops. The geometric mean combines WikiText-2, C4 and maths at 256 tokens. The 1,024-token score comes from a separate part of WikiText-2. Lower perplexity means the model assigned more probability to the observed tokens.

| Metric | BF16 base | Stage-1B prototype | CrystalSpec v2 | v2 vs BF16 | v2 vs Stage-1B |
|---|---:|---:|---:|---|---|
{chr(10).join(results)}

The v2 payload is **207 MiB larger** than Stage-1B ({nbytes-proto['payload_bytes']:,} B). It improves the geometric mean, pooled negative log likelihood and agreement with BF16. Stage-1B has lower C4 perplexity by {v['ppl']['k4']['c4']-proto['ppl']['k4']['c4']:.5f} and lower STEM loss by {v['eval12']['stem']['nll']-proto['eval12']['stem']['nll']:.5f}.

BF16 has lower prose loss by {v['eval12']['prose']['nll']-bf['eval12']['prose']['nll']:.5f} and serves as its own reference for KL and top-1 agreement.

The NLL, KL and agreement scores cover {v['eval12']['pooled']['tokens']:,} predictions across 12 passages. NLL measures the cost of observed tokens in nats. KL measures how far the predicted token distribution moves from BF16. Top-1 agreement counts positions with the same highest-scoring token. These passages informed model selection.

The reference rows are archived from the same local benchmark protocol. The v2 row comes from an independent reload of the release files. The BF16 model streamed some layers from CPU, so its speed also reflects CPU transfers. Each greedy measurement covers a 64-token prompt and 64 generated tokens.

In the earlier candidate run, v2 reached {arms[manifest['arm']]['greedy_tps']:.3f} tokens/s, below Stage-1B at {proto['greedy_tps']:.3f}. These short timings measure the runs as observed on the laptop.

<details><summary>Generation, long context and loop stability</summary>

The native thinking template produced {training['gen12']['correct']} correct answers on 12 short arithmetic and code prompts with a 1,024-token limit. Each answer had to close its reasoning section, give the expected integer and stop. The BF16 and Stage-1B references both scored 12/12.

Both cache modes recovered the six-digit key placed halfway through one 8,192-token prompt. Sharing the final loop's keys and values changed {long['last_loop']['flips']} of 1,024 top predictions on a separate WikiText-2 continuation. Both runs received the same preceding tokens.

A small perturbation at loop four gave a Lyapunov exponent of {lam('clamped_k4'):+.5f} by loop eight with the fourth loop's conditioning held fixed. Rescaling conditioning to eight loops gave {lam('native_rescaled'):+.5f}. The test measures how fast nearby states separate. Answer quality at eight loops is outside its scope.

</details>

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

Each timing includes one 64-token prompt and 64 generated tokens on {training['gpu']}. The [NVML trace](./NVML_TELEMETRY.json) averaged {power['measured_hz']:.3f} Hz. Peak PyTorch allocation was {training['peak_bytes']/2**30:.3f} GiB and returned to 0 B. Device memory peaked at {power['peak_used_mib']:.0f} MiB and temperature reached {power['gpu_temp_c']} °C.

| Method | Tokens/s | W | J/token | Tokens/J | Wh |
|---|---:|---:|---:|---:|---:|
{chr(10).join(lines)}

The target accepted {dec['accepted']} of {dec['proposed']} proposals. Serial verification matched greedy decoding on all 64 tokens. The margin policy selected two loops {dec['k2_exits']} times. Its output differed from greedy at {dec['direct_margin_differences']} positions. The small sample gives a timing for this prompt only.

## Getting started

Download the full repository and review the Python files before enabling custom code. The model uses PyTorch, Transformers, Accelerate, Safetensors and Triton on CUDA.

The packaged loader was checked with PyTorch {training['torch']} and Transformers {version('transformers')}.

```bash
hf download ahrazzle/Dory-2.0-4B-CrystalSpec-v2 --local-dir ./Dory-2.0-4B-CrystalSpec-v2
(cd ./Dory-2.0-4B-CrystalSpec-v2 && sha256sum -c SHA256SUMS)
```

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

path = "./Dory-2.0-4B-CrystalSpec-v2"
tok = AutoTokenizer.from_pretrained(path, trust_remote_code=True, local_files_only=True)
model = AutoModelForCausalLM.from_pretrained(
    path, trust_remote_code=True, local_files_only=True,
    dtype=torch.bfloat16, device_map={{"": "cuda:0"}},
).eval()
prompt = tok.apply_chat_template(
    [{{"role": "user", "content": "What is 13 times 17?"}}],
    add_generation_prompt=True, enable_thinking=True, medium_effort=True, tokenize=False,
)
ids = tok(prompt, add_special_tokens=False, return_tensors="pt").input_ids.to("cuda")
with torch.inference_mode():
    answer = model.generate_self_spec(ids, max_new_tokens=1024, draft_loops=1, target_loops=4)
print(tok.decode(answer[0, ids.size(1):], skip_special_tokens=True))
```

## Runtime and limitations

The [runtime](./modeling_dory2.py) uses dense squared ReLU and resolves equal scores by choosing the lowest token index. A repeated four-token suffix can supply a draft. Otherwise a one-loop pass reads the committed cache. The verifier checks one token at a time, so acceptance alone does not imply a speedup.

For approximate decoding, call `model.generate_direct_margin(ids, tau=1.0)`. A small gap between the two largest scores triggers a four-loop retry. Both helpers accept a single unpadded prompt. The default shared cache stores BF16. Use `kv_cache_dtype="q8_0"` for eight-bit storage. The runtime rejects four-bit keys.

<details><summary>File verification and attribution</summary>

The SHA-256 digest for the main weight file is `{manifest['model_sha256']}`. The [quantisation manifest](./quant_manifest.json) records the recipe and the sidecar digest.

NVIDIA's Dory weights retain the [OpenMDW agreement](./LICENSE). The bundled model code retains the [Apache licence](./LICENSE-APACHE-2.0.txt). The [upstream notice](./NOTICE_UPSTREAM_LICENSE.txt) identifies the base revision and prototype.

</details>

## Citation

The base architecture is described in [One Model to Loop Them All: Elastic Latent Recurrence for Language Models](https://arxiv.org/abs/2610.12582).
"""
    (V/'README.md').write_text(text)


if __name__ == '__main__':
    main()
