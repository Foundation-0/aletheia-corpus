"""Generate the card only after checking the staged measurement receipts."""
import json
import hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
V = Path.home()/'hf-releases/Dory-2.0-4B-CrystalSpec-v2'


def require(value, reason):
    if not value:
        raise RuntimeError(reason)


def read(name):
    return json.loads((V/name).read_text())


def main():
    ab = json.loads((HERE/'V2_SURGICAL_RESULTS.json').read_text())
    require(ab.get('winner') and ab['status']=='AWAITING_VERIFICATION','no selected build')
    manifest = read('quant_manifest.json')
    training = read('TRAINING_METRICS.json')
    power = read('NVML_TELEMETRY.json')
    require(training['pass'] and training['end_allocated_bytes']==0 and
            ab['winner']==manifest['arm'] and ab['end_allocated_bytes']==0,'release gates')
    require(power['energy_power_status']=='UNCONTROLLED_LAPTOP_NOT_CLAIMED' and power['samples'],'NVML')
    for filename,k in [('model.safetensors','model_sha256'),('mtp4_sidecar_w8.safetensors','sidecar_sha256')]:
        with (V/filename).open('rb') as f:
            require(hashlib.file_digest(f,'sha256').hexdigest()==manifest[k],filename)
    require(training['model_sha256']==manifest['model_sha256'],'benchmark from different model')
    arms = ab['arms']
    proto = arms['ANCESTOR_STAGE1B']
    bf = arms['BASE_BF16']
    eq = arms['V2_EQ_RMS_GAUGE']
    v = training['quality']
    require(eq['payload_bytes']==proto['payload_bytes']==3049760000,'equal size')
    name = manifest['arm']
    names = {'V2_PARETO_W8_GAUGE':'W8 on all 29 attention output projections'}
    desc = names.get(name,'W8 on all 14 recurrent attention output projections')
    nbytes = manifest['payload_bytes']
    results = []
    for label,row in [('NVIDIA BF16 (8.23 GB)',bf),('CrystalSpec v1 Prototype (2.84 GiB)',proto),
                       ('Equal size (2.84 GiB)',eq),('CrystalSpec v2 (%.5f GiB)' % (nbytes/2**30),v)]:
        values = [row['ppl']['k4'][key] for key in ('wt2','c4','math','wt2_1024')]
        values.extend(row['eval12'][domain]['nll'] for domain in ('prose','stem'))
        values.extend(row['eval12']['pooled'][key] for key in ('kl','top1'))
        results.append('| '+label+' | '+' | '.join(f'{n:.5f}' for n in values)+' |')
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
    clip = {'none':'no clipping','eb':'a damped search down to 90%','iso':'uniform weighting down to 84%'}[manifest['down']]
    text = f"""---
license: other
license_name: openmdw-1.1
license_link: https://openmdw.ai/license/1-1/
base_model: [nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16]
library_name: transformers
pipeline_tag: text-generation
tags:
  - quantized
  - custom_code
  - causal-lm
---

# Dory 2.0-4B CrystalSpec v2

CrystalSpec v2 runs NVIDIA's Dory 2.0-4B language model on a single laptop GPU. Dory reuses 24 of its 52 layers four times. An error in a shared layer can therefore change the input to that same layer on the next pass. This version uses {desc}.

<p align="center"><a href="https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16">Base model</a> · <a href="https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype">Prototype</a> · <a href="./TRAINING_METRICS.json">Measurements</a></p>

## Model overview

The build replaces 405 tensors in the BF16 model with the prototype adaptation before quantisation. The main file holds {manifest['w4']} four-bit and {manifest['w8']} eight-bit modules. Each group of 128 weights shares a half-precision scale. The optional four-head predictor is separate. Neither decoding helper needs it.

The equal-size experiment moved projections in layers {', '.join(map(str,eq['outer_demoted']))} from eight to four bits, freeing 56,623,104 bytes. Nine recurrent output projections took 42,467,328 bytes and the value projection in layer 39 took 14,155,776. Both payloads contain 3,049,760,000 bytes. File headers have different sizes.

Calibration used 1,024 tokens each of prose, technical text, WikiText-2, C4 and maths. The search added {manifest['damping']} times the mean input second moment to each channel's second moment. Eight-bit weights and gates kept their full range. Four-bit feed-forward output projections used {clip}. Other four-bit projections used a floor of 84%.

The build folded a channel scale into the weights with exponent parameter {manifest['fold']} and rescaled the squared ReLU channels with parameter {manifest['relu']}. The resulting payload differs from the prototype by {nbytes-proto['payload_bytes']:+,} bytes.

## Benchmark results

The first four scores are perplexities at four loops. The 256-token windows cover WikiText-2, C4 and maths. The 1,024-token window comes from a separate part of WikiText-2. Lower values indicate a higher probability for the observed text.

| Model | WT2 | C4 | Maths | WT2 1024 | Prose NLL | STEM NLL | KL | Top-1 agreement |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
{chr(10).join(results)}

The last four columns cover {v['eval12']['pooled']['tokens']:,} predictions across 12 passages. Negative log likelihood (NLL) measures the cost of the observed tokens in nats. KL measures how far the predictions move from BF16. Agreement counts the fraction of positions where both models chose the same token. These passages informed model selection, which limits conclusions about unseen text.

<details><summary>Generation, long context and loop stability</summary>

The native thinking template produced {training['gen12']['correct']} correct answers on 12 short arithmetic and code prompts with a 1,024-token limit. Each answer had to close its reasoning section, give the expected integer and stop.

Both cache modes recovered the six-digit key halfway through an 8,192-token prompt. Sharing the final loop's keys and values changed {long['last_loop']['flips']} of 1,024 top predictions on a separate WikiText-2 continuation. Both runs received the same preceding tokens.

A small perturbation at loop four gave a Lyapunov exponent of {lam('clamped_k4'):+.5f} by loop eight with the fourth loop's conditioning held fixed. Rescaling conditioning to eight loops gave {lam('native_rescaled'):+.5f}. The test measures how fast nearby states separate. It does not establish the quality of eight-loop answers.

</details>

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

Each timing includes one 64-token prompt and 64 generated tokens on {training['gpu']}. The [NVML trace](./NVML_TELEMETRY.json) records samples at a target of 100 Hz. Peak PyTorch allocation was {training['peak_bytes']/2**30:.3f} GiB. The peak device reading was {power['peak_used_mib']:.1f} MiB.

| Method | Tokens/s | W | J/token | Tokens/J | Wh |
|---|---:|---:|---:|---:|---:|
{chr(10).join(lines)}

The target accepted {dec['accepted']} of {dec['proposed']} proposals. Serial verification matched greedy decoding on all 64 tokens. The margin policy selected two loops {dec['k2_exits']} times and produced {dec['direct_margin_differences']} different tokens. The small sample gives a timing for this prompt only.

## Getting started

Download the full repository and review the Python files before enabling custom code. The model uses PyTorch, Transformers, Accelerate, Safetensors and Triton on CUDA.

```bash
hf download ahrazzle/Dory-2.0-4B-CrystalSpec-v2 --local-dir ./dory2-crystalspec-v2
(cd ./dory2-crystalspec-v2 && sha256sum -c SHA256SUMS)
```

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

path = "./dory2-crystalspec-v2"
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

The main tensor payload contains {nbytes:,} bytes. The file occupies {manifest['file_bytes']:,} bytes including its header. Its SHA-256 digest is `{manifest['model_sha256']}`.

NVIDIA's Dory weights retain the [OpenMDW agreement](./LICENSE). The bundled model code retains the [Apache licence](./LICENSE-APACHE-2.0.txt). The [upstream notice](./NOTICE_UPSTREAM_LICENSE.txt) identifies the base revision and prototype.

</details>
"""
    (V/'README.md').write_text(text)
    (HERE/'MODEL_CARD_DRAFT.md').write_text(text)


if __name__ == '__main__':
    main()
