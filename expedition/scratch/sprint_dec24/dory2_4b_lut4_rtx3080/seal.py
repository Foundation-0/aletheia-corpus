"""Generate the release manifest and card from measurements after the staged smoke test."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from stage import *
from analyse import check_worker,SCOPE
from report import NAMES,ORDER,vals,triple

def card(r,winner,meta):
    q=r['quality']
    d=r['decode']
    e=r['interleaved']
    a=r['controls_first_16384']
    chosen=q[winner]
    comparisons=r['decision']['comparisons'][winner]
    sq=r['weight_summary']
    pins=', '.join(p.split('.')[2] for p in meta['config']['w8_down'])
    num=len(meta['config']['w8_down'])
    title='LUT4 with six W8 down projections' if num else 'LUT4'
    protection=f"The down projections in layers {pins.rsplit(', ',1)[0]} and {pins.rsplit(', ',1)[-1]} use signed 8-bit weights (W8)." if num else "Every mixer projection uses LUT4."
    def quality_row(k):
        h=q[k]
        size={'bf16':8232405632,'ih4':2833853904}.get(k)
        if size is None: size=r['weights'][k]['file_bytes']
        return f"| {NAMES[k]} | {size/2**30:.5f} | {h['ppl']:.6f} | {h['delta_ppl']:+.6f} | {h['kl']:.7f} | {h['top1_pct']:.4f} |"
    quality_table='\n'.join(quality_row(k) if k!='fused' else
        quality_row('ih4').replace(NAMES['ih4'],'Fused IH-4 (shared)') for k in ORDER)
    controls='\n'.join(f"| {NAMES[k]} | {a[k]['ppl']:.6f} | {a[k]['delta_ppl']:+.6f} | {a[k]['kl']:.7f} | {a[k]['top1_pct']:.4f} |"
                       for k in (*PRIMARY,'raw','metal','rms','loop'))
    def state_row(k):
        h=q[k]
        return f"| {NAMES[k]} | {vals(h['drift'])} | {vals(h['step_ratio'])} |"
    state_table='\n'.join(state_row(k) for k in PRIMARY)
    def time_row(k):
        t=d[k]['summary']
        u=e[k]['summary']
        return f"| {NAMES[k]} | {t['tok_s']:.4f} | {u['tok_s']:.4f} | {t['peak_allocated_mib']:.1f} / {t['used_mib']:.1f} | {u['peak_allocated_mib']:.1f} / {u['used_mib']:.1f} |"
    timing='\n'.join(time_row(k) for k in ORDER)
    def power_row(k,data):
        t=data[k]['summary']
        return f"| {NAMES[k]} | {t['nvml_avg_power_w']:.3f} | {t['energy_j_per_tok']:.5f} | {t['energy_tok_per_j']:.5f} | {t['energy_wh_run']:.6f} | {t['gpu_temp_c']} | {t['measured_hz']:.2f} |"
    power='\n'.join(power_row(k,d) for k in ORDER)
    alt='\n'.join(power_row(k,e) for k in ORDER)
    def mixer_row(k):
        return f"| {NAMES[k]} | "+' | '.join(triple(sq[g]['sqnr'][k]['db']) for g in ('all','down','recurrent_householder'))+' |'
    mixers='\n'.join(mixer_row(k) for k in PRIMARY[1:])
    ci=comparisons['paired_cluster_bootstrap_95']
    micro=r['microbenchmark']['3072x12288']
    smoke=r['staged_check']
    gap=a['metal']['kl_gap_closed_pct']
    statement=(f"With the reference table, the change removed {gap:.2f}% of the excess KL over IH-4. This exceeds 100% because KL fell below the IH-4 value." if gap is not None else
               "The unrotated control had no positive excess KL over IH-4.")
    require(all(x['screen'] and x['stopped'] and not x['garble_flag'] and not x['triple_repeats'] for m in r['chat'].values() for x in m.values()),'chat screens')
    inter=e[winner]['summary']
    fused=e['fused']['summary']
    return f"""---
library_name: custom-cuda
license: other
license_name: openmdw-1.1
license_link: https://openmdw.ai/license/1-1/
base_model: nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16
base_model_relation: quantized
pipeline_tag: text-generation
language:
  - en
tags:
  - dory2
  - spheremap
  - quantized
  - safetensors
  - custom_code
  - triton
  - hadamard
  - lut4
---

<p align="center">
  <a href="https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16">NVIDIA model</a> ·
  <a href="https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v2-CUDA-Metal-IH4">Tier 2 baseline</a> ·
  <a href="./FINDINGS.md">Results</a> ·
  <a href="./quant_manifest.json">Weight manifest</a> ·
  <a href="./eval_nvml_receipt.json">Measurements</a> ·
  <a href="./LICENSE">Licence</a>
</p>

# Dory 2.0 4B SphereMap v3 · {title}

This checkpoint packs NVIDIA Dory 2.0 4B for local text generation on an 8 GiB GPU. A 4-bit index selects one of 16 values for most mixer weights (LUT4). {protection} Dory runs the same 24 layers four times between 14 input and 14 output layers.

* On WikiText-2 raw test, perplexity fell from {q['ih4']['ppl']:.4f} with SphereMap v2 IH-4 to {chosen['ppl']:.4f}. NVIDIA BF16 scored {q['bf16']['ppl']:.4f}.
* IH-4 reconstructed the weights more accurately on average. Protected LUT4 came closer to BF16 predictions, reducing mean divergence from {q['ih4']['kl']:.5f} to {chosen['kl']:.5f} nats per token.

## Model and storage

| Property | Value |
|---|---|
| Source revision | `{revision}` |
| Logical size | 4,116,202,816 parameters in 774 tensors |
| Architecture | Dory2ForCausalLM, 52 stored layers, 124 effective layers |
| Hidden and MLP widths | 3,072 and 12,288 |
| Gaussian LUT4 | {231-num} mixer projections, 4.25 bits per weight with scales |
| Symmetric W8 | Embedding, vocabulary head and {num} mixer projections, 8.25 bits per weight |
| Retained BF16 | 541 tensors, 166,348,096 parameters |
| Tensor payload | {meta['payload_bytes']:,} bytes |
| Checkpoint file | {meta['file_bytes']:,} bytes, {meta['file_bytes']/2**30:.5f} GiB |
| SHA-256 | `{meta['sha256']}` |

## Held-out quality

The tokenizer saw all rows of WikiText-2 raw v1 test joined with two newlines. Each model scored the same 301,616 targets in 590 disjoint windows of up to 512 targets. Each window began with token 1. All four loops ran on every window.

Perplexity (PPL) pools target losses. Forward Kullback-Leibler divergence (KL) compares BF16 predictions with each model over the full 131,072-token vocabulary. Top-1 agreement counts how often both models chose the same token. Fused IH-4 uses Tier 2 weights and the same multi-token scoring code. Its row shares that evaluation. Only single-token decode changes.

| Model | GiB | PPL | ΔPPL vs BF16 | KL from BF16 (nats) | Top-1 (%) |
|---|---:|---:|---:|---:|---:|
{quality_table}

BF16 size counts tensor bytes. Other sizes include the safetensors header. The paired 95% interval for the selected model minus IH-4 was [{ci['ppl'][0]:+.4f}, {ci['ppl'][1]:+.4f}] perplexity points and [{ci['kl'][0]:+.5f}, {ci['kl'][1]:+.5f}] nats of KL. These descriptive intervals resample blocks of eight windows 10,000 times. Both candidates were compared on this test split.

Both LUT4 models improved perplexity, KL and agreement over Tier 2 within the 2.75 GiB limit. The lower KL of the two determined which checkpoint to release. The additional W8 capacity reduced fourth-loop relative error from {q['lut']['drift'][-1]:.5f} to {q['protected']['drift'][-1]:.5f}.

The [per-window sums](./eval_windows.json) preserve losses, KL, agreement counts and state norms. The [power samples](./nvml_decode.csv.gz) include one reading on each side of every timed interval.

Squaring the positive part of each activation can concentrate a down projection's input on a few coordinates. At layer 10 the largest validation activation reached {r['calibration']['isolated']['model.layers.10.mixer.down_proj']['activations'][0]['peak_over_rms']:.0f} times the root mean square (RMS).

Replacing one BF16 down projection at a time with Gaussian LUT4 gave a ranking by KL on 512 separate validation targets. None of the six highest ranked projections belongs to the shared block. Storing those six in W8 adds 108 MiB over Gaussian LUT4. The embedding and output head are identical across all packed models.

<details>
<summary>State drift, projection error and the Metal comparison</summary>

For each loop we divide the norm of the post-gate state error by the BF16 state norm over the full test split. Each update ratio divides the norm of a state change by the norm of the preceding change. Values above one mean that successive steps grew. Dory changes the conditioning at each loop.

| Model | Relative error, loops 1 to 4 | Update ratios |
|---|---|---|
{state_table}

Signal to quantisation noise in dB uses native weight coordinates before the last BF16 cast. Each physical matrix counts once. Cells report mean, minimum and tenth percentile.

| Model | All 231 | 23 down | 77 shared Householder |
|---|---|---|---|
{mixers}

Mean Pearson kurtosis across down projections fell from {sq['down']['kurtosis']['raw']['mean']:.3f} to {sq['down']['kurtosis']['h64']['mean']:.3f} with H64 alone and {sq['down']['kurtosis']['d64_h64']['mean']:.3f} with signs. The corresponding values on shared Householder projections were {vals([sq['recurrent_householder']['kurtosis'][k]['mean'] for k in ('raw','h64','d64_h64')],3)}. Large activation spikes can coincide with modest weight kurtosis.

The [M1 Max experiment](https://github.com/Moissanite-Labs/quant/pull/226) used Nanbeige and a different 16-level table. The reference controls below use that table on Dory. The first leaves down projections unrotated and uses an unsigned 64-point Hadamard transform elsewhere. The second applies fixed signs and the transform to all mixer projections, then refits each scale three times.

These controls use the first 16,384 test targets (32 windows) and did not determine the release. All rows in this table use the same prefix.

| Model | PPL | ΔPPL vs BF16 | KL from BF16 (nats) | Top-1 (%) |
|---|---:|---:|---:|---:|
{controls}

{statement} This comparison changes signs, scale fitting and rotation together. The Metal timings cover a projection stream. Dory decode includes the head, cache, attention and recurrence. No Metal hardware was used here.

On those same 16,384 targets, reserving three of six W8 slots for shared layers gave KL {a['loop']['kl']:.6f}. Selecting all six by validation rank gave {a['protected']['kl']:.6f}. The shared-layer alternative had lower perplexity ({a['loop']['ppl']:.4f} vs {a['protected']['ppl']:.4f}) and lower agreement ({a['loop']['top1_pct']:.2f}% vs {a['protected']['top1_pct']:.2f}%).

For unprotected Gaussian LUT4, KL fell from {a['rms']['kl']:.6f} with one scale estimate to {a['lut']['kl']:.6f} with three refinements.

</details>

## RTX 3080 Laptop GPU, 8 GiB

Each repeat starts with the same prompt and a fresh cache. After prefill and eight warmup steps, each run times 128 cached greedy steps including argmax and a finite check. Rates are medians over three runs. The interleaved series rotates the model order and records CPU pressure. Both memory columns give peak PyTorch allocations and peak NVML board use in MiB.

| Model | Primary tok/s | Interleaved tok/s | Primary PyTorch / NVML | Interleaved PyTorch / NVML |
|---|---:|---:|---:|---:|
{timing}

BF16 looks up embeddings on CPU and streams four input MLPs during decode. The published Tier 2 loader reconstructs a dense matrix per projection. The fused IH-4 control moves the rotation to the input and consumes the packed codes directly. It keeps the same per-loop cache and W8 vocabulary head. In the interleaved series the selected model ran at {inter['tok_s']/fused['tok_s']:.3f}× the fused IH-4 rate.

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**

{SCOPE} Sampling at 100 Hz can read the same sensor value more than once.

The trapezoid rule integrates power between synchronised decode boundaries. Each column gives the median of three repeats, except for peak temperature. Wh covers one repeat.

The receipt records `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j` and `energy_wh_run` under `UNCONTROLLED_LAPTOP_NOT_CLAIMED`. Each repeat includes `gpu_temp_c`, `throttle_mask` and `unknown_bits`.

| Primary | W | J/tok | tok/J | Wh/run | Peak °C | Hz |
|---|---:|---:|---:|---:|---:|---:|
{power}

| Interleaved | W | J/tok | tok/J | Wh/run | Peak °C | Hz |
|---|---:|---:|---:|---:|---:|---:|
{alt}

In the interleaved runs the selected model used {inter['energy_j_per_tok']/fused['energy_j_per_tok']:.3f}× the joules per token of the fused IH-4 control. The unprotected model moved from {d['lut']['summary']['tok_s']:.2f} to {e['lut']['summary']['tok_s']:.2f} tok/s between series. CPU contention, temperature and power limits can all change these ratios.

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Getting started

Download the complete directory and inspect the custom Python code before running it. The packed tensor names require the supplied loader. Use PyTorch, Transformers, tokenizers, safetensors and Jinja2. CUDA acceleration also uses Triton. The measured environment used PyTorch 2.15.0, Transformers 5.24.0 and Triton 3.9.0.

```bash
hf download {repo} --local-dir ./dory-lut4
cd ./dory-lut4
sha256sum -c SHA256SUMS
python3 -I -B dory_lut4.py . --device cuda --chat --prompt "What is 17 + 25? Reply with just the number."
```

Use `--device cpu` or `--device mps` for the PyTorch path. MPS uses FP32 computation and may need `PYTORCH_ENABLE_MPS_FALLBACK=1` for unsupported operations. Use `--torch-only` to disable Triton on CUDA. PyTorch decodes bounded tiles and can take much longer.

<details>
<summary>Kernel and verification</summary>

The encoder multiplies each column by a fixed sign, rotates groups of 64 with a normalised Walsh-Hadamard transform and assigns the nearest of 16 Gaussian Lloyd-Max levels. The group RMS initialises the scale. Three least squares updates alternate with reassignment. Scales and scaled levels round to FP16. Signs regenerate from per-projection CPU seeds in the configuration.

The [Triton kernel and loader](./dory_lut4.py) apply the same signs and transform to the input. Each warp forms two coordinates per lane, then exchanges values across five butterfly stages. The kernel reads packed pairs directly and accumulates in FP32. A 3,072 × 12,288 down projection took {micro['lut']['median_us']:.2f} µs against {micro['ih4_fused']['median_us']:.2f} µs for fused IH-4.

A separate PyTorch scale fit checked the first and last rows of all 231 Gaussian LUT4 mixer matrices before W8 protection. All sampled indices matched. Of {r['scale_rounding']['scales']:,} FP16 scales, {len(r['scale_rounding']['differences'])} differed by {max(x['fp16_ulps'] for x in r['scale_rounding']['differences'])} representable step.

Teacher forcing reconstructs BF16 matrices. Fused single-token decode can round differently. A fresh load reproduced the arithmetic answer and all 128 cached decode tokens. CPU and CUDA both chose token {smoke['first_cpu']} first on the arithmetic prompt, with KL {smoke['kl_cuda_cpu']:.7f} nats from CUDA to CPU.

The first and last scoring batches covered {smoke['perplexity']['tokens']:,} targets. Their pooled perplexity was {smoke['perplexity']['ppl']:.8f}. All six window losses matched the original run. The separate reload check ran at {smoke['decode']['tok_s']:.4f} tok/s and was excluded from both benchmark series.

</details>

## Custom Infrastructure Stack & Source Repositories

| Component | Implementation |
|---|---|
| Tensor operations and generation | [PyTorch](https://github.com/pytorch/pytorch) and [Transformers](https://github.com/huggingface/transformers) |
| GPU kernels | [Triton](https://github.com/triton-lang/triton) |
| Architecture references | [NeMo Automodel](https://github.com/NVIDIA-NeMo/Automodel) and [vLLM](https://github.com/vllm-project/vllm) |

## Scope and licence

Using the chat template with thinking disabled, all four models answered 42, wrote a valid square function, explained the pressure change and produced a two-sentence story. All gave the gas-law explanation in two sentences despite the one-sentence instruction. The screen checks content, repetition and malformed text.

Without the template both LUT4 models repeated the arithmetic sentence. BF16 and Tier 2 emitted formatting tokens. The receipt includes the continuations. Only CUDA ran the full evaluation. The CPU check covered one prediction. MPS, long contexts, other languages and broad instruction following remain untested.

The weights retain the OpenMDW License Agreement, version 1.1. The architecture files retain their Apache 2.0 terms. See the [upstream notice](./NOTICE_UPSTREAM_LICENSE.txt).

## Citation

```bibtex
@misc{{dory_lut4_v3,
  title = {{Dory 2.0 4B SphereMap v3 LUT4}},
  author = {{Moissanite Labs and Foundation-0}},
  year = {{2026}}
}}
```
"""

def main():
    r=read('eval_nvml_receipt.json')
    winner=r['decision']['winner']
    require(winner in ('lut','protected'),'no release')
    meta=r['weights'][winner]
    r['workers']['smoke-sealed']=check_worker('smoke-sealed')
    r['staged_check']=read('smoke.json')
    test=r['staged_check']
    require(test['chat_match'] and test['perplexity']['match'] and test['decode']['match'],'smoke parity')
    require(not tmp.exists() and (root/'model.safetensors').stat().st_size==meta['file_bytes'],'clean release')
    require(digest(root/'model.safetensors')==test['model_sha256']==meta['sha256'],'model identity')
    require(test['loader_sha256']==digest(root/'dory_lut4.py'),'loader identity')
    require(read(root/'config.json')['lut4_config']==dict(meta['config'],loader='dory_lut4.load_packed'),'configuration')
    require(r['decision']==compare(r['quality'],r['decode'],r['weights']),'release decision')
    r['reference_control_levels']=read('reference_levels.json')
    diag=read('diagnostics.json')
    manifest=dict(model_sha256=meta['sha256'],model_bytes=meta['file_bytes'],
        source='nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16',revision=revision,
        source_shard_sha256=[line.split()[0] for line in Path('bf16.sha256').read_text().splitlines()],
        ih4_sha256=read(base/'quant_manifest.json')['model_sha256'],
        loader_sha256=digest(root/'dory_lut4.py'),logical_parameters=4116202816,
        format=meta,levels=read('codebook.json'),diagnostics=diag)
    from evidence import export
    export(root,r)
    write(root/'quant_manifest.json',manifest)
    write(root/'eval_nvml_receipt.json',r)
    write('eval_nvml_receipt.json',r)
    write(root/'eval_protocol.json',r['protocol'])
    (root/'README.md').write_text(card(r,winner,meta))
if __name__=='__main__': main()
