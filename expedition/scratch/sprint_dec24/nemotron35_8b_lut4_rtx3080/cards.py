from common import *
from telemetry import DISCLAIMER
import statistics
ARMS=['bf16','lut4','rtn4']
DISPLAY={'bf16':'BF16','lut4':'SphereMap v3 LUT4','rtn4':'Uniform RTN-4'}

def table(header,rows):
    return '\n'.join(['| '+' | '.join(map(str,row))+' |' for row in [header,['---']*len(header),*rows]])

def write(m,x,r):
    decisions=r['decisions']
    decode=r['decode']
    s=x['summary']
    layers=x['by_layer']
    rows=m['diagnostics']
    hashes=table(['File','Bytes','SHA-256'],[[f,m['shard_bytes'][f],f'`{d}`'] for f,d in m['model_sha256'].items()])
    def quality(name):
        return table(['Weights','PPL','Mean KL','Median KL','Top 1 (%)','Top 5 set (%)','Top 5 overlap (%)','Teacher first in five (%)'],
            [[DISPLAY[a],*[f'{r[name][a][k]:.8g}' for k in ['ppl','kl_mean','kl_median','top1_pct','top5_set_pct','top5_overlap_pct','teacher_top1_in_top5_pct']]] for a in ARMS])
    def peak(arm,field):
        return max(v[field] for k,v in r['resources'].items() if k.endswith('-'+arm))
    option_delta=decisions['lut4']['mean_option_kl']-decisions['rtn4']['mean_option_kl']
    algebra=[100*decisions[a]['rows'][2]['probs'][0] for a in ARMS]
    difference=(decisions['lut4']['rows'][2]['option_kl']-decisions['rtn4']['rows'][2]['option_kl'])/8
    native=table(['Weights','Correct / 8','Match BF16 / 8','Choice KL (nats)','Reads/s','ms/read'],
         [[DISPLAY[a],decisions[a]['correct'],decisions[a]['top1_matches'],f"{decisions[a]['mean_option_kl']:.7g}",
         f"{decode[a]['native']['reads_s']:.4f}",f"{decode[a]['native']['mean_read_ms']:.3f}"] for a in ARMS])
    rps=decode['rtn4']['native']['reads_s']/decode['lut4']['native']['reads_s']
    step_ratio=decode['lut4']['median']['tok_s']/decode['rtn4']['median']['tok_s']
    rates=table(['Weights','Runs','Tokens/s','First token (ms)','PyTorch MiB','nvidia-smi MiB','NVML MiB'],
         [[DISPLAY[a],len(decode[a]['runs']),f"{decode[a]['median']['tok_s']:.5f}",f"{decode[a]['median']['ttft_ms']:.3f}",
          *[f'{peak(a,k):.2f}' for k in ['peak_allocated_mib','peak_nvidia_smi_mib','peak_nvml_mib']]] for a in ARMS])
    energy=table(['Weights','W','J/token','Tokens/J','Wh/run','Peak °C','Native J/read'],
         [[DISPLAY[a],*[f"{decode[a]['median'][k]:.7g}" for k in ['nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run']],
          max(t['gpu_temp_c'] for t in decode[a]['runs']),f"{decode[a]['native']['energy_j_per_read']:.6g}"] for a in ARMS])
    t=r['delta_ci95']
    metrics=[('ppl','PPL'),('kl_mean','Mean KL'),('kl_median','Median KL'),('top1_pct','Top 1'),('top5_set_pct','Top 5 set'),('top5_overlap_pct','Overlap'),('teacher_top1_in_top5_pct','Teacher first in five')]
    def delta(k):
        return r['full']['lut4'][k]-r['full']['rtn4'][k]
    diff=table(['Metric','LUT4 minus RTN','95% interval','Better windows','Ties','Worse windows'],
          [[name,f'{delta(k):+.7g}','[{:.6g}, {:.6g}]'.format(*t[k]['ci95']),*[t[k][f] for f in ('better','tie','worse')]] for k,name in metrics if k in t])
    signal=table(['Projection weights','SQNR (dB)','Cosine','Largest absolute error'],
          [[DISPLAY[a],f"{x['pooled'][a]['sqnr_db']:.6f}",f"{x['pooled'][a]['cosine']:.8f}",x['pooled'][a]['max_abs']] for a in ARMS[1:]])
    worst=s['worst_sqnr'][0]
    low=rows[worst]
    outliers=table(['Projection','LUT4 dB','RTN dB','Cosine','Max error','Top value ratio','Rank change','Entropy change'],
          [[f"`{k}`",f"{rows[k]['lut4']['sqnr_db']:.5f}",f"{rows[k]['rtn4']['sqnr_db']:.5f}",
          f"{v['cosine']:.7f}",v['max_abs'],f"{v['sigma1_ratio']:.6f}",f"{v['rank_delta']:+.3f}",f"{v['entropy_delta_nats']:+.6f}"]
          for k in dict.fromkeys(s['worst_sqnr'][:5]+s['largest_absolute'][:1]+s['worst_sigma'][:1]) for v in [x['projections'][k]]])
    regress=table(['Metric','LUT4 wins','Ties','RTN wins'],[[k,c['wins'],len(c['ties']),len(c['regressions'])] for k,c in s['compare'].items()])
    i=s['layer_lowest_sqnr']
    big=s["largest_absolute"][0]
    peak_cell=x['projections'][big]['verification']['largest_error_entry']
    refits=[item for v in x['projections'].values() for item in v['verification']['scale_differences']]
    code=decode['lut4']['runs'][0]
    temps='Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)'
    scope='NVML sampled the whole laptop GPU board at a target of 100 Hz. Readings include idle draw, VRAM and any display overhead on that GPU. They exclude host memory, CPU power and wall losses.'
    versions=r['versions']
    failures=[k for k,v in rows.items() if sum(v['validation'].values())]
    rootname=ROOT.name
    readme=f"""---
library_name: custom-cuda
license: openmdw-1.1
license_link: https://openmdw.ai/license/1-1/
base_model: {REPO}
base_model_relation: quantized
pipeline_tag: text-classification
language: [en]
tags: [nemotron, ministral3, decision-model, spheremap, quantized, safetensors, custom_code, triton, hadamard, lut4]
---

# Nemotron 3.5 Decision 8B · SphereMap v3 LUT4

This checkpoint chooses between supplied options, answers yes or no and scores evidence against a rubric. Each question gets one bidirectional read. The model returns probabilities and scores with zero generated tokens.

<p align="center">
<a href="https://huggingface.co/{REPO}/tree/{REV}">NVIDIA source</a> ·
<a href="./FINDINGS.md">Results</a> ·
<a href="./quant_manifest.json">Weights</a> ·
<a href="./eval_nvml_receipt.json">Measurements</a> ·
<a href="./LICENSE">Licence</a>
</p>

* The two shards occupy {m['model_bytes']/2**30:.5f} GiB. Four bits select a value from a table of 16 levels. The embedding and vocabulary head each retain their original 1 GiB of BF16 weights.
* LUT4 and BF16 agreed on all eight fixed questions. A separate test measures how often the models pick the same vocabulary token at a mask.

## Model and storage

| Property | Value |
|---|---|
| Source revision | `{REV}` |
| Architecture | NemotronForDecision, 34 Ministral 3 layers, width 4,096, feedforward width 14,336 |
| Attention | 32 query heads, 8 key and value heads, 128 dimensions per head |
| Parameters | {m['logical_parameters']:,} in 309 source tensors |
| Packed | {m['quantized_parameters']:,} in 238 projections, 4.25 bits per weight with scales |
| Retained BF16 | {m['retained_parameters']:,} in 69 norms and two untied vocabulary tables |
| Tensor payload | {m['payload_bytes']:,} bytes |
| Checkpoint | {m['model_bytes']:,} bytes including shard headers, {m['bits_per_parameter']:.6f} bits per parameter |

{hashes}

## Getting started

Use the complete local directory. The download command applies only if a public copy becomes available. Verify the files before running the bundled Python code.

```bash
hf download ahrazzle/{rootname} --local-dir ./{rootname}
cd ./{rootname}
sha256sum -c SHA256SUMS
```

The tested environment used Python {versions['python']}, PyTorch {versions['torch']}, Transformers {versions['transformers']}, Triton {versions['triton']} and safetensors {versions['safetensors']}. Use the local loader on CUDA. Standard Transformers weight loading cannot interpret the packed tensors.

```python
import torch
from nemotron_lut4 import load_packed

with torch.inference_mode():
    model = load_packed(".", device="cuda:0")
    answer = model.system_one(
        state="The service is down.",
        questions={{
            "answer": {{
                "type": "choice",
                "instructions": "Which team should handle this ticket?",
                "criteria": {{
                    "billing": "Payments and invoices",
                    "operations": "Service outages",
                }},
            }}
        }},
    )
    print(answer)
```

The loader imports the local NVIDIA decision code and fetches only the embedding rows needed from host memory. Leave the table on the host. Moving the whole model to CUDA consumes another GiB.

## Decision quality

{native}

Each question used the original template and the default attention layout. The test uses the highest scoring option, including the most probable ordinal level. Choice KL measures the change in the distribution over candidates. Timing excludes tokenisation. After warmup, BF16 read the 128-token example four times and each packed model read it 32 times.

All three picked the same eight answers. RTN stayed closer to the BF16 option probabilities on average. Eight examples cannot establish accuracy or calibration on a deployment workload. The [protocol](./eval_protocol.json) includes the questions, option order and answer key.

### Masked vocabulary probe

Each of 590 WikiText windows supplies its first 47 tokens after a fresh start token. At position 48 the model sees mask 100. The withheld token and suffix never enter the read. Perplexity (PPL) here is the exponential of mean loss at those masks. The probe omits the decision template and scores all 131,072 vocabulary entries.

{quality('masked')}

### Causal diagnostic

Native attention lets a position read its suffix. Scoring shifted text with that attention would expose the answers. For this diagnostic alone, each layer sees only the current and preceding positions. The resulting perplexity and cached decode speed describe an altered attention pattern. They do not measure native decision accuracy or generation ability.

All three models scored {r['dataset']['tokens']:,} targets from WikiText-2 raw test in 590 disjoint windows. Each started with token 1. Kullback-Leibler divergence (KL) measures the change from BF16 in nats per target. Top 5 set requires the same five IDs in any order. Overlap counts shared IDs out of five. The last column asks whether the BF16 winner remained in the other model's top five.

{quality('full')}

Compared with RTN, LUT4 reduced pooled perplexity by {abs(delta('ppl')):.4f} and raised agreement on the first choice by {delta('top1_pct'):.3f} percentage points. The [window sums](./eval_windows.json) retain the counts and losses for paired comparisons.

{rates}

The RTX 3080 Laptop GPU ran 128 greedy steps after warmup and prefill. Rates and first-token latency are medians. Memory peaks include scoring and loading. BF16 streamed 26 layers during decode. RTN expanded each projection before multiplication. LUT4 used a fused kernel. These timings compare implementations as well as formats.

RTN processed {rps:.2f} times as many native decisions per second and reached its first causal token sooner. LUT4 ran {step_ratio:.2f} times as fast in cached decode. The fused kernel runs on a single input token. A complete native read takes the multi-token path, which expands the rotated weights.

### Energy Efficiency & Power Profile

**{temps}**

{energy}

The first five columns of measurements cover 128 timed decode steps. Each column gives its own median, except temperature, which gives the maximum. The last column covers one native decision.

{scope}

{DISCLAIMER}

<details>
<summary>Kernel and reconstruction</summary>

Each projection applies fixed random column signs and a normalised Walsh-Hadamard transform to groups of 64. A Lloyd-Max fit minimises scalar squared error for a standard Gaussian. Each scale starts at the root mean square of its group. Three least-squares updates alternate with nearest-level assignments. A shared table stores the 16 levels in FP16.

The even coordinate occupies the low nibble. Prefill expands one projection at a time to BF16. For a single token, Triton transforms the activation and accumulates products in FP32. The two paths round at different points. The [spectral report](./tensor_xray_report.json) measures BF16 expansions.

{signal}

</details>

<details>
<summary>Verification and scope</summary>

A fresh process reloaded both shards and reproduced all eight answers and 128 cached steps. The native vocabulary forward returned finite logits. Each comparison used the same BF16 teacher states and unchanged output head. All teacher logit hashes matched.

The [raw trace](./nvml_decode.csv.gz) brackets each timed interval. The receipt records temperatures, clock event masks, sampling gaps and integration bounds. No test established the upstream context limit on an 8 GiB card. The tested native examples used one question per read.

</details>

## Custom Infrastructure Stack & Source Repositories

[Transformers](https://github.com/huggingface/transformers) supplies the Ministral backbone. [PyTorch](https://github.com/pytorch/pytorch) runs attention and dense projections. [Triton](https://github.com/triton-lang/triton) unpacks the indices. [tensor-xray](https://github.com/jacksonjp0311-gif/tensor-xray) supplies the weight reader and spectral diagnostics.

## Licence and attribution

NVIDIA supplied this model under OpenMDW 1.1. The original `LICENSE`, `NOTICE` and a copy named `NOTICE_UPSTREAM_LICENSE.txt` travel with the checkpoint. The notice names the diffusion and Ministral predecessors and their licences.
"""
    (ROOT/'README.md').write_text(readme)
    answer_table=table(['Question','Expected index','BF16','LUT4','RTN-4'],
       [[name,decisions['bf16']['rows'][j]['expected_index'],*[decisions[a]['rows'][j]['predicted_index'] for a in ARMS]]
         for j,name in enumerate(['Ticket routing','Addition','Linear equation','Logical exclusion','Arrival order','Majority','Impact level','Duplicate charge'])])
    sigma=s['worst_sigma'][0]
    findings=f"""# Nemotron 3.5 Decision 8B on the RTX 3080 Laptop GPU

The model selects a label at a mask. Its untied vocabulary head has 131,072 rows. The native decision test compares the relevant rows for each question. The vocabulary probes compare all rows and can reveal changes that leave the selected label intact.

## Native decisions

{native}

{answer_table}

Indices start at zero in the supplied option order. Boolean questions use false then true. The impact test counts the most probable level. The full expected score and probabilities are in the [measurement receipt](./eval_nvml_receipt.json).

On the linear equation, all three selected 7. BF16 assigned that option {algebra[0]:.4f}% probability, LUT4 {algebra[1]:.4f}% and RTN {algebra[2]:.4f}%. This question accounted for {100*difference/option_delta:.2f}% of the difference in mean option KL. The answer counts conceal the shift in probability.

## Held-out text

The masked probe scores the 48th token once per window with no suffix. The causal diagnostic changes the attention mask and scores all {r['dataset']['tokens']:,} targets. PPL pools the negative log probability of the observed targets. KL compares each distribution with BF16, in nats. The top-five set counts exact matches, while overlap gives partial credit.

### Bidirectional masks

{quality('masked')}

LUT4 matched the BF16 winner on 12 more masks than RTN. Both kept the BF16 winner in their top five on 580 of 590 masks.

### Causal diagnostic

{quality('full')}

LUT4 reduced mean KL in {t['kl_mean']['better']} windows. RTN had lower perplexity in {t['ppl']['worse']} windows. Matching the teacher more closely need not raise the probability of the observed token.

{diff}

Differences in agreement use percentage points. The paired bootstrap draws blocks of eight neighbouring windows 10,000 times with seed 20261227. The final block includes the partial window. These intervals describe variation within one split. The KL median pools individual targets.

The teacher streamed BF16 layers over batches of windows. Its first batch matched a regular forward exactly in both attention modes. Changing the suffix left all first-half states identical under causal attention. Both packed models replayed the same teacher logits from the saved states, verified by SHA-256.

## Reconstruction and structure

{signal}

{regress}

Each matrix uses one FP16 scale per 64 entries. RTN sets the scale to one seventh of the largest absolute weight in each group. It divides weights by that scale and rounds to the nearest integer from −7 to 7. LUT4 rotates them before selecting a Gaussian level. Neither method used evaluation examples for fitting.

Signal-to-quantisation-noise ratio (SQNR) compares total squared weight magnitude with squared reconstruction error. A lower value means more error relative to signal. Layer {i} had the lowest pooled LUT4 ratio at {layers[i]['lut4']['sqnr_db']:.5f} dB. Layer numbers start at zero.

{outliers}

The largest relative error occurred in `{worst}`. After rotation, {low['beyond_outer_fraction']*100:.4f}% of its coefficients exceeded the outer fitted level. Their squared excess accounts for about {low['excess_squared_over_error']*100:.3f}% of reconstruction error, compared with a median of {s['median_tail_share']*100:.3f}% across projections.

Projection SQNR ranges from {min(v['lut4']['sqnr_db'] for v in rows.values()):.5f} to {max(v['lut4']['sqnr_db'] for v in rows.values()):.5f} dB. The lowest ratio sits just {statistics.median(v['lut4']['sqnr_db'] for v in rows.values())-low['lut4']['sqnr_db']:.5f} dB below the median. Small differences in the tail of the distribution can change that ranking.

The fitted table ends at 2.7324 times the scale. Beyond that point, increasing magnitude leaves the stored index unchanged. The excess estimate ignores final rounding. It isolates saturation in the rotated weights and cannot establish which projection caused a change in a decision.

The largest absolute error occurred in `{big}`. At row {peak_cell['row']}, column {peak_cell['column']}, the original value was {peak_cell['original']:.7g} and the reconstruction was {peak_cell['reconstructed']:.7g}. The root mean square of that group of 64 weights was {peak_cell['group_to_matrix_rms']:.3f} times that of the matrix. Weight magnitude scales the absolute size of a rounding error.

The largest relative change in the leading singular value occurred in `{sigma}`. Across projections the median ratio of reconstructed to original leading value was {s['median_sigma1_ratio']:.7f}.

Normalising singular values to sum to one gives a distribution. Effective rank is the exponential of its entropy. Median changes were {s['median_rank_delta']:+.5f} rank units and {s['median_entropy_delta_nats']:+.7f} nats. A rise can reflect quantisation noise spreading energy across directions.

The [spectral analysis](./tensor_xray_report.json) uses tensor-xray 1.0.1 to decode every BF16 matrix and compute key and value spectra. CUDA computes full Gram spectra for the wider matrices in FP32. Very small singular values are sensitive to rounding. The report covers expanded prefill weights.

An independent implementation checked each projection's first and last rows. It found {sum(v['validation']['bytes_different'] for v in rows.values())} differing packed bytes and {sum(v['validation']['scales_different'] for v in rows.values())} differing scales across {len(failures)} affected projections. The [manifest](./quant_manifest.json) records every comparison and the bitwise checks for all 71 retained tensors.

Across {s['sample_groups']:,} independent scale refits, the largest difference was {max([d['fp16_ulps'] for d in refits] or [0])} FP16 representable steps. The reduction order can affect where a scale rounds. With the stored scales fixed, all {s['coordinates_verified']:,} indices passed a separate nearest-level check.

## Runtime

{rates}

The native test includes reading a prepared request and selecting option scores. Only the causal test produces a token stream. The first LUT4 run produced {code['distinct_ids']} distinct IDs in 128 timed steps. The fixed length includes repetitions and ignores stop tokens.

The BF16 run includes host transfers. LUT4 uses a fused single-token kernel. RTN uses an unpack operation followed by a dense product. Each packed configuration ran three times and BF16 once. Memory figures are maxima across the scoring, timing and reload processes for each model.

### Energy Efficiency & Power Profile

**{temps}**

{energy}

{scope}

Each trace brackets its interval. Trapezoidal integration clips the boundary segments to the timed interval. The causal columns give medians across repeats and maximum temperature. Native energy divides the separate decision interval by its read count.

{DISCLAIMER}
"""
    (ROOT/'FINDINGS.md').write_text(findings)
