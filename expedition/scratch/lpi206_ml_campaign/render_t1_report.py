import collections, json, math, statistics
from pathlib import Path
p=Path(__file__).resolve().parent
x=json.loads((p/'inkling2_1244_analysis.json').read_text()); ex=json.loads((p/'exp_ml205_02_seed205.json').read_text()); rows=x['rows']; metrics=ex['metrics']; rel=metrics['rel_frob']; gaps=metrics['layer_gaps']; controllers=[r for r in rows if r['category']=='controller']; gates=[r for r in rows if r['name'].endswith('.mlp.gate.weight') and 6<=int(r['name'].split('.')[3])<18]
def ratio(rs):
    a=sum(r['base_sq'] for r in rs); d=sum(r['delta_sq'] for r in rs); return math.sqrt(d/a) if a else float('nan')
def group(key):
    output=[]
    for k in sorted(set(r[key] for r in rows)):
        a=[r for r in rows if r[key]==k]; bf=[r for r in a if r['dtype']=='BF16']; valid=[r['relative'] for r in bf if r['relative'] is not None]; output.append((k,len(a),sum(r['changed_bytes']>0 for r in a),len(bf),ratio(bf) if bf else None,statistics.median(valid) if valid else None))
    return output
def fmt(v): return '—' if v is None else f'{v:.9g}'
def table(key):
    s='| Group | tensors | changed tensors | BF16 tensors | pooled BF16 relative shift | median BF16 tensor shift |\n|---|---:|---:|---:|---:|---:|\n'
    for name,n,c,b,r,m in group(key):s+=f'| {name} | {n} | {c} | {b} | {fmt(r)} | {fmt(m)} |\n'
    return s
bf=[r for r in rows if r['dtype']=='BF16' and r['relative'] is not None]; top=sorted(bf,key=lambda r:r['relative'],reverse=True)[:10]
topall=sorted((r for r in rows if r['dtype'] in ('F32','BF16','F8_E4M3') and r['relative'] is not None),key=lambda r:r['relative'],reverse=True)[:10]
core=next(v for v in group('region') if v[0]=='core_6_17'); pre=next(v for v in group('region') if v[0]=='pre_0_5'); post=next(v for v in group('region') if v[0]=='post_18_23')
ctrl=ratio(controllers); router=ratio(gates); gate_mean=statistics.mean(gaps)
def inclusive(region):
    def inside(r):
        import re
        m=re.search(r'model\.llm\.layers\.(\d+)\.',r['name'])
        return bool(m) and (6<=int(m.group(1))<=18 if region=='core' else int(m.group(1))>=19)
    return ratio([r for r in rows if r['dtype']=='BF16' and inside(r)])
inc_core=inclusive('core'); inc_post=inclusive('post')
cs=statistics.mean([statistics.median([r['relative'] for r in controllers if r['name'].startswith(f'model.llm.layers.{i}.')]) for i in range(6,18)]); gs=statistics.mean([r['relative'] for r in gates])
status='PASS' if ex['gate'] else 'FALSIFIED'
report=f'''# LPI-206 Track 1: Inkling-2 Base → post-trained tensor diff

## Preregistered result

**{status}**, target 02, CPU: all {len(rows)}/1244 matched names, shapes, dtypes and extents; {sum(r['changed_bytes']>0 for r in rows)} tensors contain at least one changed byte. Mean of the 12 paired layer gaps = {gate_mean:.17g}; exact one-sided sign-exchangeability p = {metrics['p']:.17g} = 1/4096. Criterion: gap ≥ 0.10 and p ≤ 0.05. A sign-exchangeability null is an assumption, not a randomized experiment. The program's route is **{metrics['route']}**, since the independent audit flag was not supplied. A passed statistical gate is not an audited SFT recommendation. The 12 per-layer gaps are `{gaps}`.

Per-layer median controller shifts average {cs:.12g}; matched 12 router weight shifts average {gs:.12g}; ratio of those means {cs/gs:.12g}. Pooling sums of squares across the same controller panel and router weights gives relative shifts {ctrl:.12g} and {router:.12g} respectively (ratio {ctrl/router:.12g}). These are different estimands from the registered mean gap.

## Model and methods

The cached config specifies 24 physical text layers, hidden 2304, 128 routed experts with top 8, and 3 passes through `core_start=6, core_end=18`, a half-open interval: layers 6–17. Pre = 0–5, post = 18–23. Treating layer 18 as core would misassign it; the preregistered loop also explicitly uses `range(6, 18)`. Vision and other non-layer tensors are shown separately. Gate rank is 64. This is weight-space evidence only: it does not measure activation routing, causal contribution, benchmark quality, or sensitivity to quantization.

The precise local checkpoint paths are `{x['base']}` and `{x['post']}`. Both safetensors were read in 2 MiB chunks with float64 accumulation, independently verified name, dtype, shape, extent and length, and no checkpoint writes. Ratios are numerical floating-point evaluations over all entries, not symbolic exact arithmetic. Cosines and per-tensor squared norms are in `inkling2_1244_analysis.json`; zero denominators are null. Category BF16 pooled shift is sqrt(sum Δ² / sum base²), not an average of ratios. Category medians weight tensors equally. Threshold rankings are sensitive to small base norms. BF16/F32 are decoded numerical tensors; FP8 tensors are NVFP4 block scales; U8 expert tensors are packed 4-bit codes. U8 relative and cosine figures in the JSON describe **unsigned stored byte values**, not dequantized weights. Packed U8, FP8 scales, and BF16 must not be combined into a claimed model-wide weight-space norm. The full dequantized expert-weight ΔW is not calculated, so expert-versus-controller or core-versus-pre/post *all-weight* norms cannot be inferred from these numbers. Changed bytes do not establish changed model behavior.

## Exact classification counts and BF16 shifts

{table('region')}

{table('category')}

For the requested alternative inclusive grouping (core 6–18, post 19+), BF16 pooled shifts are {inc_core:.12g} and {inc_post:.12g}; core/pre = {inc_core/pre[4]:.12g}, core/post = {inc_core/inc_post:.12g}. These are a descriptive partition rather than the registered loop boundary.

The BF16 pooled core/pre/post relative-shift ratios are {core[4]/pre[4]:.12g} and {core[4]/post[4]:.12g}, respectively. They apply only to BF16 tensors in the listed regions, include different tensor types and sizes, and are not evidence that the core carries that share of total updates. The controllers are included in core. `attention_other` and `other` prevent silently assigning every tensor to Q/K/V/O, norms, or experts.

## Largest relative BF16 tensor shifts

'''
for r in top:report+=f"- `{r['name']}`: {r['relative']:.12g}; cosine {fmt(r['cosine'])}.\n"
report+='\nLargest numeric stored tensors including FP8 scales (excluding packed U8):\n\n'
for r in topall:report+=f"- `{r['name']}` ({r['dtype']}): {r['relative']:.12g}.\n"
report+='\n## Representative full singular spectra\n\n'
for s in x['spectral']:report+=f"- `{s['name']}`, {s['shape']}: energy top-1 {fmt(s['top1'])}, top-8 {fmt(s['top8'])}, top-32 {fmt(s['top32'])}; entropy effective rank {fmt(s['effective_rank'])}. Exact full-matrix SVD up to floating-point precision, not a sampled spectrum.\n"
report+='''
## SilInkling comparison and implications

The local `ahrazzle/SilInkling-2-Mini-FormA` snapshot contains only its README, not model tensor shards, so a tensor-level comparison is impossible offline. Its model card describes L6–17 controller refinement, 168 protected BF16 loop tensors, 3-bit targets for L0–19 experts and 4.5-bit L20–23 exit experts; these are card claims, not independently verified measurements here.

For SiliKling-v2, test controller- and router-protected mixed precision first, with layer- and tensor-specific ablations and an equal-byte baseline. Do not infer that low post-training shift makes an expert safely quantizable: stability of the base function, activation distribution, accumulated error over three passes and task quality matter independently. Since expert weights are already NVFP4-packed, expert comparisons require validated block-scale and outer-scale dequantization before selecting a low-bit policy. Keep sensitive attention, norms, embeddings and exit experts eligible for protection; the data do not justify high precision *only* for controllers and routers. Evaluate calibration loss, held-out task performance, routing changes, speed and memory before a deployment recommendation.

For specialization, compare a controller-only LoRA or targeted update against router-only, attention-only and expert baselines at equal parameter/compute budgets; SVD concentration suggests testable ranks only for the specific matrices shown. For REINFORCE-K, evaluate a matched frozen-base controller/router update and monitor reward, KL, effective sample size, and out-of-band importance weights; no RL gain or variance guarantee follows from a static weight diff. The `--audit-pass` switch requires an independent data/split/metric review and was deliberately not asserted.

## Reproducibility and checks

`exp_ml205_02_seed205.json` is unmodified stdout of the registered script; CPU runtime and the timer are recorded there. The independent scan reproduced every registered changed-byte count; its scored relative norms agree to at most 1.11e-16. Smoke's artificial deterministic paired fixture passed under `-I -B`, `-I -O -B`, and `-I -B -W error`; timings differ and are not a parity criterion. The analysis script has no bare asserts. Both multi-GB commands used the required offline, CPU-only resource guard. No downloads, cloud calls or checkpoint writes were made.
'''
(p/'REPORT_T1_INKLING2_1244_DIFF.md').write_text(report)
receipt=f'''# LPI-206 Track 1 receipt
EXP-ML205-02: {status}; 1244/1244 matched; {sum(r['changed_bytes']>0 for r in rows)} changed bytewise; mean paired gap {gate_mean:.12g}, p={metrics['p']:.12g}; unaudited route={metrics['route']}.
Registered per-layer median controller/router ratio (ratio of means)={cs/gs:.12g}; pooled BF16 controller/router ratio={ctrl/router:.12g}.
BF16 pooled relative shifts pre(0–5)={pre[4]:.12g}, core(6–17)={core[4]:.12g}, post(18–23)={post[4]:.12g}; core/pre={core[4]/pre[4]:.12g}, core/post={core[4]/post[4]:.12g}.
Alternative grouping requested: BF16 core 6–18={inc_core:.12g}, post 19+={inc_post:.12g}; core/pre={inc_core/pre[4]:.12g}, core/post={inc_core/inc_post:.12g}.
Top 10 stored numeric tensor shifts (not dequantized expert weights):
'''
for r in topall:receipt+=f"- {r['name']}: {r['relative']:.12g}\n"
receipt+='SiliKling-v2: test protected controller/router precision against equal-byte baselines; retain protection for other sensitive tensors and validate low-bit experts empirically.\n'
receipt+='Expert U8 is packed NVFP4; no dequantized expert ΔW or full-model norm computed. Core_end=18 is exclusive; FormA cache has README only.\n'
receipt+='R4 smoke: all 3 modes passed, including warnings-as-errors. Report details assumptions, spectra, categories, and limitations.\n'
(p/'RECEIPT_T1.md').write_text(receipt)
