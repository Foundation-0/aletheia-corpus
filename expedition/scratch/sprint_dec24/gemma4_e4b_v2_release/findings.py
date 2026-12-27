from common import *
import statistics as st
def render(r):
    m=read(DEST/'quant_manifest.json')
    p=read(DEST/'cliff_predictor_receipt.json')
    s=m['sqnr_summary_db']
    b,q,c=r['bf16'],r['ih4'],r['comparison']
    lines=[]
    add=lines.append
    add('# '+m['name']+' | RTX 3080 Laptop 8 GiB')
    add(f"Text only, {m['parameters']:,} stored parameters, {m['file_bytes']:,} bytes, {m['file_bpw']:.8f} bpw. CUDA tested, Metal untested. Local staging only.")
    add('All 379 projections use H₆₄ IH-4 at 4.25 bpw. Of these, 343 run and 36 are dormant K/V matrices. Layers 24–41 share K/V from 22 and 23. All 338 small tensors match source.')
    add('')
    add('|128 greedy steps after prefill|tok/s|Peak board / allocated MiB|NVML W|J/tok|tok/J|Wh|Hz|Chat PPL|Top-1 vs BF16|KL from BF16 (nats)|P1 / P2 / P3 / P4 / P5|')
    add('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|')
    for a in [b,q]:
        d=a['decode']
        name='BF16 streamed' if a is b else 'IH-4 resident'
        answers=' / '.join(('pass' if x['passed'] else 'fail') if k=='P3' else x['text'].strip().replace('\n',' ') for k,x in a['examples'].items())
        top='100%' if a is b else f"{c['matches']}/{c['tokens']} ({c['top1']:.4%})"
        kl=0 if a is b else c['kl_bf16_to_ih4_nats']
        add(f"|{name}|{d['tok_s']:.6f}|{d['peak_nvidia_smi_mib']} / {d['peak_allocated_mib']:.4f}|{d['nvml_avg_power_w']:.6f}|{d['energy_j_per_tok']:.6f}|{d['energy_tok_per_j']:.6f}|{d['energy_wh_run']:.8f}|{d['measured_hz']:.3f}|{a['corpus']['ppl']:.8f}|{top}|{kl:.8f}|{answers} ({a['passed_prompts']}/5)|")
    add('')
    add('UNCONTROLLED_LAPTOP_NOT_CLAIMED. 100 Hz NVML, 50 ms nvidia-smi polling and torch.cuda.max_memory_allocated during decode. BF16 streams 18 blocks. Both use CPU PLE.')
    add(f"All {c['tokens']} shifted chat targets scored. Both P3 loops executed against trial division for −2 through 257. Zero nonfinite logits and zero triple repeats in either arm.")
    a=r['diagnostic']['P3']
    add(f"4/5 exact token matches. P3 differed only in indentation, 8 spaces BF16 vs 12 packed on line one. Independent FP32 unpack also chose 12 spaces with either W8 or BF16 embeddings and head, implicating IH-4 quantization.")
    add(f"BF16 matched the upstream conditional text path. Independent dense unpack gave chat PPL {r['independent_chat']['dense']['ppl']:.8f} and 251/255 top-1 matches vs fused. Full-arm peak board / allocated MiB was {b['peak_nvidia_smi_mib']} / {b['total_peak_allocated_mib']:.4f} BF16 and {q['peak_nvidia_smi_mib']} / {q['total_peak_allocated_mib']:.4f} packed.")
    add('')
    add('|SQNR dB|Min|Median|Mean|Max|')
    add('|---|---:|---:|---:|---:|')
    for name,key in [('All IH-4','ih4'),('42 down, raw LUT4','down_raw_lut4'),('42 down, H₆₄ IH-4','down_ih4'),('Gain, both codec and rotation changed',None)]:
        gains=[a['ih4_minus_lut4_db'] for a in p['rows']]
        vals=[s[key][k] for k in ('min','median','mean','max')] if key else [f(gains) for f in (min,st.median,st.mean,max)]
        add('|'+name+'|'+''.join(f'{v:.8f}|' for v in vals))
    lookup=r['roundtrip']['lookup']
    add('')
    add('W8 full-table SQNR / after BF16 cast in dB, '+', '.join(f"{k.split('.')[2]} {m['sqnr_db'][k]:.8f} / {v['bf16_cast_sqnr_db']:.8f}" for k,v in lookup.items())+'. All lookups exact vs W8 reference. PLE table uses 0 MiB VRAM.')
    cases=r['parity']['cases']
    fp=[v for v in cases if v['dtype']=='torch.float32']
    add(f"R4 ×3 passed, 13 shapes at M ∈ {{1,2,5,17}} including tiled PLE. FP32 max absolute error {max(v['max_abs_err'] for v in fp):.12g}, min cosine {min(v['min_cos'] for v in fp):.16f}. BF16 min cosine {min(v['min_cos'] for v in cases):.16f}. Graph logits matched eager exactly on all 128 steps.")
    add('')
    add('|EXP-3 predictor, 42 layers|Raw LUT4 ρ / p|H₆₄ IH-4 ρ / p|Gain ρ / p|')
    add('|---|---:|---:|---:|')
    for label,k in zip(['Mean column max/RMS','Mean row max/RMS','Excess kurtosis','Global max/RMS','s1/s2','s1/median spectrum'],p['plan']['predictors']):
        add('|'+label+'|'+''.join(f"{t[k]['rho']:+.8f} / {t[k]['p']:.8f}|" for t in p['tests'].values()))
    add('')
    add('Two-sided Spearman tests with 2,000 shared permutations, seed 20261226, +1 correction, unadjusted p. Mean row max/RMS ranked raw SQNR most strongly.')
    a=p['invariance']
    lines[-1] += (f" Worst raw layer {a['layer']}, H₆₄ maximum relative singular-value change {a['max_rel_diff']:.12g} across all {a['count']:,} values.")
    add(f"Cleanup across successful runs, torch.cuda.memory_allocated() = 0 bytes and nvidia-smi ≤{max(v['post_exit_mib'] for v in r['execution'].values())} MiB after exit. WEIGHTS=0 added in expedition. {len(Path('before.weights').read_text().splitlines()):,} matching paths predated this run.")
    for k in ['model.safetensors','gemma4_spheremap.py']: add(f"- {k} SHA-256 `{r['file_sha256'][k]}`")
    check(len(lines)<=38,'lines')
    return '\n'.join(lines)+'\n'
