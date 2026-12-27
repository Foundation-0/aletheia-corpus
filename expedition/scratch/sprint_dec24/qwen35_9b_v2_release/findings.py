import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def render(r):
    q=r['ih4']
    b=r['bf16']
    c=r['comparison']
    a=r['ancestry']
    d=r['diagnostic']
    manifest=read(DEST/'quant_manifest.json')
    stats=manifest['sqnr_summary_db']
    e=read('exp2_qwen35_cliff_predictor.json')
    tests=e['tests']
    p=r['parity']['cases']
    fp=[row for row in p if row['dtype']=='torch.float32']
    bf=[row for row in p if row['dtype']=='torch.bfloat16']
    lines=[]
    add=lines.append
    add('# Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4 | RTX 3080 Laptop 8 GiB')
    add('**HOLD for blinded audit.** IH-4 matched 4/5 greedy answers token for token. On P2, 3x + 7 = 28, BF16 gave 7 and IH-4 gave 9.')
    add(f"P2 first token with independent FP32 unpack was {d['sequential_trellis_fp32_linear']['first_token']}. Token-by-token prefill gave {d['one_at_a_time']}. The fused 7 minus 9 logit margin was {d['fused']['margin_7_minus_9']:.5g} vs {d['bf16']['margin_7_minus_9']:.5g} upstream.")
    add('Text only, 8,953,803,264 parameters. IH-4 covers 200 projections, W8 covers embedding and head, 225 tensors retain source precision. Metal execution untested.')
    add('|128 greedy steps after prefill|tok/s|W|J/tok|Hz|Peak board / allocated MiB|Chat PPL|Top-1|KL from BF16 (nats)|P1–P5|')
    add('|---|---:|---:|---:|---:|---:|---:|---:|---:|---|')
    for key,arm in [('BF16 streamed',b),('IH-4 resident',q)]:
        y=arm['decode']
        top='100%' if arm==b else f"{c['matches']}/261 ({c['top1']:.4%})"
        kl=0 if arm==b else c['kl_bf16_to_ih4_nats']
        passes=' '.join('✓' if v['passed'] else '✗' for v in arm['examples'].values())
        add(f"|{key}|{y['tok_s']:.6f}|{y['nvml_avg_power_w']:.6f}|{y['energy_j_per_tok']:.6f}|{y['measured_hz']:.3f}|{y['peak_nvml_mib']:.4f} / {y['peak_allocated_mib']:.4f}|{arm['corpus']['ppl']:.8f}|{top}|{kl:.8f}|{passes} ({arm['passed_prompts']}/5)|")
    add('')
    add('UNCONTROLLED_LAPTOP_NOT_CLAIMED. NVML sampled at 100 Hz. BF16 streams 23 blocks. Both arms scored the same 261 shifted chat targets, including template tokens.')
    add(f"NaN/Inf logits 0/0. Sequences with triple repeats BF16 {b['sequences_with_triple_repeats']}, IH-4 {q['sequences_with_triple_repeats']}. P3 executed each generated marking loop inside the supplied sieve against trial division for −2 through 257.")
    add('|Checkpoint|Bytes|File bpw|Projection bpw|Mean projection SQNR dB|Mean down dB|')
    add('|---|---:|---:|---:|---:|---:|')
    add(f"|IH-4|{manifest['file_bytes']:,}|{manifest['file_bpw']:.8f}|4.25|{stats['ih4']['mean']:.8f}|{stats['down_ih4']['mean']:.8f}|")
    add(f"|LPI-61 E8Y|{a['local_shard_bytes']:,}|{a['local_shard_bytes']*8/manifest['parameters']:.8f}|4.502503|{a['mean_db']:.8f}|{a['down_mean_db']:.8f}|")
    add('')
    add(f"Δ {a['delta_file_bytes']:+,} bytes, {a['delta_linear_bpw']:+.6f} projection bpw, {a['delta_mean_db']:+.8f} dB. E8Y SQNR uses local SiliQwen with matching manifest figures. Byte identity to the card-only snapshot is unverified.")
    add('E8Y requires a separate loader. Published H200 peak 8.112 GiB, 11.19 tok/s, WT2/C4 PPL 8.6010/13.4363. These use different hardware and corpora.')
    def describe(k): return ' / '.join(f"{stats[k][v]:.6f}" for v in ('min','median','mean','max'))
    add(f"SQNR min / median / mean / max dB across 202 quantised matrices {describe('all_quantized')}.")
    add(f"Down projections, raw LUT4 {describe('down_raw_lut4')}, H64 IH-4 {describe('down_ih4')}. Both codec and rotation changed.")
    add(f"Kernel tests across six packed shapes and M ∈ {{1,2,5,17}}. FP32 max absolute error {max(x['max_abs_err'] for x in fp):.12g}, min cosine {min(x['min_cos'] for x in fp):.15f}. BF16 min cosine {min(x['min_cos'] for x in bf):.15f}. M=1 projection graph replay passed.")
    add('|EXP-2 raw predictor, 32 layers|LUT4 ρ / p|IH-4 ρ / p|Gain ρ / p|')
    add('|---|---:|---:|---:|')
    for k,label in zip(e['plan']['predictors'],['Mean column max/RMS','Mean row max/RMS','Excess kurtosis','Max/RMS','s1/s2','s1/median spectrum']):
        pairs=[f"{v[k]['rho']:+.8f} / {v[k]['p']:.8f}" for v in tests.values()]
        add('|'+label+'|'+'|'.join(pairs)+'|')
    add('')
    add('Mean column max/RMS ranked raw SQNR most strongly. Two-sided unadjusted permutation p with 2,000 shared shuffles, seed 20261226, plus-one correction.')
    add(f"Build board peak {r['execution']['build-base']['peak_nvml_mib']:.4f} MiB. Three-mode parity passed. Cleanup 0 allocated bytes, maximum post-exit {max(x['post_exit_mib'] for x in r['execution'].values())} MiB. WEIGHTS=0 added here. Repository had 988 prior matches and gained {read('weight-audit.json')['unrelated_fixture_or_cache_bins']} unrelated cache or fixture binaries.")
    for k in ('model.safetensors','qwen35_spheremap.py'): add(f"- {k} SHA-256 `{r['file_sha256'][k]}`")
    add('Full precision, prompts, token IDs and traces are in eval_r1_fused_receipt.json. Predictor data are in exp2_qwen35_cliff_predictor.json. No upload.')
    check(len(lines)<=35,'length')
    return '\n'.join(lines)+'\n'
if __name__=='__main__':
    print(render(read('sealed-base.json')),end='')
