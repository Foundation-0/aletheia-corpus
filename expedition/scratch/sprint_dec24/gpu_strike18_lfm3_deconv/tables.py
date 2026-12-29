from pathlib import Path
import json
res=Path(__file__).resolve().parent/"deliverable/results"
a=json.loads((res/"audit.json").read_text())
labels = dict(wiki="Wiki 2K",long="Wiki 16K",math="GSM8K",arc="ARC-C")
print("| Split | Arm | KL | NLL | PPL | Top-1 % | KL wins | Exact / 8 |")
print("|---|---|---:|---:|---:|---:|---:|---:|")
for k,label in labels.items():
    for arm,rows in a['arms'].items():
        d=rows[k]
        wins = str(d['wins'])+('/32' if k=='long' else '/8') if arm!='A' else 'ref'
        print(f"| {label} | {arm} | {d['kl']:.10f} | {d['nll']:.10f} | {d['ppl']:.9f} | {d['top1_pct']:.8f} | {wins} | {d.get('exact16','NA')} |")
print("""
## Scale and readout effects
B denotes S+R. Scale = S − A, norm = R − A, interaction = (B − S) − (R − A), null = N_scale − A. Scale + norm + interaction = B − A before rounding. R and B fit separate readouts, so the interaction includes refitting.

| Split | Contrast | ΔKL | ΔNLL | ΔPPL | ΔTop-1 pp | ΔExact |
|---|---|---:|---:|---:|---:|---:|""")
for k,label in labels.items():
    d=a["effects"][k]
    for e,name in dict(scale="Scale",readout="Norm",interaction="Interaction",null="Null").items():
        print(f"| {label} | {name} | {d['kl'][e]:+.10f} | {d['nll'][e]:+.10f} | {d['ppl'][e]:+.9f} | {d['top1_pct'][e]:+.8f} | {d.get('exact16',{}).get(e,'NA')} |")
print("""
| Model and fit, KL reduction vs own A | Wiki 2K | Wiki 16K | GSM8K | ARC-C | Short wins | Null wins |
|---|---:|---:|---:|---:|---:|---:|
| [Dory 2.0 4B](../gpu_strike16_balanced_release/ASTRA_GPU_STRIKE16_REPORT.md) recurrent attention, M+NormFold | 31.099659% | NA | 28.340610% | 19.826418% | 24/24 | 0/24 |
| [Gemma 4 E4B IT](../gpu_strike17_gemma4_deconv/ASTRA_GPU_STRIKE17_GEMMA4_REPORT.md) shared KV attention, B3 | 21.518650% | 20.608715% | 18.256462% | 15.282744% | 23/24 | 0/24 |""")
for arm in ('S+R','S'):
    print("| LFM3-1.7B gated convolution and GQA,",arm,"|"," | ".join(f"{a['arms'][arm][k]['reduction_pct']:.6f}%" for k in labels),"| 23/24 | 0/24 |")
print(f"""
## Cold decode on the RTX 3080 Laptop GPU
Three alternating pairs used 128 cached steps after warmup, with the reference PyTorch convolution. The median paired change was {a['paired_pct']:+.6f}% ({100+a['paired_pct']:.6f}% retained). Rates and energy use medians. Memory uses maxima. Paired ratios ranged from 95.03% to 103.49%, so the result does not establish a speedup.

| Arm | Trials in tok/s | Median | PyTorch MiB | NVML MiB | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |
|---|---|---:|---:|---:|---:|---:|---:|---:|""")
for arm,s in a['speed'].items():
    print('|',arm,'|',', '.join(f"{x:.6f}" for x in s['trials']),'|',' | '.join(f"{s[m]:.6f}" for m in ('tok_s','pytorch_peak_mib','nvml_peak_mib','nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run')),'|')
