import json, pathlib
p=pathlib.Path
v=json.load(open('STAGE1_VERDICT.json'))
g=v["verdict"]
s=v['runs']['splice']
c=v['credit']['canonical']
h=v['credit']['hardware']
r=s["rho"]
t=json.load(open('telemetry.json'))
print(g)
print('rho',r)
print('paths',s["paths"])
print({k: (v['kl'],v['agreement']) for k,v in s['schedules'].items()})
for k in [c,h]:
 print({a:b for a,b in k.items() if a!="table"})
 print({z:{a:round(b.get('predicted_tok_s',b['throughput']),4) for a,b in y.items()} for z,y in k['table'].items()})
print('power',t)
def kl(size,key):
 return s["blocks"][str(size)]["scores"][key]["kl"]
def pair(key):
 return ' / '.join(f'{kl(n,key):.5f}' for n in (4,6))
def schedule(key):
 a=s['schedules'][key]
 return f'{a["kl"]:.5f} / {a["agreement"]:.2%}'
def score(key):
 return ' | '.join(f'{c["table"][st][key]["throughput"]:.4f}' for st in ("good","interleaved","drought","live"))
def margin(k):
 a=v['runs'][k]
 return f'| {k.upper()} | {a["raw_identity"]}/64 | {a["guarded_identity"]}/64 | {a["replay_count"]} ({a["replay_rate"]:.2%}) | {a["calibrated_eps"]} / {a["max_eps"]} | {a["exceeded"]} | {a["max_tv"]:.6f} |'
traces='\n'.join(f'| {name} | {score(key)} |' for name,key in [('Static 1','static1'),('Static 2','static2'),('Static 3','static3'),('Static 4','static4'),('Streak reset','streak'),('AIMD','aimd'),('Flat debt','flat'),('Spec-Credit','credit')])
stats=f"""Qwen2.5-0.5B on one RTX 3080 Laptop GPU with 8 GiB. We use BF16 for layer skipping and draft traces. KL is in nats per scored token. Lower is better.

| Check | Result | Measurement |
| :--- | :--- | :--- |
| K1. Repair the skipped block | {g['K1']} | Naive KL divided by weighted KL for four and six skips was {s['blocks']['4']['ratio']:.3f} and {s['blocks']['6']['ratio']:.3f}. |
| K2. Predict and plan skips | {g['K2']} | Joint rank correlation {r['joint']:.4f}, floor {r['floor']:.4f}, update curl {r['skew_fraction']:.4f}, attention curl {r['attention_fraction']:.4f}. |
| K3. Control draft length | {g['K3']} | Retained {c['retention']:.2%} on good traces. Worst stress slowdown {c['worst']:.6f} against 37/36. |
| K4. Recover serial choices | {g['K4']} | Both precisions recovered 64/64 sequences. Both exceeded the 3% replay budget. |
| K5. Bound probability drift | {g['K5']} | {sum(v['runs'][k]['tv_pass'] for k in ('bf16','fp16')):,} of 32,768 matched prefixes met the two-sided bound. |

| Bridge | KL for four / six skips |
| :--- | :--- |
| Unchanged input | {pair('naive')} |
| Random projection | {pair('random')} |
| Unwhitened SVD | {pair('unwhitened')} |
| Isotropic Schur | {pair('isotropic')} |
| Weighted Schur | {pair('metric')} |

| Schedule for 18 active layers | KL / top choice agreement |
| :--- | :--- |
| Uniform, unchanged input | {schedule('uniform_naive')} |
| Uniform, repaired | {schedule('uniform')} |
| Additive, repaired | {schedule('additive')} |
| Coupled, repaired | {schedule('coupled')} |

The isotropic bridge gave the lowest KL for both blocks. The coupled and additive planners selected the same zero-based layers, 9, 10, 12, 13, 18 and 21. Both beat uniform spacing. Adding pair costs did not improve the choice.

The next table gives tokens per unit of modelled cost. Serial decoding scores 1. The interleaved column alternates high and low acceptance traces. The forced column replaces the low traces with rejections.

| Policy | Good | Interleaved | Forced | All real |
| :--- | ---: | ---: | ---: | ---: |
{traces}

With measured median costs, Spec-Credit retained {h['retention']:.2%} of the best fixed width on good traces. On the full trace its estimated rate was {h['table']['live']['credit']['predicted_tok_s']:.2f} tokens/s against {h['table']['live']['serial']['predicted_tok_s']:.2f} for serial. The cost model matters when interpreting this result.

| Precision | Raw matches | Guarded matches | Replays / 16,384 | Calibration / observed max error | Above calibration | Max TV |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
{margin("bf16")}
{margin("fp16")}

The BF16 estimate was exceeded six times. No accepted choice outside the replay set disagreed with its serial check. All 32,768 rows also satisfied the sharper spread inequality.

The three jobs used {t["energy_wh_run"]:.4f} Wh at a time-weighted mean of {t["nvml_avg_power_w"]:.2f} W. Peak sampled board memory was {max(j['sampled_peak_mib'] for j in t['jobs'].values()):.1f} MiB. Each job ended with zero allocated PyTorch bytes."""
p('pack/README.md').write_text(p('audit/readme.in').read_text().replace('RESULTS',stats))
