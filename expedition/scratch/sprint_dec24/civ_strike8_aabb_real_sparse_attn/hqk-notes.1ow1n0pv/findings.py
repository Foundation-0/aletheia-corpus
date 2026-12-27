import csv
from pathlib import Path
import json
def rows(file):
    return list(csv.DictReader(open(file+".csv")))
x=[r for r in rows('hqk') if r['case']=='real']
a=json.loads(Path('hqk_audit.json').read_text())
def get(m='3B', t=32768, hd=1, bits=4, eps=.01, bound='sub8',mode='affine',width=64):
    [r]=[r for r in x if (r['model'],int(r['T']),int(r['hd']),int(r['bits']),float(r['eps']),r['bound'],r['mode'],int(r['width']))==(m,t,hd,bits,eps,bound,mode,width)]
    return r
def fmt(rs, field, n=3):
    return ' / '.join(f"{float(r[field]):.{n}f}" for r in rs)
out=['# Signed Hadamard screening on real Qwen2.5 decode',
'**The 4-bit screen cleared 30% per head. Dense Triton still won every latency and energy comparison.**',
'One final dense query per layer and head on 12 BF16 replays. Temporal B=16, first block and last 128 tokens protected. Percentages include protected blocks.',
'',
'## FP64 progressive selection, 3B at 32K',
'Affine groups of 64, residual norms on orthogonal groups of eight. Slack is mean excess over the true block maximum. Pruning skips full K and V per query head.',
'',
'|Bits|Slack raw / rotated|Pruned % raw / rotated at 0.01|Rotated % at 0.005 / 0.001|Rotated shared % at 0.01|',
'|---|---:|---:|---:|---:|']
for bits in (2,3,4):
    pair=[get(bits=bits,hd=i) for i in range(2)]
    out.append(f"|{bits}|{fmt(pair,'slack',6)}|{fmt(pair,'pruned_pct',5)}|{fmt([get(bits=bits,eps=e) for e in (.005,.001)],'pruned_pct',5)}|{float(pair[1]['shared_pct']):.6f}|")
best=min((r for r in x if r['model']=='3B' and r['T']=='32768' and r['eps']=='0.01'),key=lambda r:float(r['slack']))
print('lowest slack',best)
out.extend(['',
f"The lowest tested mean slack was {float(best['slack']):.9f} logits. Rotation reduced mean key kurtosis from 10.64873 to 2.86377 and peak/RMS from 5.02547 to 2.75212. One sign draw.",
f"With rotated affine 4-bit groups, Cauchy-Schwarz / Hölder / subspace pruning was {fmt([get(bound=b) for b in ('CS','Holder','sub8')],'pruned_pct')}%. Subspace symmetric groups / affine whole tokens gave {fmt([get(mode='symmetric'),get(width=128)],'pruned_pct')}%.",
'On this replay ball / AABB / two boxes / true peak / mass oracle gave 0.27 / 0.52 / 1.21 / 53.67 / 74.07%. The earlier six-replay means were 0.34 / 1.14 / 2.27 / 44.44 / 64.29%.',
'',
'## Rotated affine 4-bit subspace results by model, ε=0.01',
'|Model|Head pruning % at 4K / 8K / 16K / 32K|32K slack raw / rotated|32K shared %|32K mass oracle %|',
'|---|---:|---:|---:|---:|'])
for m in ('0.5B','1.5B','3B'):
    z=[get(m,t) for t in (4096,8192,16384,32768)]
    ref=next(r for r in rows('hqk_baselines') if r['model']==m and r['T']=='32768')
    out.append(f"|{m}|{fmt(z,'pruned_pct')}|{fmt([get(m,hd=0),z[-1]],'slack',5)}|{float(z[-1]['shared_pct']):.3f}|{float(ref['mass_pct']):.3f}|")
out.extend(['',
'## RTX 3080 Laptop, warmed attention graphs, milliseconds and gross board mJ per layer-step',
'F = Flash SDPA, D = dense Triton, Q = fused INT4 screen with equal quotas, S = packed screen with 32 extra witnesses, sorting and sparse gather. Static cache packing excluded.',
'',
'|Model|Q / S pruned %|F / D / Q / S ms|F / D / Q / S mJ|',
'|---|---:|---:|---:|'])
for m in ('1.5B','3B'):
    for t in [16384,32768]:
        arm={r['mode']:r for r in rows('hqk_timing') if r['model']==m and int(r['T'])==t}
        z=[arm[k] for k in ['flash','dense','hqk','sorted']]
        out.append(f"|{m} {t//1024}K|{fmt(z[2:],'pruned_pct',2)}|{fmt(z,'ms',5)}|{fmt(z,'mJ',3)}|")
out.extend(['',
'At 3B 32K, S took 5.25× dense time. Only 8.51644% of KV blocks were unused by all siblings. NVML measures gross GPU board energy, excludes wall power and has limited time resolution.',
'For ideal packed reads plus retained BF16 K and V, break-even code width b* = 32p − metadata bits per dimension. S at 3B 32K used 5.25 metadata bits, giving b* = 4.581896 per head or −2.524740 shared. Sorting and rereads cost extra.',
f"Zero violations in {a['real_token_intervals']:,} real FP64 token intervals, {a['real_peak_checks']:,} block checks and {a['gpu_peak_checks']:,} GPU block audits. Needle recall {a['needle_hits']:,}/{a['needle_tests']:,} across repeated settings on {a['needle_queries']} queries.",
f"Gaussian progressive selection dropped {a['gaussian_drops']:,}/{a['gaussian_blocks']:,} blocks with zero budget violations. Equal quotas allowed zero drops. See METHODS.md, hqk.csv, hqk_timing.csv and explorer.html."])
print(len(out))
Path('FINDINGS_HQK_BRAID.md').write_text('\n'.join(out)+'\n')
