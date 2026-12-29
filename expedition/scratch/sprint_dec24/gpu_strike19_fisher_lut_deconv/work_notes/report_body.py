from pathlib import Path
import json
root=Path(__file__).resolve().parent/'deliverable'
res=root/'results'
def read(name):return json.loads((res/(name+'.json')).read_text())
def stage(name):return read(name)['result']
a=read('audit')
arms=a['arms']
sel=stage('selection')
keys=list(a['splits'])
def fmt(v):return f'{v:.10f}'
def across(fn):return ' / '.join(fn(k) for k in keys)
print('## Test results')
print()
print('Each cell gives forward KL in nats per target. Lower is better. The last two columns count exact 16-token matches to BF16 out of eight prompts. All arms add 0 inference FLOPs.')
print()
print('| Arm | Wiki 2K | Wiki 16K | GSM8K | ARC-C | ΔB | GSM / 8 | ARC / 8 |')
print('|---|---:|---:|---:|---:|---:|---:|---:|')
for name,row in arms.items():
    values=[fmt(row[k]['kl']) for k in keys]
    print('| '+' | '.join([name,*values,str(a['storage'][name]['delta_bytes']),str(row['math']['exact16']),str(row['arc']['exact16'])])+' |')
print()
print('## Reflection and transfer')
print()
print('R is the increase in KL for a reflection divided by the absolute change for its fitted arm, both relative to A. Gains use unrounded KL and percentage points of reduction from A.')
print()
print('| Split | R(S1) | R(F1) | ΔKL F1 vs S1 | R(F_pos) | ΔKL F_pos vs S1 | R(BEST) | Winner vs v1, pp |')
print('|---|---:|---:|---:|---:|---:|---:|---:|')
for title,k in zip(['Wiki 2K','Wiki 16K','GSM8K','ARC-C'],keys):
    d=a['splits'][k]
    r=d['ratios']
    print(f"| {title} | {r['S1']:.8f} | {r['F1']:.8f} | {d['F1_minus_S1']:.10f} | {d['positive_ratio']:.8f} | {d['positive_minus_S1']:+.10f} | {r['BEST']:.8f} | {d['gain_pp']:+.6f} |")
print()
print('Short null wins against A on 24 windows totalled '+', '.join(f'{n} {arms[n]["wins24"]}/24' for n in ['N_S1','N_F1','N_pos','N_BEST'])+'.')
print()
for arm in ('S1','S+R',sel['winner']):
    print(arm,'KL reduction vs A was',across(lambda k:f"{arms[arm][k]['reduction_pct']:.6f}%")+'.')
print()
print('## Calibration')
for k in ('start','multi','centroids','selection'):
    if k=='selection':
        print(sel['selection'],sel['candidates'],sel['line'],sel['readout']['validation'])
    elif k=='start':print(stage(k)['curve'])
    else:print(stage(k))
