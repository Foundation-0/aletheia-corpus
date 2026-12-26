"""Independent checks over the committed Cale measurements and our Dec 20 JSONs. No model execution."""
from pathlib import Path
import hashlib, json, statistics, sys, collections
root=Path(__file__).resolve().parent
lab=root/'cale_repo/research/qwen4_35b_lab'
m=root.parent/'lpi206_ml_campaign'
def read(p): return json.loads(p.read_text())
def check(cond,msg):
    if not cond: raise ValueError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
a=read(lab/'out/stage1_qwen4_baseline_and_ple.json')
b=read(lab/'out/stage2_qwen4_end2end_half_b_results.json')
lock=read(lab/'out/locked_qwen4_bookmark_core_manifest.json')
check(b['blueprint_sha256']==lock['blueprint_sha256'],'lock label')
core=b['variants']['Core_0_NoPLE_35B']
check(all(core[k]==x for k,x in a['half_b_35B_PLE_OFF'].items()),'baseline discrepancy')
cfg=read(root/'qwen4_config.json')['text_config']
print('Layer types',collections.Counter(cfg['layer_types']))
print('Stage 1 PLE-off vs Stage 2 unmasked, all summaries, rings and samples agree')
print('name, first-token wins by ring (20 each), total, REAS, p, margin, natural weight, mass')
for name,v in [('Teacher',a['half_b_untouched_56B_with_PLE']),*b['variants'].items()]:
    rings=v['by_ring']
    wins=[round(g['n']*g['acc']) for g in rings.values()]
    r=v['summary']['reasoning_5ring']
    check(len(rings)==9 and all(g['n']==20 for g in rings.values()),name)
    check(sum(w for w,k in zip(wins,rings) if k.startswith(('ring1','ring2')))==round(r['n']*r['acc']),name)
    if name!='Teacher': check(v['est_mass_B']==lock['variants'][name]['est_mass_B'],name)
    print(name,wins,sum(wins),r['acc'],r['mean_prob'],r['mean_margin'],v.get('mean_natural_kept_w'),v.get('est_mass_B'))
print('Coupled mass reduction vs off and on',*[1-10.6/x for x in [35.033404544,55.513863296]])
files=[m/(s+'_results.json') for s in ['w6b','w7a','w7b','w17a']]
for p in files: print(p.name,sha(p))
six,seven,split=[read(p)['models'] for p in files[:3]]
n=0
for key in ['qwen05','smollm2','hone']:
    sixcalls={r['layer']:r['nonbos']['gain'] for r in six[key]['layers']}
    direct={r['call']:r['direct']['nat']['mean'] for r in seven[key]['layers']}
    rows=split[key]['layers']
    n+=sum(r['n'] for r in rows)
    check(set(direct)=={r['call'] for r in rows},key)
    err=max(abs(sixcalls[k]-v) for k,v in direct.items())
    print(key, list(sixcalls.items())[:6], list(direct.items())[:2],err,statistics.mean(direct.values()),six[key]["mid"]["nonbos"]["gain"])
    f=max(abs(r['gains']['finite_gate']+r['gains']['finite_value']-r['gains']['frz']) for r in rows)
    j=max(abs(r['gains']['gate']+r['gains']['value']-r['gains']['jac']) for r in rows)
    check(max(f,j)<1e-10,'split')
    print(key,len(direct),statistics.mean(direct.values()),'max W6/W7 gap',err,'max finite, derivative residuals',f,j)
print('token-calls',n)
check(n==10432,'n')
print('PASS')
