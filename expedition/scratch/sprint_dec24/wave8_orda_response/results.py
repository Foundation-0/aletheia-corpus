from pathlib import Path
from fractions import Fraction
import json,hashlib,statistics
root=Path(__file__).parent
def load_run(mode):
    raw=(root/(mode+'.out')).read_bytes()
    if not raw.endswith(b'ALL_CDQI_V4_GATES_PASS=1\n') or (root/(mode+'.status')).read_text().strip()!='0':
        raise ValueError(mode)
    j=json.loads(raw.rsplit(b'\n',2)[0])
    data=j['results']
    if hashlib.sha256(json.dumps(data,separators=(',',':')).encode()).hexdigest()!=j['payload_sha256']:
        raise ValueError('payload digest')
    print(mode,hashlib.sha256(raw).hexdigest(),j['payload_sha256'])
    return data
data=load_run('standard')
for mode in ('optimized','warnings'):
    if load_run(mode)!=data: raise ValueError(mode)
a=data['suite3_matched_ood_extrapolation']
study=a.pop('paired_study')
c=study['checkpoints']
print(json.dumps(data,indent=1))
print(study['eight_seed_routing'],study['quantized_correct'],study['clusters_checked'],study['bound_violations'])
print('norms', [m['peak_u'] for m in c])
for n in ('256','512'):
    print('length',n)
    for m in c:
        r=m['routing'][n]
        print(m['seed'],r['sparse_correct'],r['dense_correct'],*(round(r['screens'][k]['entry_skip'],4) for k in ['pca','legacy_id']))
    for k in ['time16','legacy_id','shuffled_id','shuffled_pca','pca']:
        rr=[m['routing'][n]['screens'][k] for m in c[1:]]
        print(k,*[f"{100*sum(r['skipped_'+key] for r in rr)/sum(r[key] for r in rr):.2f}%" for key in ('clusters','entries')],sum(r['clusters'] for r in rr))
    print('ref',c[0]['routing'][n])
for k in ['fp16_at_16','fp16_at_436']:
    print(k, c[0][k])
    print('all', {a:(max if a.startswith('max') else sum)(m[k][a] for m in c) for a in c[0][k]})
    print('checkpoints with naive failures',sum(m[k]['naive_failures']>0 for m in c))
for k in ['max_integer_bound','max_dyadic_bound']:
    worst=max(Fraction(m['q15_16'][k]) for m in c)
    print(k,worst,float(worst),float(32767/worst))
print('all rows',sum(m['q15_16']['rows'] for m in c))
for n,stats in study['quantized_correct'].items():
    print(n,' '.join('%.2f%%'%(100*stats[k]/stats['examples']) for k in ['W4','W4-H64']))
print('8seed screens',sum(r['clusters'] for m in c[1:] for n in m['routing'].values() for r in n['screens'].values()))
