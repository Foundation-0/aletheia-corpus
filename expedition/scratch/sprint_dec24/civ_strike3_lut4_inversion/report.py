"""Recompute summaries, error decomposition, paired passage effects, and residual trajectories."""
import csv,math,json,hashlib,ast,re
from pathlib import Path
base=Path(__file__).resolve().parent
def get(fname): return json.loads((base/fname).read_text())
def check(ok,msg):
    if not ok: raise ValueError(msg)
def dump(fname,rows):
    with (base/fname).open('w') as f:
        out=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
        out.writeheader()
        out.writerows(rows)
def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def read(tag,arm,ref):
    d=get(tag+'-'+arm+'.json')
    for corpus in ['primary','wt']:
        m=d[corpus]
        check(m['token_sha256']==ref[corpus]['token_sha256'],arm)
        check(abs(math.log(m['ppl']/ref[corpus]['ppl'])-m['kl']-m['target_term'])<1e-10,arm)
        check(abs(math.log(m['ppl'])-sum(m['nll_rows'])/m['tokens'])<1e-10,arm)
    return d
def stats():
    rows,drift,bench=[],[],[]
    for tag,layers in [('spark',36),('gemma',42),('qwen',32)]:
        ref=get(tag+'-bf.json')
        for arm in ('bf','ih','DL3'):
            if not (base/f'{tag}-{arm}.json').exists(): continue
            d=read(tag,arm,ref)
            check(d['cleanup_bytes']==0,'teardown')
            b=d['decode']
            m=d['primary']
            check(len(b['ids'])==128 and b['energy_power_status']=='UNCONTROLLED_LAPTOP_NOT_CLAIMED',arm)
            check(abs(b['nvml_avg_power_w']/b['tok_s']-b['energy_j_per_tok'])<1e-8,arm)
            bench.append(dict(model=tag,codec=arm,tok_s=b['tok_s'],peak_MiB=b['peak_mib'],power_W=b['nvml_avg_power_w'],
               J_tok=b['energy_j_per_tok'],Hz=b['measured_hz'],ppl=m['ppl'],wt=d['wt']['ppl'],kl=m['kl'],top=m['top'],
               rmse=m['rmse'],chat=d.get('chat',m)['ppl'],target_term=m['target_term'],passes=''.join('Y' if a['passed'] else 'N' for a in d['answers'])))
        if tag=='qwen': continue
        for file in sorted(base.glob(tag+'-*-dense.json')):
            arm=file.stem[len(tag)+1:]
            d=read(tag,arm,ref)
            m=d['primary']
            wt=d['wt']
            rows.append(dict(model=tag,arm=arm.split('-')[0],sqnr_dB=d['sqnr'],global_db=d['global_db'],fro=d['act_fro'],
               relative=d['rel'],gain=d['gain'],ppl=m['ppl'],kl=m['kl'],target_term=m['target_term'],top=m['top'],
               rmse=m['rmse'],wt=wt['ppl'],wt_kl=wt['kl'],wt_top=wt['top'],wt_target=wt['target_term'],chat=d.get('chat',m)['ppl'],clipped=d.get('clipped'),
               clip_sq_share=d.get('clip_sq_share'),clip_act_sq_ratio=d.get('clip_act_sq_ratio'),dc_share=d.get('dc_sq_share')))
            check(len(d['residual_norm'])==layers==len(ref['residual_norm']),arm)
            for i in range(layers):
                block=[v for k,v in d['matrices'].items() if f'layers.{i}.' in k]
                sig,err,y,e,dot=map(sum,zip(*block))
                gain=dot/y
                drift.append(dict(model=tag,arm=arm.split('-')[0],layer=i,N=len(block),sqnr=10*math.log10(sig/err),
                    fro=math.sqrt(e),relative=math.sqrt(e/y),gain=gain,local_norm_ratio=math.sqrt(1+2*gain+e/y),
                    residual_norm_ratio=d['residual_norm'][i]/ref['residual_norm'][i]))
    if rows:
        dump('factorial.csv',rows)
        dump('layers.csv',drift)
    dump('bench.csv',bench)
    if (base/'spark-DL3-dense.json').exists():
        rows=[]
        for arm in ['ih','DL3-dense','DL3']:
            if not (base/f'spark-{arm}.json').exists(): continue
            a=get(f'spark-{arm}.json')['primary']['nll_rows']
            b=get('spark-bf.json')['primary']['nll_rows']
            for i,(l,r) in enumerate([(0,72),(72,127),(127,193),(193,244)]):
                rows.append(dict(arm=arm,passage=i+1,tokens=r-l,delta_nats=(sum(a[l:r])-sum(b[l:r]))/(r-l),
                    leave_one_out=(sum(a)-sum(b)-sum(a[l:r])+sum(b[l:r]))/(244-r+l)))
        dump('passages.csv',rows)
def verify():
    checks=[digest(base/f'parity-{mode}.json') for mode in ('base','opt','warn')]
    check(len(set(checks))==1,checks)
    d=get('parity-base.json')
    check(d['source']==digest(base/'lut4.py') and d['cleanup_bytes']==0,'parity')
    check(len(d['rows'])==160,'cases')
    check(not any(isinstance(n,ast.Assert) for f in base.glob('*.py') for n in ast.walk(ast.parse(f.read_text()))),'assert')
    err=max(r['max_abs'] for r in d['rows'] if r['dtype']=='torch.float32')
    cos=min(r['min_cos'] for r in d['rows'] if r['dtype']=='torch.bfloat16')
    check(err<2.e-5 and cos>.99999,(err,cos))
    expected={pair+k for pair in ('HI','HL','DI','DL') for k in 'RLMGAV'}
    expected.update(pair+k for pair in ('HL','DL') for k in '3X')
    expected.update(pair+k for pair in ('HU','DU') for k in 'RL')
    for tag in ['spark','gemma','qwen']:
        for arm in ['bf','ih','DL3']:
            d=get(f'{tag}-{arm}.json')
            check(len(d['answers'])==5 and d['cleanup_bytes']==0,(tag,arm))
            b=d['decode']
            trace=b['trace']
            check(98<b['measured_hz']<102 and b['max_sample_gap_s']<0.2,'rate')
            check(trace[0][0]<=b['start']<b['end']<=trace[-1][0],'telemetry')
        if tag=='qwen': continue
        for arm in expected:
            d=get(f'{tag}-{arm}-dense.json')
            check(len(d['matrices'])==dict(spark=180,gemma=343)[tag],arm)
            a,b,y,e,ey=map(math.fsum,zip(*d['matrices'].values()))
            check(math.isclose(e,d['act_fro']**2) and math.isclose(ey/y,d['gain']),arm)
            if tag=='spark':
                check(d['receipt_sha256']=='a23fbe31d0084082ee58b1a737977956056e84318f9822fe655c550d7673d8e1',arm)
                check(d['chat']['token_sha256']==get('spark-bf.json')['chat']['token_sha256'],arm)
    print('R4',checks[0],'FP32',err,'BF16',cos,'factorial and controls',len(expected)*2)
if __name__=='__main__':
    stats()
    verify()
