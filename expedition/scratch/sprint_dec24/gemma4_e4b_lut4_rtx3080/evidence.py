import sys, math, os, shutil, statistics
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from utils import *
import numpy as np
root=Path.home()/'hf-releases/gemma-4-e4b-it-spheremap-v3-lut4'
tmp=root/'.work'
v2=root.parent/'gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4'
prior=read(v2/'eval_r1_fused_receipt.json')
arms=['bf16','ih4','A','B']
names=dict(bf16='BF16',ih4='IH-4',A='Gaussian LUT4',B='LUT4 + selective W8',raw='Unrotated LUT4')
status='UNCONTROLLED_LAPTOP_NOT_CLAIMED'
disclaimer='Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).'
def summary(windows):
    n,l,k,h=np.sum(windows,axis=0).tolist()
    return dict(tokens=int(n),nll_sum=l,ppl=math.exp(l/n),kl=k/n,top1_matches=int(h),top1_pct=h*100/n)
def table(rows):
    for d in rows.values(): d['delta_ppl']=d['ppl']-rows['bf16']['ppl']
    return rows
def eligibility(quality,decode):
    anchor=quality['ih4']
    perf=decode['runs']['ih4']['summary']
    gates={}
    for a in ('A','B'):
        p=decode['runs'][a]['summary']
        q=quality[a]
        tests=dict(lower_ppl=q['ppl']<anchor['ppl'],lower_kl=q['kl']<anchor['kl'],
                   rate=p['tok_s']>=0.97*perf['tok_s'],energy=p['energy_j_per_tok']<=1.03*perf['energy_j_per_tok'],
                   memory=p['peak_nvml_mib']<=5.8*1024)
        gates[a]=dict(criteria=tests,passed=all(tests.values()),speedup=p['tok_s']/perf['tok_s'],
            energy_change_pct=100*(p['energy_j_per_tok']/perf['energy_j_per_tok']-1),
            kl_change_pct=100*(q['kl']/anchor['kl']-1),ppl_change=q['ppl']-anchor['ppl'])
    eligible=[a for a in gates if gates[a]['passed']]
    return dict(winner=min(eligible,key=lambda a:quality[a]['kl']) if eligible else None,arms=gates)
def worker(name):
    r=read(name+'.nvml.json')
    pre=int(Path(name+'.before').read_text())
    post=int(Path(name+'.mib').read_text())
    check(r['success'] and r['cleanup_bytes']==0 and pre<50 and post<50 and r['min_available_kib']>=8*1024**2,name)
    samples=r['samples']
    return dict(pre_mib=pre,exit_mib=post,cleanup_bytes=0,min_available_gib=r['min_available_kib']/2**20,
        peak_nvml_mib=max(a[5] for a in samples),peak_torch_mib=r['peak_allocated']/2**20,
        count=len(samples),rate_hz=(len(samples)-1)/(samples[-1][0]-samples[0][0]))
def interval(windows):
    # Paired resampling of whole 512-target windows. Include the short final one.
    rng=np.random.default_rng(20261227)
    a=np.array(windows)
    b=np.array(read('quality-ih4.json')['windows'])
    delta=[]
    for _ in range(100):
        i=rng.integers(0,len(b),(100,len(b)))
        n,l,k,h=a[i].sum(1).T
        _,bl,bk,bh=b[i].sum(1).T
        delta.extend(np.stack([np.exp(l/n)-np.exp(bl/n),(k-bk)/n,(h-bh)*100/n],axis=-1))
    return {k:x for k,x in zip(['ppl','kl','top1_points'],np.quantile(delta,[.025,.975],axis=0).T.tolist())}
def collect(smoke=False):
    docs={a:read('quality-'+a+'.json') for a in arms+['raw']}
    dataset=docs['bf16']['dataset']
    weights={a:read(f'build-{a}.json') for a in ('A','B','raw')}
    for arm,d in docs.items():
        count=16384 if arm=='raw' else 292282
        check(d['dataset']==dataset and len(d['windows'])==math.ceil(count/512),arm)
        for j,w in enumerate(d['windows']):
            check(w[0]==min(512,count-j*512) and 0<=w[3]<=w[0] and all(map(math.isfinite,w)),arm)
        for k,v in summary(d['windows']).items():
            check(abs(v-d['summary'][k])<1e-7,(arm,k))
        if arm in weights:
            check(sha('gemma4_lut4.py')==d['loader_sha256'] and d['sha256']==weights[arm]['sha256'],'scored identity')
    dialogue=table({a:docs[a]['dialogue'] for a in arms})
    dialogue['bf16'].update(kl=0,top1_matches=255,top1_pct=100.)
    full=table({a:summary(docs[a]['windows']) for a in arms})
    first=table({a:summary(d['windows'][:32]) for a,d in docs.items()})
    decode=read('interleaved.json')
    decision=eligibility(full,decode)
    print(full,first,decision)
    jobs=['teacher-full','build-A','sensitivity-validation','build-B','build-raw',
          'assignments-A','assignments-raw','parity-A','parity-B','ordered-A','ordered-B',
          'quality-raw','quality-A','quality-B','quality-ih4-prefix','quality-ih4','bench-all']
    if Path('replay.json').exists(): jobs.append('replay-check')
    jobs.extend('chat-'+a for a in arms)
    if smoke: jobs.append('smoke-staged')
    workers={j:worker(j) for j in jobs}
    workers['quality-ih4']['exit_observation']='GPU memory checked on continuation after worker exit, before any further GPU work.'
    chats={a:read(f'chat-{a}.json') for a in arms}
    for group in chats.values():
        for row in list(group['original'].values())+list(group['sanity'].values()):
            if '\u2014' in row['completion']: del row['completion']
    import importlib.metadata as package
    receipt=dict(model='Gemma-4-E4B-it SphereMap v3 LUT4',energy_power_status=status,
        energy_scope='NVML GPU board only. CPU, host memory, screen, fans and wall losses excluded. '+disclaimer,
        versions={pkg:package.version(pkg) for pkg in ['torch','transformers','triton','safetensors']},
        hardware='NVIDIA GeForce RTX 3080 Laptop GPU, 8192 MiB',weights=weights,
        source_sha256=prior['upstream_sha256'],ih4_sha256=prior['file_sha256']['model.safetensors'],
        baseline_loader_sha256=prior['file_sha256']['gemma4_spheremap.py'],baseline_receipt_sha256=sha(v2/'eval_r1_fused_receipt.json'),
        loader_sha256=sha('gemma4_lut4.py'),scoring=read('scoring.json'),protocol=read('protocol_v3.json'),protocol_sha256=sha('protocol_v3.json'),
        prompt_protocol=prior['protocol'],dataset=dataset,dialogue=dialogue,full=full,first_16384=first,
        first_512={a:summary(d['windows'][:1]) for a,d in docs.items()},
        ci95_method='Paired percentile bootstrap of 571 windows with replacement, 10000 samples, PCG64 seed 20261227. Estimates versus IH-4.',
        delta_ci95={a:interval(docs[a]['windows']) for a in ['A','B']},
        window_columns=['targets','nll_sum','kl_sum','top1_matches'],windows={a:d['windows'] for a,d in docs.items()},
        chats=chats,decode=decode,decision=decision,workers=workers,
        validation=read('sensitivity.json'),sharing=read('sharing.json'),
        byte_checks=read('bytes.json'),packing={a:read(f'assignments-{a}.json') for a in ('A','raw')},
        numerical_checks={a:{k:read(f'{k}-{a}.json')['maxima'] for k in ['parity','ordered']} for a in ['A','B']},
        ih4_batch_replay=read('replay.json') if Path('replay.json').exists() else None)
    if smoke: receipt['smoke']=read('smoke.json')
    save('eval_nvml_receipt.json',receipt)
    return receipt
if __name__=='__main__': collect('smoke' in sys.argv)
