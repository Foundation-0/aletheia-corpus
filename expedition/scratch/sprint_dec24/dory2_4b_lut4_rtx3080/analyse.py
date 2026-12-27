"""Recompute the decision from the per-window measurements and raw pynvml traces."""
import hashlib
import json
import math
import statistics
from pathlib import Path
import numpy as np

PRIMARY=('bf16','ih4','lut','protected')
DECODE=PRIMARY+('fused',)
CONTROLS=('raw','metal','rms')
SCOPE=('NVML records board-level instantaneous GPU power telemetry, not wall-plug total system energy. '
       'Readings include idle GPU draw and other GPU activity. CPU and system memory power are excluded.')
def require(cond,msg):
    if not cond:
        raise RuntimeError(msg)
def digest(p):
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def read(p):
    return json.loads(Path(p).read_text())
def write(p,doc):
    Path(p).write_text(json.dumps(doc,indent=2,allow_nan=False)+'\n')
def close(a,b,tol=1e-8):
    require(math.isclose(a,b,rel_tol=tol,abs_tol=tol),f'{a} vs {b}')
def check_worker(job):
    data=read(job+'.nvml.json')
    mib=int(Path(job+'.mib').read_text())
    require(data['success'] and data['cleanup_bytes']==0 and mib<50,job)
    worker=dict(peak_allocated_mib=data['peak_allocated']/2**20,
                peak_board_mib=max(row[-1] for row in data['samples']),
                cleanup_bytes=data['cleanup_bytes'],exit_mib=mib,
                telemetry_sha256=digest(job+'.nvml.json'))
    if Path(job+'.exit.json').exists():
        obs=read(job+'.exit.json')
        require(obs['post_exit_mib']==mib,'exit measurement')
        worker['exit_observation']=obs
    return worker
def verify_timing(arm,alternate=False):
    data=read('interleaved.json')['runs'][arm] if alternate else read('decode-'+arm+'.json')
    stream=read('interleave-all.nvml.json' if alternate else 'decode-'+arm+'.nvml.json')
    samples=np.array(stream['samples'])
    require(len(data['repeats'])==3,arm)
    for window in data['repeats']:
        start,end=window['start'],window['end']
        t=samples[:,0]
        require(t[0]<=start<end<=t[-1] and (np.diff(t)>0).all(),'clock')
        used=samples[(t>=start)&(t<=end)]
        times=np.r_[start,used[:,0],end]
        powers=np.interp(times,t,samples[:,1])
        energy=np.sum(np.diff(times)*0.5*(powers[:-1]+powers[1:]))
        close(energy,window['energy_wh_run']*3600)
        close(energy/(end-start),window['nvml_avg_power_w'])
        close(energy/128,window['energy_j_per_tok'])
        close(128/energy,window['energy_tok_per_j'])
        close(128/(end-start),window['tok_s'])
        close(used[:,-1].max(),window['used_mib'])
        close((len(used)-1)/(used[-1,0]-used[0,0]),window['measured_hz'])
        require(len(window['tokens'])==128 and window['measured_hz']>=80 and window['unknown_bits']==0,arm)
        require(len(used)==window['sample_count'] and window['gpu_temp_c']==used[:,2].max(),arm)
        close(window['max_sample_gap_s'],np.diff(used[:,0]).max())
        require(window['max_sample_gap_s']<=.2 and window['throttle_mask']==np.bitwise_or.reduce(used[:,3].astype(int)),arm)
    for k,val in data['summary'].items():
        aggregate=max if k in ('used_mib','peak_allocated_mib','gpu_temp_c') else statistics.median
        close(val,aggregate([r[k] for r in data['repeats']]))
    return data
def rows(arm):
    d=read(f'eval-{arm}.json')
    arr=np.array([w for b in d['batches'] for w in b['windows']])
    return d,arr
def pooled(x):
    n,loss,kl,hits=x.sum(0)
    return dict(tokens=int(n),ppl=math.exp(loss/n),kl=kl/n,top1_pct=100*hits/n)
def quality_check(arm):
    data,arr=rows(arm)
    s=data['summary']
    require(s['tokens']==data['tokens'] and data['tokens']>=16384 and np.isfinite(arr).all(),arm)
    for k,v in pooled(arr).items(): close(v,s[k])
    states=np.array([b['state_sums'] for b in data['batches']]).sum(0)
    np.testing.assert_allclose(np.sqrt(states[8:12]/states[4:8]),s['drift'])
    np.testing.assert_allclose(np.sqrt(states[13:15]/states[12:14]),s['step_ratio'])
    require((arr[:,0]<=512).all() and (arr[:,0]>0).all() and (arr[:,3]<=arr[:,0]).all(),arm)
    return dict(**s,ids_sha256=data['token_ids_le_i64_sha256'],test_sha256=data['parquet_sha256'],windows=len(arr))
def paired(arm):
    _,x=rows(arm)
    _,y=rows('ih4')
    require(np.array_equal(x[:,0],y[:,0]),'unmatched targets')
    # Partition in order into clusters of 8 windows, including one partial cluster.
    blocks=np.add.reduceat(np.stack((x,y),axis=1),np.arange(0,len(x),8),axis=0)
    rng=np.random.default_rng(20261226)
    idx=rng.integers(len(blocks),size=(10000,len(blocks)))
    draws=blocks[idx].sum(1)
    n=draws[:,:,0]
    def delta_ci(metric):
        return np.percentile(metric[:,0]-metric[:,1],[2.5,97.5]).tolist()
    return dict(ppl=delta_ci(np.exp(draws[:,:,1]/n)),kl=delta_ci(draws[:,:,2]/n),
                top1_pp=delta_ci(100*draws[:,:,3]/n))
def compare(q,d,sizes):
    baseline=q['ih4']
    time=d['ih4']['summary']
    outcomes={}
    for candidate in ('lut','protected'):
        m=q[candidate]
        t=d[candidate]['summary']
        delta=m['ppl']-baseline['ppl'],m['kl']-baseline['kl'],m['top1_pct']-baseline['top1_pct']
        quality=delta[0]<=0 and delta[1]<=0 and delta[2]>=0 and min(delta[:2])<0
        parity=delta[0]<=0.01*baseline['ppl'] and delta[1]<=.01 and delta[2]>=-1
        speed=t['tok_s']/time['tok_s']
        energy_ratio=time['energy_j_per_tok']/t['energy_j_per_tok']
        eligible=(quality or (parity and speed>1 and energy_ratio>1)) and sizes[candidate]['file_bytes']<=2.75*2**30
        outcomes[candidate]=dict(ppl_delta=delta[0],kl_delta=delta[1],agreement_delta_pp=delta[2],
            quality_improvement=quality,parity=parity,decode_speedup=speed,ih4_j_per_tok_over_candidate=energy_ratio,
            paired_cluster_bootstrap_95=paired(candidate),eligible=eligible)
    ok=[k for k,v in outcomes.items() if v['eligible']]
    winner=min(ok,key=lambda a:q[a]['kl']) if ok else None
    return dict(comparisons=outcomes,winner=winner)
def main():
    require(digest('protocol.json')==Path('protocol.sha256').read_text().split()[0],'protocol changed')
    protocol=read('protocol.json')
    jobs=['interleave-all','select_pins-validation','build-lut','build-protected','micro-lut','extra-controls']
    jobs+=['evaluate-'+k for k in PRIMARY]+['decode-'+k for k in DECODE]+['chat-'+k for k in PRIMARY]
    workers={job:check_worker(job) for job in jobs}
    d={k:verify_timing(k) for k in DECODE}
    interleaved={k:verify_timing(k,True) for k in DECODE}
    orders=read('interleaved.json')['orders']
    require(len(orders)==3 and all(sorted(o)==sorted(DECODE) for o in orders),'interleave coverage')
    trials=[interleaved[k]['repeats'][i] for i,o in enumerate(orders) for k in o]
    require(all(left['end']<right['start'] for left,right in zip(trials,trials[1:])),'interleave order')
    for k in DECODE:
        require(interleaved[k]['prompt']==d[k]['prompt'],'interleave prompt')
        require(all(rep['tokens']==d[k]['repeats'][0]['tokens'] for rep in
                    d[k]['repeats']+interleaved[k]['repeats']),k+' trajectory')
    q={k:quality_check(k) for k in PRIMARY}
    require(all((v['windows'],v['tokens'])==(590,301616) for v in q.values()),'incomplete primary evaluation')
    require(len({v['ids_sha256'] for v in q.values()})==1,'different primary test targets')
    for k in PRIMARY: q[k]['delta_ppl']=q[k]['ppl']-q['bf16']['ppl']
    prefix=[quality_check(k) for k in CONTROLS+('loop',)]
    require(all((v['windows'],v['tokens'],v['test_sha256'])==(32,16384,q['bf16']['test_sha256'])
                for v in prefix) and len({v['ids_sha256'] for v in prefix})==1,'control targets')
    aux={k:pooled(rows(k)[1][:32]) for k in PRIMARY+CONTROLS+('loop',)}
    for v in aux.values(): v['delta_ppl']=v['ppl']-aux['bf16']['ppl']
    for k in ('metal','rms','lut','protected','loop'):
        aux[k]['kl_gap_closed_pct']=None if aux['raw']['kl']<=aux['ih4']['kl'] else 100*(aux['raw']['kl']-aux[k]['kl'])/(aux['raw']['kl']-aux['ih4']['kl'])
    calibration=read('protection.json')
    require(calibration['split']=='validation' and q['bf16']['test_sha256']!=calibration['parquet_sha256'],'calibration')
    diag=read('diagnostics.json')
    require(len(diag['projections'])==231 and len(calibration['pins'])==6,'diagnostic coverage')
    weights={k:read(f'build-{k}.json') for k in ('lut','protected')+CONTROLS}
    # Describe the controls in the exported copy. Keep the frozen protocol untouched.
    protocol['controls'].update(
        raw='Reference 16-level table with group RMS, no rotation on down projections, unsigned H64 elsewhere.',
        metal='Reference 16-level table with D64 then H64 and three least squares scale refinements on CUDA.',
        loop='Gaussian LUT4 with W8 on three shared and three unshared down projections ranked on validation.')
    for k in ('raw','metal'):
        weights[k]['config']['codebook']='reference-16-level'
    for k in ('lut','protected'):
        w=weights[k]
        require(w['payload_bytes']==sum(w['parts'].values()) and w['file_bytes']<=2.75*2**30,'payload')
    require(weights['protected']['config']['w8_down']==calibration['pins'],'W8 set')
    chat={k:read('chat-'+k+'.json') for k in PRIMARY}
    require(len({d[k]['prompt'] for k in DECODE})==1,'decode prompt')
    for key in chat['bf16']:
        require(len({tuple(chat[k][key]['input_ids']) for k in PRIMARY})==1,'chat prompt')
    decision=compare(q,d,weights)
    doc=dict(protocol=protocol,hardware=read('decode-bf16.nvml.json')['gpu'],
        energy_power_status='UNCONTROLLED_LAPTOP_NOT_CLAIMED',
        scope=SCOPE,quality_paths={'fused':'Shares the Tier 2 IH-4 weights and multi-token forward pass. Only cached single-token decode uses the fused kernel. No separate quality run.'},
        controls_token_ids_le_i64_sha256=prefix[0]['ids_sha256'],
        interleaved=interleaved,orders=orders,scale_rounding=read('rounding.json'),
        sampling='pynvml, 100 Hz target. Integrated by the trapezoid rule with interpolated endpoints. Poll rate does not imply independent power readings.',
        repeat_summary='Median of each rate or energy metric, maximum of temperature and memory peaks. Wh per 128-token repeat.',
        disclaimer=d['bf16']['repeats'][0]['disclaimer'],decode=d,quality=q,chat=chat,controls_first_16384=aux,
        microbenchmark=read('micro.json'),calibration=calibration,alternative_loop_pins=read('loop-pins.json'),weight_summary=diag['summary'],
        workers=workers,weights=weights,decision=decision,
        bootstrap='Differences vs IH-4. Paired resampling of nonoverlapping blocks of 8 windows including the final partial block. 10000 resamples, seed 20261226. Percentile intervals, descriptive.')
    write('eval_nvml_receipt.json',doc)
    print(json.dumps(decision,indent=2))
if __name__=='__main__': main()
