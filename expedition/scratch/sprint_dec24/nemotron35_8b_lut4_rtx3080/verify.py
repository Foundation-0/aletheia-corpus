"""Read-only verification of shard inventory, receipts and combined NVML intervals."""
import sys,csv,gzip,math,hashlib,json,statistics
from pathlib import Path
from collections import defaultdict
from safetensors import safe_open
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from utils import read,check,sha,save
from telemetry import ENERGY_STATUS,DISCLAIMER
R=Path.home()/'hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4'

def tensors(m):
    index=read(R/'model.safetensors.index.json')
    files=m['model_sha256']
    keys={}
    payload=0
    expected={}
    for k,shape in m['tensors'].items():
        if k.endswith('_proj.weight'):
            n,d=shape
            expected[k[:-7]+'.qindices_u4']=('U8',[n,d//2])
            expected[k[:-7]+'.scales_f16']=('F16',[n,d//64])
        else: expected[k]=('BF16',shape)
    expected['lut4.levels']=('F16',[16])
    for filename,digest in files.items():
        path=R/filename
        check(sha(path)==digest and path.stat().st_size<5*2**30,filename)
        with safe_open(path,framework='numpy') as f:
            for key in f.keys():
                check(key not in keys,key)
                sl=f.get_slice(key)
                info=sl.get_dtype(),sl.get_shape()
                check(info==expected[key],key)
                payload+=math.prod(info[1])*(1 if info[0]=='U8' else 2)
                keys[key]=filename
    check(keys==index['weight_map'] and set(keys)==set(expected),'index')
    check(payload==m['payload_bytes']==index['metadata']['total_size'],'payload')
    check(sum((R/f).stat().st_size for f in files)==m['model_bytes'],'bytes')
    check(sum(math.prod(shape) for shape in m['tensors'].values())==m['logical_parameters'],'parameter inventory')
    return len(keys)

def traces(receipt):
    runs={}
    for arm,report in receipt['decode'].items():
        for rec in [report['native']]+report['runs']:
            runs[arm,rec['window'],str(rec['repeat'])]=rec
        for key,v in report['median'].items():
            check(v==statistics.median(r[key] for r in report['runs']),'median '+key)
    rows=defaultdict(list)
    with gzip.open(R/'nvml_decode.csv.gz','rt',newline='') as stream:
        for row in csv.DictReader(stream):
            rows[row['arm'],row['window'],row['repeat']].append(row)
    check(set(rows)==set(runs),'trace coverage')
    for key,trace in rows.items():
        rec=runs[key]
        low,high=rec['start'],rec['end']
        time=[float(v['t']) for v in trace]
        power=[float(v['power']) for v in trace]
        check(time[0]<=low<high<=time[-1] and all(b>a for a,b in zip(time,time[1:])),'time')
        check(len([t for t in time if low<=t<=high])==rec['sample_count'],'sample count')
        check(rec['unknown_bits']==0 and rec['energy_power_status']==ENERGY_STATUS and rec['disclaimer']==DISCLAIMER,'energy labels')
        joules=[]
        for a,b,x,y in zip(time,time[1:],power,power[1:]):
            u,v=max(a,low),min(b,high)
            if v<=u:continue
            left=x+(u-a)/(b-a)*(y-x)
            right=y-(b-v)/(b-a)*(y-x)
            joules.append((v-u)*(left+right)/2)
        j=math.fsum(joules)
        checks=dict(nvml_avg_power_w=j/(high-low),energy_wh_run=j/3600)
        if key[1]=='native':
            checks.update(energy_j_per_read=j/rec['units'],reads_per_j=rec['units']/j)
        else:
            check(rec['units']==len(rec['token_ids'])==128,'steps')
            checks.update(energy_j_per_tok=j/128,energy_tok_per_j=128/j,tok_s=128/(high-low))
        for k,number in checks.items():
            check(math.isclose(number,rec[k],rel_tol=1e-11),str(key)+' '+k)
    return len(rows),sum(map(len,rows.values()))

def main():
    sums={k:h for h,k in (l.split('  ',1) for l in (R/'SHA256SUMS').read_text().splitlines())}
    check(set(sums)=={p.name for p in R.iterdir() if p.name!='SHA256SUMS'},'seal coverage')
    m=read(R/'quant_manifest.json')
    r=read(R/'eval_nvml_receipt.json')
    xr=read(R/'tensor_xray_report.json')
    check(m['model_sha256']==r['weights']==xr['model_sha256'],'anchors')
    check(m['loader_sha256']==r['loader_sha256']==sums['nemotron_lut4.py'],'loader')
    check(r['protocol_sha256']==sums['eval_protocol.json'] and r['windows_sha256']==sums['eval_windows.json'] and r['trace_sha256']==sums['nvml_decode.csv.gz'],'evidence')
    check(xr['summary']['interval_violations']==0 and xr['summary']['coordinates_verified']==m['quantized_parameters'],'centroids')
    check(len(xr['by_layer'])==34 and set(xr['projections'])==set(m['diagnostics']),'spectra')
    check(sums['LICENSE']==r['snapshot_sha256']['LICENSE'] and sums['NOTICE_UPSTREAM_LICENSE.txt']==sums['NOTICE']==r['snapshot_sha256']['NOTICE'],'terms')
    n=tensors(m)
    count,samples=traces(r)
    result=dict(sums_sha256=sha(R/'SHA256SUMS'),sealed_files=len(sums),tensors=n,intervals=count,samples=samples)
    print(result)
    save(HERE/'verification.json',result)
if __name__=='__main__':main()
