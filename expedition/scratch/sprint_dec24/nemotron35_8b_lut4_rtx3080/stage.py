"""Reconcile the exact tested files, repeat the integrations and seal after both prose gates."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
import numpy as np
import csv,gzip,subprocess,statistics,importlib.metadata
from telemetry import DISCLAIMER, ENERGY_STATUS, Sample, energy
from protocol import cases
from collections import Counter

ARMS=['bf16','lut4','rtn4']
DISPLAY={'bf16':'BF16','lut4':'SphereMap v3 LUT4','rtn4':'Uniform RTN-4'}
TITLES=['native','decode']
def combine_timings():
    alltimes={}
    out=ROOT/'nvml_decode.csv.gz'
    with gzip.open(out.with_suffix('.tmp'),'wt',newline='') as g:
        fields=['arm','window','repeat',*Sample._fields]
        writer=csv.writer(g)
        writer.writerow(fields)
        for arm in ARMS:
            rec=read(HERE/f'{arm}-timing.json')
            alltimes[arm]=rec
            for row in [rec['native']]+rec['runs']:
                k=row['window']
                rep=row['repeat']
                slices=[]
                with gzip.open(WORK/f'{arm}-{k}-{rep}.csv.gz','rt',newline='') as f:
                    reader=csv.reader(f)
                    check(next(reader)==fields,'trace header')
                    for line in reader:
                        check(line[:3]==[arm,k,str(rep)],'decode labels')
                        writer.writerow(line)
                        slices.append(Sample(*[cast(x) for cast,x in zip([float,float,float,int,int,float],line[3:],strict=True)]))
                verified=energy(slices,row['start'],row['end'],row['units'],row['source'])
                for key in ['energy_wh_run','nvml_avg_power_w','measured_hz','sample_count','throttle_mask','unknown_bits','gpu_temp_c','energy_j_per_tok','energy_tok_per_j']:
                    name={'energy_j_per_tok':'energy_j_per_read','energy_tok_per_j':'reads_per_j'}.get(key,key) if k=='native' else key
                    check(row[name]==verified[key],'integration mismatch '+name)
    out.with_suffix('.tmp').replace(out)
    return alltimes

def paired(lut,baseline):
    a=np.array(lut)
    b=np.array(baseline)
    check((a[:,0]==b[:,0]).all(),'window alignment')
    def blocks(x):
        return np.add.reduceat(x,np.arange(0,len(x),8),axis=0)
    ra,rb=blocks(a),blocks(b)
    ix=np.random.default_rng(20261227).integers(len(ra),size=(10000,len(ra)))
    def metrics(data):
        n,nll,kl,t1,t5,shared,hits=data.T
        return np.stack([np.exp(nll/n),kl/n,100*t1/n,100*t5/n,20*shared/n,100*hits/n],axis=-1)
    diffs=metrics(ra[ix].sum(1))-metrics(rb[ix].sum(1))
    by_win=metrics(a)-metrics(b)
    report={}
    for j,metric in enumerate(['ppl','kl_mean','top1_pct','top5_set_pct','top5_overlap_pct','teacher_top1_in_top5_pct']):
        delta=by_win[:,j]*(1 if j<2 else -1)
        report[metric]=dict(ci95=np.quantile(diffs[:,j],[.025,.975]).tolist(),
           better=int((delta<0).sum()),tie=int((delta==0).sum()),worse=int((delta>0).sum()))
    return report

def collect():
    manifest=read(ROOT/'quant_manifest.json')
    xr=read(ROOT/'tensor_xray_report.json')
    check(xr['model_sha256']==manifest['model_sha256'] and len(xr['projections'])==238,'spectra')
    for n,digest in manifest['model_sha256'].items():
        check(sha(ROOT/n)==digest and (ROOT/n).stat().st_size==manifest['shard_bytes'][n],n)
    check(sha(ROOT/'nemotron_lut4.py')==manifest['loader_sha256'] and sha(ROOT/'config.json')==manifest['config_sha256'],'loader/config')
    check(all(sha(ROOT/n)==sha(SRC/n) for n in FILES),'sidecars')
    check(sha(ROOT/'NOTICE_UPSTREAM_LICENSE.txt')==sha(SRC/'NOTICE'),'notice')
    p=read(ROOT/'eval_protocol.json')
    check(p==read(HERE/'eval_plan.json') and p['cases']==cases(),'plan')
    scores={}
    for mode in ['causal','masked']:
        data={arm:read(HERE/f'{arm}-{mode}.json') for arm in ARMS}
        for key in ['teacher_logits_sha256','teacher_states_sha256']:
            check(len({r[key] for r in data.values()})==1,key)
        for arm,r in data.items():
            count=p['dataset']['tokens' if mode=='causal' else 'windows']
            n,nll,kl,a,b,c,d=np.asarray(r['windows']).sum(0)
            check(len(r['windows'])==p['dataset']['windows'] and n==count==r['summary']['tokens'],'coverage')
            for k,v in dict(ppl=math.exp(nll/n),kl_mean=kl/n,top1_pct=a*100/n,top5_set_pct=100*b/n,top5_overlap_pct=20*c/n,teacher_top1_in_top5_pct=d*100/n).items():
                check(math.isclose(v,r['summary'][k],rel_tol=1e-10,abs_tol=1e-10),k)
        scores[mode]=data
    save(ROOT/'eval_windows.json',dict(protocol_sha256=sha(ROOT/'eval_protocol.json'),**scores))
    decisions={arm:read(HERE/f'{arm}-decisions.json') for arm in ARMS}
    for arm in ARMS:
        for orig,r in zip(decisions['bf16']['rows'],decisions[arm]['rows'],strict=True):
            check(orig['input_sha256']==r['input_sha256'],'decision alignment')
            a,b=np.array(orig['probs']),np.array(r['probs'])
            r['option_kl']=float(a@(np.log(a)-np.log(b)))
        rows=decisions[arm]['rows']
        decisions[arm]['mean_option_kl']=statistics.mean(r['option_kl'] for r in rows)
        decisions[arm]['top1_matches']=sum(r['predicted_index']==s['predicted_index'] for r,s in zip(rows,decisions['bf16']['rows']))
    perf=combine_timings()
    stages=['build-both','run_tensor_xray-all','smoke-lut4']+[f'{m}-{a}' for m in ['evaluate','bench'] for a in ARMS]
    resources={key:read(HERE/(key+'.resource.json')) for key in stages}
    check(all(r['cleanup_bytes']==0 and r['peak_nvml_mib']<6656 for r in resources.values()),'resource bounds')
    metrics={mode:{a:r['summary'] for a,r in d.items()} for mode,d in scores.items()}
    expected=read(HERE/'smoke.json')
    check(expected['native_answers_exact']==8 and expected['cached_steps_exact']==128 and expected['loader_sha256']==manifest['loader_sha256'],'smoke')
    versions={k:importlib.metadata.version(k) for k in ('torch','transformers','triton','safetensors','numpy','pyarrow')}
    versions['python']=sys.version.split()[0]
    source_files={f.name:sha(f) for f in SRC.iterdir() if f.is_file() and f.suffix!='.safetensors'}
    source_files.update(manifest['source_shard_sha256'])
    rec=dict(snapshot_sha256=source_files,model='Nemotron 3.5 Decision 8B SphereMap v3 LUT4',source=REPO,revision=REV,versions=versions,
        hardware=resources['build-both']['gpu'],weights=manifest['model_sha256'],loader_sha256=manifest['loader_sha256'],
        protocol_sha256=sha(ROOT/'eval_protocol.json'),windows_sha256=sha(ROOT/'eval_windows.json'),trace_sha256=sha(ROOT/'nvml_decode.csv.gz'),
        energy_power_status=ENERGY_STATUS,energy_scope='Whole GPU board, including idle, VRAM and any GPU display overhead. Excludes the rest of the laptop and wall losses. '+DISCLAIMER,
        scoring=p['scoring'],dataset=p['dataset'],full=metrics['causal'],masked=metrics['masked'],decisions=decisions,
        ci95_method='LUT4 minus RTN-4. Paired bootstrap of consecutive blocks of eight test windows including a final short block. NumPy default_rng seed 20261227. 10000 draws. Rates in percentage points.',
        delta_ci95=paired(scores['causal']['lut4']['windows'],scores['causal']['rtn4']['windows']),
        decode=perf,resources=resources,smoke=expected)
    save(ROOT/'eval_nvml_receipt.json',rec)
    return manifest,xr,rec

def gate():
    import yaml
    from huggingface_hub import ModelCard
    card=ModelCard.load(str(ROOT/'README.md'))
    check(card.data.base_model==REPO and card.data.license=='openmdw-1.1','frontmatter')
    for file in ['README.md','FINDINGS.md']:
        path=ROOT/file
        import re
        check(not re.search('LPI-|SOP-|Track S|EXP-Q|KG-|CS-|AUDIT-|#4[5][0-9]{2}|V19|V20|Flagship #6|/home/|—|&mdash;|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay',path.read_text(),re.I),file)
        result=subprocess.run([sys.executable,'-I','-B',str(HERE.parents[2]/'scripts/verify_apros_gate.py'),'--dupes','--strict',str(path)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=30)
        print(result.stdout)
        check(result.returncode==0 and 'summary: 0 failure(s), 0 warning(s)' in result.stdout,'prose gate '+file)

def seal():
    gate()
    check(not WORK.exists(),'remove temporary files after validation')
    names=sorted(n.name for n in ROOT.iterdir() if n.name!='SHA256SUMS')
    check(all((ROOT/k).is_file() and not (ROOT/k).is_symlink() and not k.startswith('.') for k in names),'unexpected entry')
    content=''.join(f'{sha(ROOT/n)}  {n}\n' for n in names)
    (ROOT/'.seal').write_text(content)
    (ROOT/'.seal').replace(ROOT/'SHA256SUMS')
    subprocess.run(['sha256sum','-c','SHA256SUMS'],cwd=ROOT,timeout=180,check=True)

def clean():
    gate()
    names={'masked.bf16','causal.bf16','rtn'}|{f'{a}-{kind}-{i}.csv.gz' for a in ARMS for kind in TITLES for i in range(1 if a=='bf16' or kind=='native' else 3)}
    check({p.name for p in WORK.iterdir()}==names,'unknown work files')
    check({p.name for p in RTN.iterdir()}==set(FILES+['config.json','model.safetensors.index.json','model-00001-of-00002.safetensors','model-00002-of-00002.safetensors']),'unexpected control files')
    for p in RTN.iterdir(): p.unlink()
    RTN.rmdir()
    for p in WORK.iterdir(): p.unlink()
    WORK.rmdir()

if __name__=='__main__':
    if sys.argv[1]=='prepare':
        from cards import write
        write(*collect())
        gate()
    elif sys.argv[1]=='clean': clean()
    elif sys.argv[1]=='seal': seal()
    else: raise ValueError(sys.argv[1])
