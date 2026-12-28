from pathlib import Path
from statistics import mean,geometric_mean
from collections import Counter
import json,hashlib,csv,shutil,sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'src'))
from replay import R,read,SHAPES,ARMS,check
D=Path('deliverable')
def write(path,data):
    path.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
def table(cols,rows):
    def line(items):
        return '| '+' | '.join(str(t) for t in items)+' |'
    return '\n'.join([line(cols),line(['---']*len(cols))]+[line(a) for a in rows])
def save_csv(name,rows):
    fields=list(dict.fromkeys(k for r in rows for k in r))
    with (R/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=fields)
        w.writeheader()
        w.writerows(rows)

def audit():
    a=read('blueprint.json')
    rows=a['matrices']
    groups=sorted({r['family'] for r in rows})+['all']
    codecs=('adaptive','v3','nf4','uniform')
    summary=[]
    for group in groups:
        subset=[r for r in rows if group=='all' or r['family']==group]
        for name in codecs:
            values={k:mean(t['scores'][name][k] for t in subset) for k in ('weight_rel','output_rel','cosine')}
            summary.append(dict(group=group,matrices=len(subset),codec=name,**values))
    a.update(summary=summary,method='Contiguous groups of 64 per row. Fit scalar and polar pairs before and after a signed orthonormal Walsh transform. Use three scale updates and retain the minimum squared weight error.',
        packet='32 bytes of codes, one little-endian 16-bit header. Low 14 bits encode a positive half scale shifted right one bit. Bit 14 selects rotation. Bit 15 selects the polar panel.',
        plan=dict(group=64,seed=20261227,bpw=4.25,source_precision=['embeddings','head','norms','biases','convolution','time constants'],
                  sampled_bytes=sum(t['scores']['adaptive']['bytes'] for t in rows if t['family']!='head'),
                  exceptions=[t['key'] for t in rows if t['best']!='adaptive'],
                  validation='Recheck exceptions and all unsampled layers on genuine layer inputs. Test sequence loss through four recurrent passes before deployment.'))
    write(R/'blueprint.json',a)
    write(R/'dory2_4b_quant_blueprint.json',dict(model='Dory-2.0-4B-SphereMap-v4-LUT4',**a))
    save_csv('families.csv',summary)
    return table(['Family','Count','Adaptive W','Adaptive Y','Cosine','v3 Y','NF4 Y','Uniform Y'],
        [[s[0]['group'],s[0]['matrices'],f"{s[0]['weight_rel']:.6f}",f"{s[0]['output_rel']:.6f}",f"{s[0]['cosine']:.6f}"]+
        [f"{t['output_rel']:.6f}" for t in s[1:]] for s in [summary[i:i+4] for i in range(0,len(summary),4)]])

def gauge():
    g=read('gauge.json')
    curve=[]
    for method,n in dict.fromkeys((r['method'],r['n']) for r in g['rows']):
        rows=[r for r in g['rows'] if r['method']==method and r['n']==n]
        curve.append([method,n,*[sum(r[t] for r in rows) for t in ('top1','top5')]])
    return table(['Alignment','Probes','Top 1 of 640','Top 5 of 640'],curve)
def clock():
    rows=[]
    for method,s in read('clock.json')['metrics'].items():
        a=s['calibration']
        b=s['heldout']
        rows.append([method,a['flips'],b['flips'],b['skipped'],f"{b['saved_pct']:.6f}"])
    return table(['Rule','Fit flips / 512','Test flips / 512','Blocks skipped','Saved %'],rows)

def decode(arms):
    qtable=[]
    scores=[]
    dt=[]
    de=[]
    for arm,label in arms:
        q=read(arm+'.quality.json')
        hits=round(q['top5_overlap']*204.8)
        check(abs(hits-q['top5_overlap']*204.8)<.01,'overlap count')
        scores.append(dict(arm=arm,**q,top1_count=round(q['top1']*40.96),
                          top5_intersection=hits,top5_exact_pct=100*hits/20480,
                          teacher_hits=round(q['teacher_in_top5']*40.96)))
        qtable.append([label,f"{q['ppl']:.7f}",f"{q['kl']:.7f}",f"{q['top1']:.5f}",f"{round(q['top5_overlap']*204.8)/204.8:.5f}",f"{q['teacher_in_top5']:.5f}",q['weight_bytes'],q['auxiliary_bytes']])
        for x,y in zip(read(arm+'.decode.json'),read('fp16.decode.json')):
            profile=x['profile_ms_step']
            r=x['wall_tps']/y['wall_tps']
            e=x['energy_tok_per_j']/y['energy_tok_per_j']
            p=100*profile['proj']/sum(profile.values())
            de.append(dict(arm=arm,**{k:v for k,v in x.items() if k!='profile_ms_step'},**{'profile_ms_'+k:v for k,v in profile.items()},
                projection_pct=p,wall_ratio=r,efficiency_ratio=e,total_bytes=q['weight_bytes']+x['kv_bytes']))
            dt.append([label,x['mode'],x['b'],x['p'],f"{x['wall_tps']:.2f}",f"{x['event_tps']:.2f}",f"{x['energy_mj_per_vec']:.2f}",
                f"{x['energy_tok_per_j']:.3f}",f"{r:.3f}",f"{e:.3f}",f"{p:.1f}" if x['mode']=='eager' else ''])
    save_csv('quality.csv',scores)
    save_csv('decode.csv',de)
    return table(['Arm','PPL','KL','Top 1 %','Top 5 %','Hit %','Weights B','Aux B'],qtable),table(
            ['Arm','Mode','B','Prompt','Wall t/s','Event t/s','mJ/t','t/J','Speed ×','t/J ×','Proj %'],dt)

def projections():
    allrows=sum([read(f'grid{i}.json') for i in range(5)],[])
    save_csv('projections.csv',allrows)
    rows=[]
    for method in ('A','B','v1','scalar','gemm','linear'):
        for cache in ('hot','flush'):
            part=[r for r in allrows if r['method']==method and r['cache']==cache]
            def span(b,key):
                v=[r[key] for r in part if r['b']==b]
                return f'{min(v):.3f}–{max(v):.3f}'
            c=[min([r['b'] for r in part if (r['n'],r['k'])==s and r['ratio']<=1] or [17]) for s in SHAPES]
            wins=sum(r['ratio']>1 for r in part if r['b'] in (1,2,4,8,16))
            rows.append([method,cache,span(1,'us'),span(1,'gb_s'),span(1,'nvml_avg_power_w'),span(1,'energy_mj_per_vec'),span(1,'ratio'),span(4,'ratio'),'/'.join(map(str,c)) if method not in ('gemm','linear') else '',wins])
    return table(['Path','Cache','B1 µs','B1 GB/s','B1 W','B1 mJ/vector','B1 ×','B4 ×','First loss','Wins / 25'],rows),allrows

def stages():
    rows=[]
    for p in sorted(R.glob('*.stage.json')):
        r=json.loads(p.read_text())
        name=r['stage']
        rows.append([name,f"{r['seconds']:.3f}",f"{r['nvml_avg_power_w']:.3f}",f"{r['energy_wh_run']:.6f}",r['board_peak_mib'],r['final_allocated_bytes'],(R/(name+'.exit')).read_text().strip()])
    return table(['Stage','s','W','Wh','Peak MiB','Exit B','Exit MiB'],rows)

if __name__=='__main__':
    family=audit()
    retrieval=gauge()
    stop=clock()
    sel=read('selection.json')
    best=sel['best']
    suffix='_B' if best=='B' else ''
    arms=[('fp16','FP16'),('adaptive'+suffix,'LUT v2'),('nf4'+suffix,'NF4'),('uniform','Uniform')]
    if suffix:
        arms+=[('adaptive','LUT A'),('nf4','NF4 A')]
    quality,decode_table=decode(arms)
    grid,raw=projections()
    stage_table=stages()
    packed=[r for r in raw if 'bitdiff' in r]
    linf=max(r['linf'] for r in packed)
    l2=max(r['l2'] for r in packed)
    hits=lambda b,k,t:sum(r[k]>=t for r in raw if r['method']==best and r['b']==b and r['cache']=='hot')
    targets=f"At B1, {hits(1,'gb_s',220)}/5 hot shapes reached 220 GB/s and {hits(1,'gb_s',280)}/5 reached 280. Speed reached 2.2× on {hits(1,'ratio',2.2)}/5 and 3× on {hits(1,'ratio',3)}/5. At B4, {hits(4,'ratio',1.15)}/5 reached 1.15×."
    bench=Path('methods.md').read_text().format(**globals())
    (D/'BENCHMARK.md').write_text(bench)
    for p in Path('src').iterdir():
        if p.is_file() and p.suffix in ('.py','.cpp','.cu'):
            shutil.copy(p,D/'src'/p.name)
    for p in R.iterdir():
        if p.is_file() and not p.name.startswith('dory'):
            shutil.copy(p,D/'results'/p.name)
    for p in Path('logs').glob('*_power.csv'):
        if (R/(p.name[:-10]+'.stage.json')).exists():
            shutil.copy(p,D/'results/power'/(p.name[:-10]+'.csv'))
