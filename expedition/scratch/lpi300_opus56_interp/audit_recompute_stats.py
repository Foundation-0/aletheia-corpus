"""Independent JSON-only reconstruction. Torch is used solely for the seed-301 replay.
Run with -I -B. Output is Markdown. Rows use unrounded inputs throughout.
"""
import json, base64, math, statistics as st
from pathlib import Path
import torch

root = Path(__file__).resolve().parent
def read(name):
    return json.loads((root / name).read_bytes())
def require(ok, message):
    if not ok:
        raise ValueError(message)
mean, med = st.mean, st.median
def ranks(v):
    order = sorted(v)
    return [order.index(x)+(order.count(x)+1)/2 for x in v]
def residual(x,z):
    slope = st.covariance(x,z)/st.variance(z)
    return [a-mean(x)-slope*(b-mean(z)) for a,b in zip(x,z)]
def partial(x,y,degree=1):
    a,b=ranks(x),ranks(y)
    z=list(range(len(a)))
    for i in range(degree):
        if i:
            z=residual([t*t for t in z],z)
        a,b=residual(a,z),residual(b,z)
    return st.correlation(a,b)
def fmt(x):
    return f'{x:.8f}' if isinstance(x,float) else str(x)
rows={}
def add(row,*vals):
    rows.setdefault(row,[]).append(' / '.join(map(fmt,vals)))
def vector(ps,field):
    return [mean(layer[field] for layer in group) for group in zip(*(p['layers'] for p in ps))]
def series(ps,field,sub):
    return [mean(layer[field][sub] for layer in group) for group in zip(*(p['layers'] for p in ps))]
def smaller(a,b):
    return sum(x<y for x,y in zip(a,b,strict=True))
models=read('multi_model_findings.json')['models']
joint=[]
extra=[]
wins=0
for name in ('smollm2-360m','qwen2.5-0.5b','qwen3-0.6b-bd3lm','me5-small'):
    m=models[name]
    L=m['L']
    ps=m['prompts']
    nat=[p for p in ps if p['condition']=='natural']
    scr=[p for p in ps if p['condition']=='scrambled']
    fit=[p for p in nat if p['split']=='fit']
    require(len(nat)==len(scr)==8 and len(fit)==4 and all(len(p['layers'])==L for p in ps),name)
    require(all(sorted(a['ids'])==sorted(b['ids']) for a,b in zip(nat,scr)),name)
    add('A0 L,H,KV,d',L,m['H'],m['kv'],m['d'])
    add('Wall, RSS',m['wall_s'],m['peak_rss_gib'])
    add('Max replay, digest flag',max(p['replay_error'] for p in ps),m['weights_unchanged'])
    add('Max stored identity error',max(l['identity_error'] for p in ps for l in p['layers']))
    pe=vector(nat,'parallel_error')
    rand=vector(nat,'mlp_vs_random')
    swap=vector(nat,'mlp_vs_swapped')
    add('A1 swap, parallel',med(vector(nat,'bracket')),med(pe))
    add('Minimum, index',min(pe),pe.index(min(pe)))
    add('Real/random, count above 1',med(rand),sum(x>1 for x in rand))
    add('Real/rolled, min, max',med(swap),min(swap),max(swap))
    add('Scrambled bracket',med(vector(scr,'bracket')))
    c=m['causal']
    y=c['parallel']
    add('Rank r all, drop 0, partial',partial(pe,y,0),partial(pe[1:],y[1:],0),partial(pe[1:],y[1:]))
    err=vector(fit,'parallel_error')
    add('Partial fit-only, fit quadratic',partial(err[1:],y[1:]),partial(err[1:],y[1:],2))
    add('Rank r depth vs damage excl 0',partial(list(range(1,L)),y[1:],0))
    add('A2 cone N natural',sum('cone_content' in p['layers'][0] for p in nat))
    shares=[]; arrows=[]; energies=[]
    for suffix in ['content','random']:
        field='cone_'+suffix
        s=series(fit,field,'lateral_share')
        shares.append(s)
        a=series(fit,field,'arrow_log2')
        arrows.append(a)
        add(suffix+' arrow med, min@index, max@index',med(a),min(a),a.index(min(a)),max(a),a.index(max(a)))
        fw,bw=[series(fit,field,k) for k in ['forward','backward']]
        energies.append([x+y for x,y in zip(fw,bw)])
        add(suffix+' max interior backward',max(l[field]['backward'] for p in fit for l in p['layers']))
    a,b=shares
    add('Share C, R, ratio',med(a),med(b),med(a)/med(b))
    add('Median paired ratio, C above R',med([x/y0 for x,y0 in zip(a,b)]),smaller(b,a))
    add('Off-diagonal sums C, R, ratio',*map(med,energies),med(energies[0])/med(energies[1]))
    add('Arrow rank correlation',partial(*arrows,0))
    for typ in ['ledger','ledger_no_top8']:
        actual,null=[[mean(col) for col in zip(*(p[typ][f] for p in nat))] for f in ['survival','survival_swapped']]
        for i,label in [(1,'A'),(2,'M')]:
            a,b=actual[i::2],null[i::2]
            add(typ+' '+label+' own, null, below',med(a),med(b),smaller(a,b))
        if typ=='ledger':
            add('Embedding survival',actual[0])
    add('Top 8 share',mean(p['top8_dim_energy'] for p in nat))
    static=m['static']
    weights=[sum((p['T']-1)*p['ledger']['energy'][i] for p in nat if p['split']=='test') for i in range(1,2*L+1)]
    add('A4 pooled reconstructed, saved',sum(w*r for w,r in zip(weights,static['r2']))/sum(weights),static['total_energy_share'])
    for f in ['r2','r2_wrong_layer']:
        add(f+' A, M',med(static[f][::2]),med(static[f][1::2]))
    for f in ['attn','mlp']:
        a,b=c['static_'+f],c['zero_'+f]
        add(f+' constant, zero excl 0, wins all',med(a[1:]),med(b[1:]),smaller(a,b))
    w=vector(nat,'write_gap')
    add('A5 write, minimum, positive layers',med(w),min(w),sum(t>0 for t in w))
    add('Pattern, effective, sink',*(med(vector(nat,k)) for k in ['pattern_gap','effective_heads','sink_mass']))
    if m['kind']!='causal':
        continue
    d=read('joint_'+name+'.json')
    require(d['model']==name and d['n_test']==4 and d['excluded_layer']==0 and not d['cut'],name)
    order=sorted(range(1,L),key=err.__getitem__)
    rng=torch.Generator().manual_seed(301)
    bins=[[],[],[]]
    for k in [L//4,L//2,L-1]:
        data=d['parallel'][str(k)]
        low,high,random=[data[t] for t in ('low','high','random')]
        require(sorted(order[:k])==data['low_layers'] and len(random)==(5 if k<L-1 else 0),name)
        if not random:
            require(low==high,'full pool')
            joint.append([name,k,*low,*high,'—','—','—','—','—'])
            continue
        sets=[(1+torch.randperm(L-1,generator=rng)[:k]).tolist() for _ in random]
        kl,ag=zip(*random)
        wins+=int(low[0]<min(kl) and low[1]>max(ag))
        joint.append([name,k,*low,*high,mean(kl),mean(ag),min(kl),max(kl),f'{sum(t<low[0] for t in kl)} / {sum(t>low[1] for t in ag)}'])
        depths=list(map(mean,sets))
        extra.append(f'{name} k={k} mean index low {mean(order[:k]):.6f}, random {min(depths):.6f}–{max(depths):.6f}.')
        if L==24:
            for indices,score in zip([order[:k],order[-k:]]+sets,[low,high]+random):
                bins[0 if 1 in indices else 1 if 23 in indices else 2].append(score[0])
            if k==12:
                extra.append('Random (KL, agreement) '+str(random))
    if L==24:
        extra.append(f'L23 all/fit error {pe[23]:.8f}/{err[23]:.8f}, KL {y[23]:.8f}, maximum outside 0 at {1+y[1:].index(max(y[1:]))}. L1 KL {y[1]:.8f}.')
        for label,v in zip(['1 present','23 only of pair','neither'],bins):
            extra.append(f'{label}, n={len(v)}, KL {min(v):.8f}–{max(v):.8f}.')
def row(xs):
    print('| '+' | '.join(map(fmt,xs))+' |')
row(['Measure','Smol','Q2','Diff','E5'])
row(['---']*5)
for key,v in rows.items():
    row([key]+v)
print()
row(['Model','k','Low KL','Low agree','High KL','High agree','Random KL','Random agree','Min KL','Max KL','Random better KL / agree'])
row(['---']*11)
for r in joint:
    row(r)
print(f'\nBoth-metric sweeps {wins}/4.\n')
for s in extra:
    print('-',s)
gui=read('showcase_gui_stream.json')
def size(x):
    n=len(base64.b64decode(x['b64'],validate=True))
    require(n==math.prod(x['shape']) and x['dtype']=='int8' and x['scale']>0,'stream')
    return n
sizes=[sum(size(f[k]) for f in gui['frames']) for k in ['bracket','mlp_vs_random','flux','head_coupling']]
sizes.extend(size(gui[k]) for k in ['ledger_cos','write_energy','ribbons_xyz'])
total=sum(sizes)
print('- GUI bytes',sizes,'total',total,'serialized',(root/'showcase_gui_stream.json').stat().st_size,'triangular',total-sizes[4]+16*65*33,'128 tokens',8*(total-sizes[2])+64*sizes[2])
