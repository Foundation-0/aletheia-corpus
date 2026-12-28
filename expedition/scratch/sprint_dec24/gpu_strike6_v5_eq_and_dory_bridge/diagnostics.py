import json,glob,math,statistics as st
for model in ('qwen','gemma'):
 path='deliverable/results/'+model+'.json'
 if not glob.glob(path):continue
 d=json.load(open(path))
 n=d['arms']['nf4']
 for name,r in d['arms'].items():
    print(name, 'metrics=',[round(r[x],6) for x in 'nll ppl kl top1 top5 entropy std temperature calibrated_ppl matched_ppl residual teacher_std_ratio'.split()])
    if 'sensitivity' in r:
        e,t,w,u,p,q=r['sensitivity']
        print('top share e,w,p',t/e,u/w,q/p)
    deltas=[(a[0]-b[0])/512 for a,b in zip(r['windows'],n['windows'])]
    print('nll delta',st.mean(deltas), 'kl delta',r['kl']-n['kl'],'resid',r['residual']-n['residual'],'wins',sum(x<0 for x in deltas))
    if r.get('decode'):
        print('medians',*[st.median(x[key] for x in r['decode']) for key in ('tps','energy_tok_per_j')])
