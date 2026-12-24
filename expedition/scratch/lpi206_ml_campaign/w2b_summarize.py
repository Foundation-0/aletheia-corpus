#!/usr/bin/env python3
"""Exploratory layer-level permutation and pooled summary of W2-B scan."""
import json, math, re, sys
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from decode_inkling2_full24 import metrics
R=Path(__file__).resolve().parent
x=json.loads((R/'w2b_inkling2_full24.json').read_text()); rows=x['rows']
if len(rows)!=48: raise ValueError('need 48 tensors')
groups={'pre':range(0,6),'core':range(6,18),'post_nvfp4':range(18,20),'exit_mxfp8':range(20,24)}
bylayer={i:[] for i in range(24)}
for r in rows: bylayer[r['layer']].append(r)
means={i:float(np.mean([r['metrics']['relative_frobenius'] for r in rr])) for i,rr in bylayer.items()}
aggregate={}
for name,layers in groups.items():
    selected=[r for r in rows if r['layer'] in layers]
    # Gini below pools experts across all tensors; mean layer Gini also reported.
    m=metrics([e for r in selected for e in r['expert_sums']]); m['mean_layer_relative']=float(np.mean([means[i] for i in layers])); m['mean_tensor_expert_gini']=float(np.mean([r['metrics']['gini_expert_delta_energy'] for r in selected])); aggregate[name]=m
rng=np.random.default_rng(207); draws=50000
comparisons={}
for name,aa,bb in [('core_vs_pre',list(groups['core']),list(groups['pre'])),('core_vs_post_nvfp4',list(groups['core']),list(groups['post_nvfp4'])),('core_vs_exit_mxfp8',list(groups['core']),list(groups['exit_mxfp8'])),('exit_mxfp8_vs_nvfp4',list(groups['exit_mxfp8']),list(range(20)))]:
    a=np.array([means[i] for i in aa]); b=np.array([means[i] for i in bb]); allv=np.r_[a,b]; observed=float(a.mean()-b.mean()); k=len(a); extreme=0
    for _ in range(draws):
        perm=rng.permutation(allv); diff=perm[:k].mean()-perm[k:].mean(); extreme+=abs(diff)>=abs(observed)-1e-15
    comparisons[name]={'difference':observed,'p_two_sided':(extreme+1)/(draws+1),'draws':draws,'unit':'layer, w13/w2 averaged; exchangeability assumed'}
prior=json.loads((R/'inkling2_1244_analysis.json').read_text())['rows']
cat={}
for category in ('controller','moe_router'):
    cat[category]={}
    for i in range(24):
        rs=[r for r in prior if r.get('category')==category and r.get('dtype')=='BF16' and re.search(r'\.layers\.'+str(i)+r'\.',r['name']) and r.get('relative') is not None]
        if rs: cat[category][i]=math.sqrt(sum(r['delta_sq'] for r in rs)/sum(r['base_sq'] for r in rs))
for category in cat:
    ix=sorted(set(cat[category]) & set(means)); diff=np.array([cat[category][i]-means[i] for i in ix]); obs=float(diff.mean()); count=0
    if len(ix)<2: continue
    for _ in range(draws):
        sign=rng.choice(np.array([-1.,1.]),size=len(diff)); count+=abs(float((sign*diff).mean()))>=abs(obs)-1e-15
    comparisons[category+'_vs_experts']={'difference':obs,'p_two_sided':(count+1)/(draws+1),'draws':draws,'n_layers':len(ix),'unit':'paired layers; mean within category, sign exchangeability assumed'}
ix=sorted(set(cat['controller'])&set(cat['moe_router'])); diff=np.array([cat['controller'][i]-cat['moe_router'][i] for i in ix]); obs=float(diff.mean()); count=0
for _ in range(draws):
    sign=rng.choice(np.array([-1.,1.]),size=len(diff)); count+=abs(float((sign*diff).mean()))>=abs(obs)-1e-15
comparisons['controller_vs_router']={'difference':obs,'p_two_sided':(count+1)/(draws+1),'draws':draws,'n_layers':len(ix),'unit':'paired layers; sign exchangeability assumed'}
adj={str(i)+'-'+str(i+1):means[i+1]-means[i] for i in range(23)}
result={'group_metrics':aggregate,'layer_mean_relative':means,'comparisons':comparisons,'adjacent_mean_relative_difference':adj,'seed':207}
(R/'w2b_summary.json').write_text(json.dumps(result,sort_keys=True,indent=2,allow_nan=False)+'\n')
